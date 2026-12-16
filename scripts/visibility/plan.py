#!/usr/bin/env python3
"""Make a list of definitions `private` where nothing pinned stands in the way.

From the repository root, on a tree that is committed (so `git checkout` undoes a run):

  scripts/visibility/uses.sh Lanes.Db                                   # the data, after a full build
  scripts/visibility/plan.py candidates Lanes.Db > candidates.txt       # or a list written by hand
  scripts/visibility/plan.py plan Lanes.Db candidates.txt
  scripts/visibility/plan.py apply                                      # once per `uses.sh` run
  lake build Lanes Lanes.Proofs Lanes.Semantics Lanes.Services Lanes.Testing LanesTests 2>&1 | tee build.log
  scripts/visibility/plan.py imports build.log                          # then build again
  scripts/visibility/plan.py surface Lanes.Db                           # what is still public

A prefix may be several joined by commas (`Lanes.Lib,Lanes.Data`). `candidates` prints every
written definition of the prefix that another definition of the prefix calls.

`plan` reads `.lake/visibility/*.tsv` and writes `.lake/visibility/plan.json`:

- A candidate is pinned, and stays public, when a module outside the prefix names it (an example,
  the bench, `LanesTests`, the tools, another layer), when a `lanes_gate` gate, a `*.md` file
  or the template names it, when it is in the signature of a public type, of a definition that
  is no candidate, or of anything pinned, or when a public definition that importers specialise
  or inline (an instance, an `abbrev`, one with an instance or a function among its arguments)
  calls it, when a definition of another module names it, or when it is declared in a `mutual`
  block. The reason of each is printed.
- A theorem with a private definition in its statement becomes private with it.
- A public definition whose body calls a private one gets `@[no_expose]`: an exposed body may
  not name a private declaration. For a `where` or `let rec` helper it goes on the written
  declaration around it, a `mutual` block has it on every definition or on none, and a module
  with no `@[expose]` section needs none.
- A module of the prefix that names a private declaration of another gets `import all` of it.

`apply` edits the sources at the line numbers of the data, so it runs once per `uses.sh` run:
rebuild and run `uses.sh` again before a second wave. `imports` reads a build log and gives each
failing module `import all` of the modules it imports whose changed names its source has; an
`import all` of a module that is not imported is removed, and so is an `@[no_expose]` the log
says has no effect (the module does not expose its bodies). What is left is by hand: a
`theorem … := rfl` about a definition that is no longer exposed needs `:= by rfl`, and a private
helper under a public function that importers specialise fails downstream with
`Unknown constant _private…` and stays public.

`surface` prints the public types and definitions of each module, marked by who names them: no
mark for an example or the bench, `°` another layer of the library, `†` only `LanesTests`, `·`
only the prefix's own modules or nothing.
"""
import collections
import functools
import glob
import json
import re
import sys

CACHE = ".lake/visibility"
KEYWORD = r"(def|theorem|abbrev|structure|inductive|instance|opaque|class)\b"
IMPORT = r"^(public |meta |private )*import "
DECLARATION = r"^(\s*)((?:@\[[^\]]*\]\s*)?)((?:private |protected |noncomputable |public )*)" + KEYWORD


def load():
    decls = {}
    for path in glob.glob(f"{CACHE}/*.tsv"):
        for line in open(path):
            fields = line.rstrip("\n").split("\t")
            if len(fields) < 9:
                continue
            name, module, kind, private, line_no, aux, projection, generic, users = fields
            entry = decls.setdefault(name, dict(
                mod=module, kind=kind, priv=private == "true", line=int(line_no),
                aux=aux == "true", proj=projection == "true", generic=generic == "true", users=set()))
            entry["users"] |= {tuple(u.rsplit("@", 2)) for u in users.split(",") if u}
    if not decls:
        sys.exit(f"plan.py: no data in {CACHE}: run scripts/visibility/uses.sh first")
    return decls


def top(decls, name):
    entry = decls[name]
    return entry["line"] > 0 and not entry["aux"] and not entry["proj"] and entry["kind"] not in ("ctor", "rec")


def parent(decls, name):
    """The written declaration `name` is, or is an auxiliary of (`f.match_1`, `f.eq_1`)."""
    parts = name.split(".")
    for i in range(len(parts), 0, -1):
        prefix = ".".join(parts[:i])
        if prefix in decls and top(decls, prefix):
            return prefix
    return None


def is_instance(name):
    return ".inst" in name or name.split(".")[-1].startswith("inst")


def source(module):
    return module.replace(".", "/") + ".lean"


@functools.lru_cache(None)
def lines_of(module):
    return open(source(module)).read().split("\n")


def written(decls, name):
    """The match of the line that declares `name`, if its keyword and name are on it."""
    entry = decls[name]
    lines = lines_of(entry["mod"])
    if not 0 < entry["line"] <= len(lines):
        return None
    found = re.search(DECLARATION, lines[entry["line"] - 1])
    if not found:
        return None
    token = re.match(r"\s*([^\s:({\[]*)", lines[entry["line"] - 1][found.end(4):]).group(1)
    return found if token and (name == token or name.endswith("." + token)) else None


def mutual(decls, name):
    """Whether `name` is declared in a `mutual` block."""
    block = False
    for text in lines_of(decls[name]["mod"])[:decls[name]["line"]]:
        if re.match(r"\s*mutual\s*$", text):
            block = True
        elif re.match(r"\s*end\s*$", text):
            block = False
    return block


def partners(decls, name):
    """The written definitions of the `mutual` block of `name`, itself among them."""
    entry, first = decls[name], None
    lines = lines_of(entry["mod"])
    for i, text in enumerate(lines, 1):
        if re.match(r"\s*mutual\s*$", text):
            first = i
        elif first and re.match(r"\s*end\s*$", text):
            if first < entry["line"] < i:
                return [n for n, e in decls.items() if e["mod"] == entry["mod"] and first < e["line"] < i
                        and e["kind"] in ("def", "abbrev") and top(decls, n) and written(decls, n)]
            first = None
    return [name]


def enclosing(decls, name):
    """`name`, or the written declaration whose `where` or `let rec` declares it."""
    parts = name.split(".")
    for i in range(len(parts), 0, -1):
        outer = ".".join(parts[:i])
        if outer in decls and top(decls, outer) and written(decls, outer):
            return outer if decls[outer]["kind"] in ("def", "abbrev") else name
    return name


def inside(prefix, module):
    return any(module.startswith(p + ".") for p in prefix.split(","))


def prose():
    """The text of the documents and of the template: a name they have is pinned."""
    paths = [p for g in ("*.md", "docs/**/*.md", "examples/**/*.md", "Lanes/**/*.md", "oracles/**/*.md",
                         "bench/**/*.md", "LanesCli/templates/**/*") for p in glob.glob(g, recursive=True)]
    text = []
    for path in paths:
        try:
            text.append(open(path).read())
        except (IsADirectoryError, UnicodeDecodeError):
            pass
    return "\n".join(text)


def candidates(prefix):
    decls = load()
    for name in sorted(decls):
        entry = decls[name]
        if (not inside(prefix, entry["mod"]) or entry["kind"] != "def" or entry["priv"]
                or not top(decls, name) or is_instance(name) or not written(decls, name)):
            continue
        callers = {parent(decls, u) for u, m, tag in entry["users"] if tag == "b" and inside(prefix, m)}
        if any(c and c != name and decls[c]["kind"] != "thm" for c in callers):
            print(name)


def plan(prefix, candidates_path):
    decls = load()
    text = prose()
    words = set(re.findall(r"[A-Za-z_][\w.'?!]*", text))
    words |= {w.rstrip(".") for w in words}
    tails = {".".join(w.split(".")[-2:]) for w in words if "." in w}
    gates = set()
    for path in glob.glob("LanesTests/Axioms/*.lean") + glob.glob("examples/*/Proofs/Axioms.lean"):
        content = open(path).read()
        for m in re.finditer(r"\blanes_gate\s*\[([^\]]*)\]", content, re.DOTALL):
            for part in m.group(1).split(","):
                name = part.strip()
                if name:
                    gates.add(name)
    claims = set(re.findall(r"`([A-Za-z_][\w.'?!]*)`", open("TRUST.md").read()))
    candidates = [l.strip() for l in open(candidates_path) if l.strip() and not l.startswith("#")]
    unknown = [n for n in candidates if n not in decls]
    if unknown:
        sys.exit(f"plan.py: not declarations of {prefix}: {unknown}")
    private, why = set(), {}

    def pinned(name):
        if name in gates or name in claims or name.replace("Lanes.", "", 1) in claims:
            return "a gate or a claim names it"
        last = name.split(".")[-1]
        if ".".join(name.split(".")[-2:]) in tails or (len(last) >= 5 and last in words):
            return "a document or the template names it"
        for _, module, _ in decls[name]["users"]:
            if not inside(prefix, module):
                return f"used by {module}"
        if not written(decls, name):
            return "its declaration is not written on its line"
        if mutual(decls, name):
            return "it is declared in a mutual block"
        for user, module, tag in decls[name]["users"]:
            owner = parent(decls, user)
            if module != decls[name]["mod"] and owner and decls[owner]["kind"] != "thm":
                return f"used by the definition {owner} of another module"
        return None

    def specialised(name, stack):
        for user, _, tag in decls[name]["users"]:
            owner = parent(decls, user)
            if tag != "b" or not owner or owner == name or decls[owner]["kind"] == "thm" or decls[owner]["priv"]:
                continue
            if not (decls[owner]["generic"] or decls[owner]["kind"] == "abbrev" or is_instance(owner)
                    or decls.get(user, {}).get("generic")):
                continue
            if not (owner in candidates and can(owner, stack + (name,))):
                return owner
        return None

    def can(name, stack=()):
        if name in private or name in stack:
            return True
        if name in why:
            return False
        reason = pinned(name)
        if reason:
            why[name] = reason
            return False
        for user, _, tag in decls[name]["users"]:
            owner = parent(decls, user)
            if tag != "s" or owner != user or owner == name:
                continue
            if decls[owner]["kind"] == "ind" or (owner not in candidates and decls[owner]["kind"] != "thm"):
                why[name] = f"in the signature of the public {owner}"
                return False
            if not can(owner, stack + (name,)):
                why[name] = f"in the signature of the pinned {owner} ({why.get(owner)})"
                return False
        owner = specialised(name, stack)
        if owner:
            why[name] = f"called by the public {owner}, which importers specialise or inline"
            return False
        return True

    def add(name):
        if name in private:
            return
        private.add(name)
        for user, _, tag in decls[name]["users"]:
            if tag == "s" and parent(decls, user) == user and user != name:
                add(user)

    for name in candidates:
        if not decls[name]["priv"] and can(name):
            add(name)
    no_expose, exposed_anyway = set(), []
    import_all = collections.defaultdict(set)
    for name in private:
        for user, module, tag in decls[name]["users"]:
            if module != decls[name]["mod"]:
                import_all[module].add(decls[name]["mod"])
            owner = parent(decls, user)
            if tag != "b" or not owner or owner in private or decls[owner]["priv"] or decls[owner]["kind"] == "thm":
                continue
            if not any("@[expose]" in line for line in lines_of(decls[owner]["mod"])):
                continue  # the module exposes no body, and the attribute would warn
            if decls[owner]["kind"] == "abbrev" or is_instance(owner):
                exposed_anyway.append((name, owner))
            no_expose.update(partners(decls, enclosing(decls, owner)))
    no_expose = {n for n in no_expose if n not in private and not decls[n]["priv"]}
    json.dump(dict(
        private=sorted(private), no_expose=sorted(no_expose),
        import_all={m: sorted(v) for m, v in import_all.items()},
        at={n: (decls[n]["mod"], decls[n]["line"]) for n in private | no_expose}),
        open(f"{CACHE}/plan.json", "w"), indent=1)
    theorems = sum(decls[n]["kind"] == "thm" for n in private)
    print(f"private: {len(private)} ({theorems} theorems); @[no_expose]: {len(no_expose)}")
    for name in candidates:
        if name not in private and not decls[name]["priv"]:
            print(f"  stays public: {name}: {why.get(name)}")
    for name, owner in exposed_anyway:
        print(f"  by hand: {owner} is an abbrev or an instance and calls the private {name}")


def add_imports(path, modules):
    lines = open(path).read().split("\n")
    new = [f"import all {m}" for m in modules if f"import all {m}" not in lines]
    last = max(i for i, s in enumerate(lines) if re.match(IMPORT, s))
    lines[last + 1:last + 1] = new
    open(path, "w").write("\n".join(lines))
    return new


def apply():
    todo = json.load(open(f"{CACHE}/plan.json"))
    edits = collections.defaultdict(list)
    for what in ("private", "no_expose"):
        for name in todo[what]:
            module, line = todo["at"][name]
            edits[module].append((line, what, name))
    for module, items in edits.items():
        lines = open(source(module)).read().split("\n")
        for line, what, name in items:
            i = line - 1
            found = re.search(
                DECLARATION, lines[i])
            if not found:
                print(f"by hand: {what} {name} at {source(module)}:{line}")
                continue
            indent, attributes, modifiers, _ = found.groups()
            rest = lines[i][found.start(4):]
            if what == "private":
                if "private" not in modifiers:
                    lines[i] = indent + attributes + "private " + modifiers.replace("public ", "") + rest
            elif "no_expose" in lines[i]:
                pass
            elif attributes:
                lines[i] = indent + attributes.rstrip()[:-1] + ", no_expose] " + modifiers + rest
            elif i > 0 and re.match(r"^\s*@\[[^\]]*\]\s*$", lines[i - 1]):
                lines[i - 1] = lines[i - 1].rstrip()[:-1] + ", no_expose]"
            else:
                lines[i] = indent + "@[no_expose] " + modifiers + rest
        open(source(module), "w").write("\n".join(lines))
    for module, subjects in todo["import_all"].items():
        add_imports(source(module), subjects)


@functools.lru_cache(None)
def imported(module):
    try:
        text = open(source(module)).read()
    except FileNotFoundError:
        return frozenset()
    direct = re.findall(r"^(?:public |meta |private )*import (?!all )([\w.]+)", text, re.M)
    found = set()
    for m in direct:
        if m.startswith("Lanes"):
            found |= {m} | imported(m)
    return frozenset(found)


def imports(log_path):
    todo = json.load(open(f"{CACHE}/plan.json"))
    log = open(log_path).read()
    changed = collections.defaultdict(set)
    for name in todo["private"] + todo["no_expose"]:
        changed[todo["at"][name][0]].add(name.split(".")[-1])
    for path in glob.glob("Lanes/**/*.lean", recursive=True):
        text = open(path).read()
        me = path[:-5].replace("/", ".")
        stray = [m for m in re.findall(r"^import all ([\w.]+)$", text, re.M) if m not in imported(me)]
        if stray:
            for m in stray:
                text = text.replace(f"import all {m}\n", "")
            open(path, "w").write(text)
            print(f"{path}: removed import all of {stray}, which it does not import")
    for path, line in sorted(set(re.findall(r"^warning: ([\w/.]+\.lean):(\d+):\d+: `@\[no_expose\]` has no effect", log, re.M))):
        lines = open(path).read().split("\n")
        i = int(line) - 1
        lines[i] = lines[i].replace("@[no_expose] ", "", 1).replace(", no_expose]", "]", 1)
        open(path, "w").write("\n".join(lines))
        print(f"{path}:{line}: removed @[no_expose], which has no effect there")
    failed = sorted(set(re.findall(r"^error: ((?:Lanes|LanesTests)/[\w/]+\.lean):\d", log, re.M)))
    for path in failed:
        text = open(path).read()
        if not re.search(r"^module\s*$", text, re.M):
            print(f"by hand: {path} is no `module` and cannot `import all`")
            continue
        me = path[:-5].replace("/", ".")
        subjects = [m for m, names in sorted(changed.items()) if m in imported(me)
                    and any(re.search(r"(?<!\w)" + re.escape(x) + r"(?!\w)", text) for x in names)]
        print(f"{path}: + import all {add_imports(path, subjects)}")


def surface(prefix):
    decls = load()
    by_module = collections.defaultdict(lambda: collections.defaultdict(list))
    for name, entry in decls.items():
        if not top(decls, name) or entry["priv"] or entry["kind"] == "thm" or is_instance(name):
            continue
        users = {m for _, m, _ in entry["users"]}
        if any(not m.startswith("Lanes") for m in users):
            mark = ""
        elif any(m.startswith("Lanes.") and not inside(prefix, m) for m in users):
            mark = "°"
        elif any(m.startswith("LanesTests") for m in users):
            mark = "†"
        else:
            mark = "·"
        short = name.replace(entry["mod"].rsplit(".", 1)[0] + ".", "", 1) if "," in prefix else name.replace(prefix + ".", "", 1)
        by_module[entry["mod"]]["types" if entry["kind"] == "ind" else "defs"].append((entry["line"], short + mark))
    for module in sorted(by_module):
        print(module)
        for kind in ("types", "defs"):
            if by_module[module][kind]:
                print(f"  {kind}: " + " ".join(x for _, x in sorted(by_module[module][kind])))


def main():
    match sys.argv[1:]:
        case ["candidates", prefix]:
            candidates(prefix)
        case ["plan", prefix, path]:
            plan(prefix, path)
        case ["apply"]:
            apply()
        case ["imports", log]:
            imports(log)
        case ["surface", prefix]:
            surface(prefix)
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
