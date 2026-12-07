#!/usr/bin/env python3
"""Make a list of definitions `private` where nothing pinned stands in the way.

From the repository root, on a tree that is committed (so `git checkout` undoes a run):

  scripts/visibility/uses.sh Lanes.Db                                   # the data, after a full build
  scripts/visibility/plan.py plan Lanes.Db scripts/visibility/db-candidates.txt
  scripts/visibility/plan.py apply                                      # once per `uses.sh` run
  lake build Lanes Lanes.Proofs Lanes.Semantics Lanes.Services Lanes.Testing LanesTests 2>&1 | tee build.log
  scripts/visibility/plan.py imports build.log                          # then build again
  scripts/visibility/plan.py surface Lanes.Db                           # what is still public

`plan` reads `.lake/visibility/*.tsv` and writes `.lake/visibility/plan.json`:

- A candidate is pinned, and stays public, when a module outside the prefix names it (an example,
  the bench, `LanesTests`, another layer), when a `#print axioms` gate or `docs/CLAIMS.md` names
  it, or when it is in the signature of a public type, of a definition that is no candidate, or
  of anything pinned. The reason of each is printed.
- A theorem with a private definition in its statement becomes private with it.
- A public definition whose body calls a private one gets `@[no_expose]`: an exposed body may
  not name a private declaration.
- A module of the prefix that names a private declaration of another gets `import all` of it.

`apply` edits the sources at the line numbers of the data, so it runs once per `uses.sh` run:
rebuild and run `uses.sh` again before a second wave. `imports` reads a build log and gives each
failing module `import all` of the modules it imports whose changed names its source has; an
`import all` of a module that is not imported is removed. What is left is by hand: a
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


def load():
    decls = {}
    for path in glob.glob(f"{CACHE}/*.tsv"):
        for line in open(path):
            fields = line.rstrip("\n").split("\t")
            if len(fields) < 8:
                continue
            name, module, kind, private, line_no, aux, projection, users = fields
            entry = decls.setdefault(name, dict(
                mod=module, kind=kind, priv=private == "true", line=int(line_no),
                aux=aux == "true", proj=projection == "true", users=set()))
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


def plan(prefix, candidates_path):
    decls = load()
    gates = set()
    for path in glob.glob("LanesTests/Axioms/*.lean") + glob.glob("examples/*/Proofs/Axioms.lean"):
        gates |= set(re.findall(r"#print axioms\s+(\S+)", open(path).read()))
    claims = set(re.findall(r"`([A-Za-z_][\w.'?!]*)`", open("docs/CLAIMS.md").read()))
    candidates = [l.strip() for l in open(candidates_path) if l.strip() and not l.startswith("#")]
    unknown = [n for n in candidates if n not in decls]
    if unknown:
        sys.exit(f"plan.py: not declarations of {prefix}: {unknown}")
    private, why = set(), {}

    def pinned(name):
        if name in gates or name in claims or name.replace("Lanes.", "", 1) in claims:
            return "a gate or a claim names it"
        for _, module, _ in decls[name]["users"]:
            if not module.startswith(prefix + "."):
                return f"used by {module}"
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
            if decls[owner]["kind"] == "abbrev" or is_instance(owner):
                exposed_anyway.append((name, owner))
            no_expose.add(owner)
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
                r"^(\s*)((?:@\[[^\]]*\]\s*)?)((?:private |protected |noncomputable |public )*)" + KEYWORD, lines[i])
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
    failed = sorted(set(re.findall(r"^error: ((?:Lanes|LanesTests)/[\w/]+\.lean):\d", open(log_path).read(), re.M)))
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
        elif any(m.startswith("Lanes.") and not m.startswith(prefix + ".") for m in users):
            mark = "°"
        elif any(m.startswith("LanesTests") for m in users):
            mark = "†"
        else:
            mark = "·"
        short = name.replace(prefix + ".", "", 1)
        by_module[entry["mod"]]["types" if entry["kind"] == "ind" else "defs"].append((entry["line"], short + mark))
    for module in sorted(by_module):
        print(module)
        for kind in ("types", "defs"):
            if by_module[module][kind]:
                print(f"  {kind}: " + " ".join(x for _, x in sorted(by_module[module][kind])))


def main():
    match sys.argv[1:]:
        case ["plan", prefix, candidates]:
            plan(prefix, candidates)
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
