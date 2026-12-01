/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Std.Data.HashMap

/-! Language benchmarks next to `bench/go/lang/main.go`: `benchLang <bench> <n> [args]`. -/

inductive Tree where
  | nil
  | node (l r : Tree)

@[noinline] def bottom (x : UInt64) : Tree :=
  if x == 0xFFFFFFFFFFFFFFFF then .node .nil .nil else .nil

/-- The two subtrees differ in `x` so that the compiler shares neither them nor the bottom nodes. -/
def bottomUp : Nat → UInt64 → Tree
  | 0, x => .node (bottom x) .nil
  | d + 1, x => .node (bottomUp d (2 * x)) (bottomUp d (2 * x + 1))

def Tree.check : Tree → Nat
  | .nil => 0
  | .node .nil _ => 1
  | .node l r => 1 + l.check + r.check

def binaryTrees (n : Nat) : UInt64 := Id.run do
  let maxD := max n 6
  let mut sum := (bottomUp (maxD + 1) 0).check
  let long := bottomUp maxD 0
  let mut d := 4
  while d ≤ maxD do
    let iters := 1 <<< (maxD - d + 4)
    let mut c := 0
    for i in [0:iters] do
      c := c + (bottomUp d i.toUInt64).check
    sum := sum + c
    d := d + 2
  return (sum + long.check).toUInt64

def fannkuch (n : Nat) : UInt64 := Id.run do
  let mut perm1 : Array Nat := Array.range n
  let mut perm : Array Nat := Array.replicate n 0
  let mut count : Array Nat := Array.replicate n 0
  let mut maxFlips := 0
  let mut checksum : Int := 0
  let mut permCount := 0
  let mut r := n
  repeat
    while r != 1 do
      count := count.set! (r - 1) r
      r := r - 1
    for i in [0:n] do perm := perm.set! i perm1[i]!
    let mut flips := 0
    let mut k := perm[0]!
    while k != 0 do
      let mut i := 0
      let mut j := k
      while i < j do
        perm := perm.swapIfInBounds i j
        i := i + 1
        j := j - 1
      flips := flips + 1
      k := perm[0]!
    maxFlips := max maxFlips flips
    checksum := if permCount % 2 == 0 then checksum + flips else checksum - flips
    let mut next := false
    while !next do
      if r == n then return checksum.toNat.toUInt64 * 1000 + maxFlips.toUInt64
      let p0 := perm1[0]!
      for i in [0:r] do perm1 := perm1.set! i perm1[i + 1]!
      perm1 := perm1.set! r p0
      count := count.set! r (count[r]! - 1)
      if count[r]! > 0 then next := true else r := r + 1
    permCount := permCount + 1
  return 0

/-- Five bodies as x, y, z, vx, vy, vz, mass each, in one array. -/
def solarMass : Float := 4 * 3.141592653589793 * 3.141592653589793
def daysPerYear : Float := 365.24

def bodies : FloatArray := .mk #[
  0, 0, 0, 0, 0, 0, solarMass,
  4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
  1.66007664274403694e-03 * daysPerYear, 7.69901118419740425e-03 * daysPerYear,
  -6.90460016972063023e-05 * daysPerYear, 9.54791938424326609e-04 * solarMass,
  8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
  -2.76742510726862411e-03 * daysPerYear, 4.99852801234917238e-03 * daysPerYear,
  2.30417297573763929e-05 * daysPerYear, 2.85885980666130812e-04 * solarMass,
  1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
  2.96460137564761618e-03 * daysPerYear, 2.37847173959480950e-03 * daysPerYear,
  -2.96589568540237556e-05 * daysPerYear, 4.36624404335156298e-05 * solarMass,
  1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
  2.68067772490389322e-03 * daysPerYear, 1.62824170038242295e-03 * daysPerYear,
  -9.51592254519715870e-05 * daysPerYear, 5.15138902046611451e-05 * solarMass]

@[inline] def FloatArray.at (a : FloatArray) (i : Nat) : Float := a.get! i
@[inline] def FloatArray.add (a : FloatArray) (i : Nat) (d : Float) : FloatArray := a.set! i (a.get! i + d)

def advance (b : FloatArray) : FloatArray := Id.run do
  let mut b := b
  for i in [0:5] do
    for j in [i+1:5] do
      let (bi, bj) := (7 * i, 7 * j)
      let dx := b.at bi - b.at bj
      let dy := b.at (bi+1) - b.at (bj+1)
      let dz := b.at (bi+2) - b.at (bj+2)
      let d2 := dx*dx + dy*dy + dz*dz
      let mag := 0.01 / (d2 * d2.sqrt)
      let (mi, mj) := (b.at (bi+6), b.at (bj+6))
      b := b.add (bi+3) (-(dx * mj * mag))
      b := b.add (bi+4) (-(dy * mj * mag))
      b := b.add (bi+5) (-(dz * mj * mag))
      b := b.add (bj+3) (dx * mi * mag)
      b := b.add (bj+4) (dy * mi * mag)
      b := b.add (bj+5) (dz * mi * mag)
  for i in [0:5] do
    let bi := 7 * i
    b := b.add bi (0.01 * b.at (bi+3))
    b := b.add (bi+1) (0.01 * b.at (bi+4))
    b := b.add (bi+2) (0.01 * b.at (bi+5))
  return b

def energy (b : FloatArray) : Float := Id.run do
  let mut e := 0
  for i in [0:5] do
    let bi := 7 * i
    let m := b.at (bi+6)
    e := e + 0.5 * m * (b.at (bi+3) ^ 2 + b.at (bi+4) ^ 2 + b.at (bi+5) ^ 2)
    for j in [i+1:5] do
      let bj := 7 * j
      let dx := b.at bi - b.at bj
      let dy := b.at (bi+1) - b.at (bj+1)
      let dz := b.at (bi+2) - b.at (bj+2)
      e := e - m * b.at (bj+6) / (dx*dx + dy*dy + dz*dz).sqrt
  return e

def nbody (n : Nat) : UInt64 := Id.run do
  let mut b := bodies
  let mut (px, py, pz) := ((0 : Float), (0 : Float), (0 : Float))
  for i in [0:5] do
    let m := b.at (7*i+6)
    px := px + b.at (7*i+3) * m
    py := py + b.at (7*i+4) * m
    pz := pz + b.at (7*i+5) * m
  b := (b.set! 3 (-px / solarMass)).set! 4 (-py / solarMass) |>.set! 5 (-pz / solarMass)
  for _ in [0:n] do b := advance b
  return (-(energy b) * 1e9).round.toUInt64

@[inline] def evalA (i j : Nat) : Float := 1.0 / ((i+j)*(i+j+1)/2 + i + 1).toFloat

def mulAv (n : Nat) (v out : FloatArray) : FloatArray := Id.run do
  let mut out := out
  for i in [0:n] do
    let mut s := 0
    for j in [0:n] do s := s + evalA i j * v.get! j
    out := out.set! i s
  return out

def mulAtv (n : Nat) (v out : FloatArray) : FloatArray := Id.run do
  let mut out := out
  for i in [0:n] do
    let mut s := 0
    for j in [0:n] do s := s + evalA j i * v.get! j
    out := out.set! i s
  return out

def spectralNorm (n : Nat) : UInt64 := Id.run do
  let mut u : FloatArray := .mk (Array.replicate n 1)
  let mut v : FloatArray := .mk (Array.replicate n 0)
  let mut t : FloatArray := .mk (Array.replicate n 0)
  for _ in [0:10] do
    t := mulAv n u t
    v := mulAtv n t v
    t := mulAv n v t
    u := mulAtv n t u
  let mut (vbv, vv) := ((0 : Float), (0 : Float))
  for i in [0:n] do
    vbv := vbv + u.get! i * v.get! i
    vv := vv + v.get! i * v.get! i
  return ((vbv / vv).sqrt * 1e9).round.toUInt64

def mandelRows (n first last : Nat) : UInt64 := Id.run do
  let mut inside : UInt64 := 0
  for y in [first:last] do
    let ci := 2 * y.toFloat / n.toFloat - 1
    for x in [0:n] do
      let cr := 2 * x.toFloat / n.toFloat - 1.5
      let mut (zr, zi) := ((0 : Float), (0 : Float))
      let mut i := 0
      while i < 50 && zr*zr + zi*zi ≤ 4 do
        (zr, zi) := (zr*zr - zi*zi + cr, 2*zr*zi + ci)
        i := i + 1
      if i == 50 then inside := inside + 1
  return inside

/-- The rows in `workers * 16` chunks, each a `Task.spawn`. -/
def mandelbrot (n workers : Nat) : UInt64 :=
  let chunks := workers * 16
  let ts := (List.range chunks).map fun c =>
    Task.spawn fun _ => mandelRows n (n * c / chunks) (n * (c + 1) / chunks)
  ts.foldl (fun s t => s + t.get) 0

@[inline] def mix (x : UInt64) : UInt64 :=
  let x := x ^^^ (x >>> 33)
  let x := x * 0xff51afd7ed558ccd
  x ^^^ (x >>> 33)

def hashMap (n : Nat) : UInt64 := Id.run do
  let mut m : Std.HashMap UInt64 UInt64 := {}
  for i in [0:n] do m := m.insert (mix i.toUInt64) i.toUInt64
  let mut s : UInt64 := 0
  for i in [0:2*n] do
    if let some v := m[mix i.toUInt64]? then s := s + v
  return s + m.size.toUInt64


/-! Tuned: the hot loops as tail-recursive functions, whose `Float` and `Nat` arguments stay
unboxed, where a `do` loop carries its variables in a boxed tuple. -/

def escapes (cr ci : Float) : Nat → Float → Float → Bool
  | 0, _, _ => false
  | k + 1, zr, zi =>
    if zr*zr + zi*zi > 4 then true else escapes cr ci k (zr*zr - zi*zi + cr) (2*zr*zi + ci)

def mandelRow (n : Nat) (ci : Float) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | x + 1, acc =>
    let cr := 2 * x.toFloat / n.toFloat - 1.5
    mandelRow n ci x (if escapes cr ci 50 0 0 then acc else acc + 1)

def mandelRowsT (n first : Nat) : Nat → UInt64 → UInt64
  | 0, acc => acc
  | k + 1, acc => mandelRowsT n first k (mandelRow n (2 * (first + k).toFloat / n.toFloat - 1) n acc)

def mandelbrotT (n workers : Nat) : UInt64 :=
  let chunks := workers * 16
  let ts := (List.range chunks).map fun c =>
    Task.spawn fun _ => mandelRowsT n (n * c / chunks) (n * (c + 1) / chunks - n * c / chunks) 0
  ts.foldl (fun s t => s + t.get) 0

@[inline] def evalU (i j : Nat) : Float :=
  let (i, j) := (i.toUInt64, j.toUInt64)
  1.0 / ((i+j)*(i+j+1)/2 + i + 1).toFloat

def dotAv (i : Nat) (v : FloatArray) : Nat → Float → Float
  | 0, s => s
  | j + 1, s => dotAv i v j (s + evalU i j * v.get! j)

def dotAtv (i : Nat) (v : FloatArray) : Nat → Float → Float
  | 0, s => s
  | j + 1, s => dotAtv i v j (s + evalU j i * v.get! j)

def mulT (n : Nat) (t : Bool) (v out : FloatArray) : Nat → FloatArray
  | 0 => out
  | i + 1 => mulT n t v (out.set! i (if t then dotAtv i v n 0 else dotAv i v n 0)) i

def spectralNormT (n : Nat) : UInt64 := Id.run do
  let mut u : FloatArray := .mk (Array.replicate n 1)
  let mut v : FloatArray := .mk (Array.replicate n 0)
  let mut t : FloatArray := .mk (Array.replicate n 0)
  for _ in [0:10] do
    t := mulT n false u t n
    v := mulT n true t v n
    t := mulT n false v t n
    u := mulT n true t u n
  let mut (vbv, vv) := ((0 : Float), (0 : Float))
  for i in [0:n] do
    vbv := vbv + u.get! i * v.get! i
    vv := vv + v.get! i * v.get! i
  return ((vbv / vv).sqrt * 1e9).round.toUInt64

def reverse (a : Array Nat) (i j : Nat) : Array Nat :=
  if i < j then reverse (a.swapIfInBounds i j) (i + 1) (j - 1) else a
termination_by j - i

def flips (a : Array Nat) (fuel acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel + 1 =>
    let k := a[0]!
    if k == 0 then acc else flips (reverse a 0 k) fuel (acc + 1)

def copyInto (src dst : Array Nat) : Nat → Array Nat
  | 0 => dst
  | i + 1 => copyInto src (dst.set! i src[i]!) i

def rotate (a : Array Nat) (r : Nat) : Array Nat :=
  let p0 := a[0]!
  let rec go (a : Array Nat) : Nat → Nat → Array Nat
    | 0, _ => a
    | k + 1, i => go (a.set! i a[i + 1]!) k (i + 1)
  (go a r 0).set! r p0

structure Fk where
  perm1 : Array Nat
  perm : Array Nat
  count : Array Nat
  maxFlips : Nat
  checksum : Int
  permCount : Nat

def resetCounts (count : Array Nat) (r : Nat) : Nat → Array Nat × Nat
  | 0 => (count, r)
  | fuel + 1 => if r == 1 then (count, r) else resetCounts (count.set! (r - 1) r) (r - 1) fuel

def fannkuchT (n : Nat) : UInt64 :=
  let rec perms (fuel : Nat) (s : Fk) (r : Nat) : Fk :=
    match fuel with
    | 0 => s
    | fuel + 1 =>
      let (count, r) := resetCounts s.count r n
      let perm := copyInto s.perm1 s.perm n
      let f := flips perm (n * n) 0
      let s := { s with count, perm, maxFlips := max s.maxFlips f
                        checksum := if s.permCount % 2 == 0 then s.checksum + f else s.checksum - f }
      let rec advance (fuel : Nat) (s : Fk) (r : Nat) : Option (Fk × Nat) :=
        match fuel with
        | 0 => none
        | fuel + 1 =>
          if r == n then none else
          let perm1 := rotate s.perm1 r
          let count := s.count.set! r (s.count[r]! - 1)
          let s := { s with perm1, count }
          if count[r]! > 0 then some (s, r) else advance fuel s (r + 1)
      match advance (n + 1) s r with
      | none => s
      | some (s, r) => perms fuel { s with permCount := s.permCount + 1 } r
  let s := perms ((List.range n).foldl (fun f k => f * (k + 1)) 1 + 1)
    { perm1 := Array.range n, perm := Array.replicate n 0, count := Array.replicate n 0
      maxFlips := 0, checksum := 0, permCount := 0 } n
  s.checksum.toNat.toUInt64 * 1000 + s.maxFlips.toUInt64

def pair (b : FloatArray) (bi bj : Nat) : FloatArray :=
  let dx := b.at bi - b.at bj
  let dy := b.at (bi+1) - b.at (bj+1)
  let dz := b.at (bi+2) - b.at (bj+2)
  let d2 := dx*dx + dy*dy + dz*dz
  let mag := 0.01 / (d2 * d2.sqrt)
  let mi := b.at (bi+6)
  let mj := b.at (bj+6)
  let b := b.add (bi+3) (-(dx * mj * mag))
  let b := b.add (bi+4) (-(dy * mj * mag))
  let b := b.add (bi+5) (-(dz * mj * mag))
  let b := b.add (bj+3) (dx * mi * mag)
  let b := b.add (bj+4) (dy * mi * mag)
  b.add (bj+5) (dz * mi * mag)

def move (b : FloatArray) (bi : Nat) : FloatArray :=
  let b := b.add bi (0.01 * b.at (bi+3))
  let b := b.add (bi+1) (0.01 * b.at (bi+4))
  b.add (bi+2) (0.01 * b.at (bi+5))

def advanceT (b : FloatArray) : FloatArray :=
  let b := pair (pair (pair (pair b 0 7) 0 14) 0 21) 0 28
  let b := pair (pair (pair b 7 14) 7 21) 7 28
  let b := pair (pair (pair b 14 21) 14 28) 21 28
  move (move (move (move (move b 0) 7) 14) 21) 28

def steps (b : FloatArray) : Nat → FloatArray
  | 0 => b
  | k + 1 => steps (advanceT b) k

def nbodyT (n : Nat) : UInt64 := Id.run do
  let mut b := bodies
  let mut (px, py, pz) := ((0 : Float), (0 : Float), (0 : Float))
  for i in [0:5] do
    let m := b.at (7*i+6)
    px := px + b.at (7*i+3) * m
    py := py + b.at (7*i+4) * m
    pz := pz + b.at (7*i+5) * m
  b := (b.set! 3 (-px / solarMass)).set! 4 (-py / solarMass) |>.set! 5 (-pz / solarMass)
  return (-(energy (steps b n)) * 1e9).round.toUInt64

def run (b : String) (n : Nat) (args : List Nat) : Option UInt64 :=
  match b with
  | "binarytrees" => binaryTrees n
  | "fannkuch" => fannkuch n
  | "nbody" => nbody n
  | "spectralnorm" => spectralNorm n
  | "mandelbrot" => mandelbrot n (args.headD 1)
  | "hashmap" => hashMap n
  | "mandelbrot-tuned" => mandelbrotT n (args.headD 1)
  | "spectralnorm-tuned" => spectralNormT n
  | "fannkuch-tuned" => fannkuchT n
  | "nbody-tuned" => nbodyT n
  | _ => none

def main (argv : List String) : IO UInt32 := do
  let b :: n :: rest := argv | IO.eprintln "benchLang <bench> <n> [args]"; return 2
  let n := n.toNat!
  let start ← IO.monoNanosNow
  let some sum ← IO.lazyPure (fun _ => run b n (rest.map String.toNat!))
    | IO.eprintln s!"unknown benchmark {b}"; return 2
  let ms := ((← IO.monoNanosNow) - start) / 100000
  IO.println s!"{b} {n} {ms / 10}.{ms % 10} {sum}"
  return 0
