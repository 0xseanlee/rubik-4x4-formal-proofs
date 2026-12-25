import PhysicalCube.Statement
import Std.Data.HashSet

/-!
Runs the definitions of `PhysicalCube/Statement.lean` and counts the positions at small
depth, up to rotation of the whole cube.  This is a test, not part of the proof.

Expected values: the single-slice half-turn counts 1, 36, 999, 27186 were published by
B. Norskog (2011); the quarter-turn counts come from `verification/independent_count.py`,
which has its own cube model written in Python.
-/

open PhysicalCube

deriving instance Inhabited for Face

def allPos : List Pos :=
  (List.finRange 4).flatMap fun x => (List.finRange 4).flatMap fun y => (List.finRange 4).map fun z => ⟨x, y, z⟩

def allFace : List Face := (List.finRange 3).flatMap fun a => [⟨a, false⟩, ⟨a, true⟩]

def isVisible (p : Pos) (f : Face) : Bool := p.layer f.axis == (if f.far then 3 else 0)

def stickers : List (Pos × Face) :=
  allFace.flatMap fun f => (allPos.filter (isVisible · f)).map fun p => (p, f)

def code (f : Face) : Nat := 2 * f.axis.val + (if f.far then 1 else 0)
def slot (p : Pos) (f : Face) : Nat := 6 * (16 * p.x.val + 4 * p.y.val + p.z.val) + code f

/-- A state stored as a table over all (position, face) pairs.  Turns are always applied
with the statement's own `turn`; the table only avoids re-evaluating nested closures. -/
abbrev Table := Array Face

def freeze (s : State) : Table := Id.run do
  let mut a := Array.replicate 384 default
  for (p, f) in stickers do a := a.set! (slot p f) (s p f)
  return a
def thaw (a : Table) (p : Pos) (f : Face) : Colour := a[slot p f]!

def show96 (t : Table) : String :=
  String.ofList (stickers.map fun (p, f) => Char.ofNat (48 + code (thaw t p f)))

/-- Rotation of the whole cube: all four layers of an axis. -/
def whole (a : Fin 3) (t : Table) : Table :=
  (List.finRange 4).foldl (fun t k => freeze (turn a k (thaw t))) t

/-- The 24 orientations of a position. -/
def orientations (t : Table) : List Table := Id.run do
  let y1 := whole 1 t; let y2 := whole 1 y1; let y3 := whole 1 y2
  let mut out := []
  for top in [t, y1, y2, y3, whole 0 t, whole 0 (whole 0 (whole 0 t))] do
    let mut u := top
    for _ in [0:4] do
      out := u :: out
      u := whole 2 u
  return out

/-- Name of a position up to rotation: the least sticker listing. -/
def canon (t : Table) : String :=
  ((orientations t).map show96).foldl (fun m x => if m == "" || x < m then x else m) ""

def solvedB (t : Table) : Bool := allFace.all fun f =>
  match (allPos.filter (isVisible · f)).map fun p => code (thaw t p f) with
  | [] => false
  | c :: cs => cs.all (· == c)

def neighbours (half : Bool) (t : Table) : List Table :=
  (List.finRange 3).flatMap fun a => (List.finRange 4).flatMap fun k =>
    let q := freeze (Move.apply ⟨a, k, false⟩ (thaw t))
    [q, freeze (Move.apply ⟨a, k, true⟩ (thaw t))] ++
      (if half then [freeze (Move.apply ⟨a, k, false⟩ (thaw q))] else [])

/-- Numbers of positions, up to rotation, at distance 0, 1, …, `depth` from solved. -/
def layers (half : Bool) (depth : Nat) : IO (List Nat) := do
  let mut seen : Std.HashSet String := {canon (freeze start)}
  let mut frontier := [freeze start]
  let mut out := [1]
  for _ in [0:depth] do
    let mut next := []
    for s in frontier do
      for t in neighbours half s do
        let c := canon t
        unless seen.contains c do
          seen := seen.insert c
          next := t :: next
          if solvedB t then throw (IO.userError "a position other than the start is solved")
    out := next.length :: out
    frontier := next
  return out.reverse

def expect (name : String) (got want : List Nat) : IO Bool := do
  IO.println s!"{name}: {got} {if got == want then "ok" else s!"MISMATCH, expected {want}"}"
  (← IO.getStdout).flush
  return got == want

def main : IO UInt32 := do
  let a ← expect "stickers" [stickers.length] [96]
  let b ← expect "orientations of the solved cube, all solved" [((orientations (freeze start)).map show96).eraseDups.length,
    ((orientations (freeze start)).filter solvedB).length] [24, 24]
  let c ← expect "single-slice, half turns cost 1 (Norskog)" (← layers true 3) [1, 36, 999, 27186]
  let d ← expect "single-slice, quarter turns only" (← layers false 3) [1, 24, 450, 8328]
  return if a && b && c && d then 0 else 1
