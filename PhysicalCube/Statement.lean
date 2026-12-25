/-!
# The statement: `G_SSQTM(4×4×4) ≥ 38`

This file is the complete trusted statement.  It imports nothing and uses no
definition of the `Rubik4x4` library, so a reader only has to agree that the
definitions below describe the ordinary six-colour 4×4×4 cube and the single-slice
quarter-turn metric.  `PhysicalCube/Proof.lean` proves it; `PhysicalCube/ModelTests.lean`
compares small-depth position counts of this model with an independent program and
with published values.

Deliberate differences from the library model:
* no packed numerals; layers are turned by explicit rotation formulas;
* a state is *solved* when each of the six faces shows a single colour, instead of
  being a rotation of the start state.  This is what one checks on a real cube, and it
  makes the claim no weaker: every solved orientation is accepted.
-/

namespace PhysicalCube

/-- Position of a cubie; each coordinate numbers the four layers of an axis. -/
structure Pos where
  x : Fin 4
  y : Fin 4
  z : Fin 4
  deriving DecidableEq

/-- The layer containing `p`, counted along axis `a` (0 = x, 1 = y, 2 = z). -/
def Pos.layer (p : Pos) (a : Fin 3) : Fin 4 :=
  match a with
  | 0 => p.x
  | 1 => p.y
  | 2 => p.z

/-- One of the six faces: the side of layer 3 (`far = true`) or of layer 0 of an axis. -/
structure Face where
  axis : Fin 3
  far : Bool
  deriving DecidableEq

/-- The cubie at `p` has a sticker on face `f`. -/
def Visible (p : Pos) (f : Face) : Prop := p.layer f.axis = if f.far then 3 else 0

/-- Colours are named after the face they occupy on the solved cube. -/
abbrev Colour := Face

/-- Colour seen at each cubie position on each face (meaningful where `Visible`). -/
abbrev State := Pos → Face → Colour

/-- The solved cube in its reference orientation. -/
def start : State := fun _ f => f

/-- Quarter rotation of space about axis `a`, acting on positions. -/
def rotPos (a : Fin 3) (p : Pos) : Pos :=
  match a with
  | 0 => ⟨p.x, p.z.rev, p.y⟩
  | 1 => ⟨p.z, p.y, p.x.rev⟩
  | 2 => ⟨p.y.rev, p.x, p.z⟩

/-- The same rotation acting on face directions. -/
def rotFace (a : Fin 3) (f : Face) : Face :=
  if f.axis = a then f
  else if f.axis = a + 1 then ⟨a + 2, f.far⟩
  else ⟨a + 1, !f.far⟩

/-- Turn the single layer `k` of axis `a` by 90°; all other layers stay. -/
def turn (a : Fin 3) (k : Fin 4) (s : State) : State := fun p f =>
  if p.layer a = k then s (rotPos a p) (rotFace a f) else s p f

/-- States that can be produced on a real cube without taking it apart. -/
inductive Reachable : State → Prop
  | start : Reachable start
  | turn (a : Fin 3) (k : Fin 4) {s : State} : Reachable s → Reachable (turn a k s)

/-- A move of the metric: one layer, outer or inner, by 90° in either direction. -/
structure Move where
  axis : Fin 3
  layer : Fin 4
  back : Bool

/-- `back` is the opposite direction, i.e. three forward quarters. A half turn is two moves. -/
def Move.apply (m : Move) (s : State) : State :=
  if m.back then turn m.axis m.layer (turn m.axis m.layer (turn m.axis m.layer s))
  else turn m.axis m.layer s

def run : List Move → State → State
  | [], s => s
  | m :: rest, s => run rest (m.apply s)

/-- Every face shows one colour. -/
def Solved (s : State) : Prop :=
  ∀ (f : Face) (p q : Pos), Visible p f → Visible q f → s p f = s q f

def SolvableIn (n : Nat) (s : State) : Prop :=
  ∃ w : List Move, w.length ≤ n ∧ Solved (run w s)

/-- Some reachable position needs at least 38 single-slice quarter turns. -/
def Statement : Prop := ∃ s : State, Reachable s ∧ ¬ SolvableIn 37 s

end PhysicalCube
