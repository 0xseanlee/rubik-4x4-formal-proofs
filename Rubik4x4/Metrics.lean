/-
  Rubik4x4/Metrics.lean
  Exact move metrics (BTM, SSTM, SSQTM), canonical alternating-axis normal form,
  exact A(q, c) axis-block tables, and the SSQTM parity theorem.
-/

import Rubik4x4.CubeModel

namespace Rubik4x4

/-- A block move on axis `a`, turning contiguous layers `lo..hi` by `angle + 1` quarter-turns. -/
structure Move where
  axis  : Fin 3
  lo    : Fin 4
  hi    : Fin 4
  angle : Fin 3  -- 0 => 90°, 1 => 180°, 2 => 270°
  deriving DecidableEq, Repr

inductive Metric where
  | BTM
  | SSTM
  | SSQTM
  deriving DecidableEq, Repr

def Metric.valid (M : Metric) (m : Move) : Bool :=
  match M with
  | .BTM   => m.lo.val ≤ m.hi.val && !(m.lo.val == 0 && m.hi.val == 3)
  | .SSTM  => m.lo.val == m.hi.val
  | .SSQTM => m.lo.val == m.hi.val && (m.angle.val == 0 || m.angle.val == 2)

/-- Permutation of a single move (product of layer turns from `lo` to `hi`). -/
def Move.perm (m : Move) : Perm :=
  let k := m.angle.val + 1
  let p0 := if m.lo.val ≤ 0 && 0 ≤ m.hi.val then (layerTurn m.axis 0).pow k else Perm.id
  let p1 := if m.lo.val ≤ 1 && 1 ≤ m.hi.val then (layerTurn m.axis 1).pow k else Perm.id
  let p2 := if m.lo.val ≤ 2 && 2 ≤ m.hi.val then (layerTurn m.axis 2).pow k else Perm.id
  let p3 := if m.lo.val ≤ 3 && 3 ≤ m.hi.val then (layerTurn m.axis 3).pow k else Perm.id
  (p0.comp p1).comp (p2.comp p3)

def evalMoves : List Move → Perm
  | [] => Perm.id
  | m :: rest => m.perm.comp (evalMoves rest)

def applyMoves (w : List Move) (s : CubeState) : CubeState :=
  act (evalMoves w) s

/-- A cube state `s` is solvable in `≤ d` moves under metric `M` iff some sequence of `≤ d`
    valid moves takes `s` to a proper whole-cube rotation of `solved`. -/
def SolvableIn (M : Metric) (d : Nat) (s : CubeState) : Prop :=
  ∃ w : List Move, (∀ m ∈ w, M.valid m = true) ∧ w.length ≤ d ∧ IsSolved (applyMoves w s)

/-- Anchored axis block `u : Fin 64` encodes `(u1, u2, u3) ∈ (ℤ/4)^3` via `u = u1 + 4*u2 + 16*u3`. -/
abbrev AxisBlock := Fin 64

def blockU1 (u : AxisBlock) : Nat := u.val % 4
def blockU2 (u : AxisBlock) : Nat := (u.val / 4) % 4
def blockU3 (u : AxisBlock) : Nat := u.val / 16

def blockAdd (u v : AxisBlock) : AxisBlock :=
  let a1 := (blockU1 u + blockU1 v) % 4
  let a2 := (blockU2 u + blockU2 v) % 4
  let a3 := (blockU3 u + blockU3 v) % 4
  ⟨a1 + 4 * a2 + 16 * a3, by omega⟩

def blockNeg (u : AxisBlock) : AxisBlock :=
  let a1 := (4 - blockU1 u) % 4
  let a2 := (4 - blockU2 u) % 4
  let a3 := (4 - blockU3 u) % 4
  ⟨a1 + 4 * a2 + 16 * a3, by omega⟩

def blockPerm (a : Fin 3) (u : AxisBlock) : Perm :=
  ((layerTurn a 1).pow (blockU1 u)).comp
    (((layerTurn a 2).pow (blockU2 u)).comp ((layerTurn a 3).pow (blockU3 u)))

theorem blockPerm_inAnchored (a : Fin 3) (u : AxisBlock) : InAnchored (blockPerm a u) := by
  unfold blockPerm
  have h1 : InAnchored (layerTurn a 1) := by
    have h := InAnchored.step a ⟨0, by omega⟩ InAnchored.id
    change InAnchored (Perm.id.comp (layerTurn a 1)) at h
    rwa [Perm.id_comp (layerTurn_isCanon a 1)] at h
  have h2 : InAnchored (layerTurn a 2) := by
    have h := InAnchored.step a ⟨1, by omega⟩ InAnchored.id
    change InAnchored (Perm.id.comp (layerTurn a 2)) at h
    rwa [Perm.id_comp (layerTurn_isCanon a 2)] at h
  have h3 : InAnchored (layerTurn a 3) := by
    have h := InAnchored.step a ⟨2, by omega⟩ InAnchored.id
    change InAnchored (Perm.id.comp (layerTurn a 3)) at h
    rwa [Perm.id_comp (layerTurn_isCanon a 3)] at h
  exact inAnchored_comp (inAnchored_pow h1 _) (inAnchored_comp (inAnchored_pow h2 _) (inAnchored_pow h3 _))

theorem blockPerm_zero (a : Fin 3) : blockPerm a ⟨0, by omega⟩ = Perm.id := by
  revert a; decide +kernel

theorem layerTurn_pow_comm (a : Fin 3) (l1 l2 : Fin 4) (n1 n2 : Nat) :
    ((layerTurn a l1).pow n1).comp ((layerTurn a l2).pow n2) =
    ((layerTurn a l2).pow n2).comp ((layerTurn a l1).pow n1) := by
  have h1 : ∀ m, (layerTurn a l1).comp ((layerTurn a l2).pow m) =
      ((layerTurn a l2).pow m).comp (layerTurn a l1) := by
    intro m
    induction m with
    | zero => simp [Perm.pow, Perm.comp_id (layerTurn_isCanon a l1), Perm.id_comp (layerTurn_isCanon a l1)]
    | succ k ih =>
      simp only [Perm.pow]
      rw [← Perm.comp_assoc, layerTurn_comm_same_axis a l1 l2, Perm.comp_assoc, ih, ← Perm.comp_assoc]
  induction n1 with
  | zero =>
    simp [Perm.pow, Perm.id_comp (Perm.isCanon_pow (layerTurn_isCanon a l2) n2),
          Perm.comp_id (Perm.isCanon_pow (layerTurn_isCanon a l2) n2)]
  | succ k ih =>
    simp only [Perm.pow]
    rw [Perm.comp_assoc, ih, ← Perm.comp_assoc, h1 n2, Perm.comp_assoc]

theorem layerTurn_pow_mod4 (a : Fin 3) (l : Fin 4) (n : Nat) :
    (layerTurn a l).pow (n % 4) = (layerTurn a l).pow n := by
  have h4 : ∀ q, (layerTurn a l).pow (4 * q) = Perm.id := by
    intro q
    induction q with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, Perm.pow_add (layerTurn_isCanon a l), ih,
          Perm.id_comp (Perm.isCanon_pow (layerTurn_isCanon a l) 4)]
      exact layerTurn_pow4 a l
  conv => rhs; rw [← Nat.div_add_mod n 4]
  rw [Perm.pow_add (layerTurn_isCanon a l), h4, Perm.id_comp (Perm.isCanon_pow (layerTurn_isCanon a l) _)]

theorem blockPerm_comp (a : Fin 3) (u v : AxisBlock) :
    (blockPerm a u).comp (blockPerm a v) = blockPerm a (blockAdd u v) := by
  unfold blockPerm blockAdd blockU1 blockU2 blockU3
  dsimp only
  have h1e : ((u.val % 4 + v.val % 4) % 4 + 4 * ((u.val / 4 % 4 + v.val / 4 % 4) % 4) +
      16 * ((u.val / 16 + v.val / 16) % 4)) % 4 = (u.val % 4 + v.val % 4) % 4 := by omega
  have h2e : ((u.val % 4 + v.val % 4) % 4 + 4 * ((u.val / 4 % 4 + v.val / 4 % 4) % 4) +
      16 * ((u.val / 16 + v.val / 16) % 4)) / 4 % 4 = (u.val / 4 % 4 + v.val / 4 % 4) % 4 := by omega
  have h3e : ((u.val % 4 + v.val % 4) % 4 + 4 * ((u.val / 4 % 4 + v.val / 4 % 4) % 4) +
      16 * ((u.val / 16 + v.val / 16) % 4)) / 16 = (u.val / 16 + v.val / 16) % 4 := by omega
  rw [h1e, h2e, h3e]
  rw [layerTurn_pow_mod4 a 1 (u.val % 4 + v.val % 4),
      layerTurn_pow_mod4 a 2 (u.val / 4 % 4 + v.val / 4 % 4),
      layerTurn_pow_mod4 a 3 (u.val / 16 + v.val / 16)]
  rw [Perm.pow_add (layerTurn_isCanon a 1), Perm.pow_add (layerTurn_isCanon a 2),
      Perm.pow_add (layerTurn_isCanon a 3)]
  let x1 := (layerTurn a 1).pow (u.val % 4)
  let x2 := (layerTurn a 2).pow (u.val / 4 % 4)
  let x3 := (layerTurn a 3).pow (u.val / 16)
  let y1 := (layerTurn a 1).pow (v.val % 4)
  let y2 := (layerTurn a 2).pow (v.val / 4 % 4)
  let y3 := (layerTurn a 3).pow (v.val / 16)
  change (x1.comp (x2.comp x3)).comp (y1.comp (y2.comp y3)) =
    (x1.comp y1).comp ((x2.comp y2).comp (x3.comp y3))
  have hc31 : x3.comp y1 = y1.comp x3 := layerTurn_pow_comm a 3 1 _ _
  have hc21 : x2.comp y1 = y1.comp x2 := layerTurn_pow_comm a 2 1 _ _
  have hc32 : x3.comp y2 = y2.comp x3 := layerTurn_pow_comm a 3 2 _ _
  calc (x1.comp (x2.comp x3)).comp (y1.comp (y2.comp y3))
    = x1.comp ((x2.comp (x3.comp y1)).comp (y2.comp y3)) := by simp [Perm.comp_assoc]
    _ = x1.comp ((x2.comp (y1.comp x3)).comp (y2.comp y3)) := by rw [hc31]
    _ = x1.comp (((x2.comp y1).comp x3).comp (y2.comp y3)) := by simp [Perm.comp_assoc]
    _ = x1.comp (((y1.comp x2).comp x3).comp (y2.comp y3)) := by rw [hc21]
    _ = (x1.comp y1).comp (x2.comp ((x3.comp y2).comp y3)) := by simp [Perm.comp_assoc]
    _ = (x1.comp y1).comp (x2.comp ((y2.comp x3).comp y3)) := by rw [hc32]
    _ = (x1.comp y1).comp ((x2.comp y2).comp (x3.comp y3)) := by simp [Perm.comp_assoc]

theorem blockPerm_neg_right (a : Fin 3) (u : AxisBlock) :
    (blockPerm a u).comp (blockPerm a (blockNeg u)) = Perm.id := by
  rw [blockPerm_comp]
  have h : blockAdd u (blockNeg u) = ⟨0, by omega⟩ := by
    unfold blockAdd blockNeg blockU1 blockU2 blockU3
    apply Fin.ext; dsimp; omega
  rw [h, blockPerm_zero]

/-- Exact single-axis generator block `u` for a move `m` (after factoring out layer-0 whole rotation). -/
def moveAncBlock (m : Move) : AxisBlock :=
  let k := m.angle.val + 1
  let e0 := if m.lo.val == 0 then k else 0
  let v1 := ((if m.lo.val ≤ 1 && 1 ≤ m.hi.val then k else 0) + 4 - e0) % 4
  let v2 := ((if m.lo.val ≤ 2 && 2 ≤ m.hi.val then k else 0) + 4 - e0) % 4
  let v3 := ((if m.lo.val ≤ 3 && 3 ≤ m.hi.val then k else 0) + 4 - e0) % 4
  ⟨v1 + 4 * v2 + 16 * v3, by omega⟩

def moveRot (m : Move) : Perm :=
  if m.lo.val == 0 then (wholeTurn m.axis).pow (m.angle.val + 1) else Perm.id

theorem moveRot_inRot (m : Move) : InRot (moveRot m) := by
  unfold moveRot
  split
  · have h := inRot_wholeTurn m.axis
    have h2 : ∀ n, InRot ((wholeTurn m.axis).pow n) := by
      intro n; induction n with
      | zero => exact InRot.id
      | succ k ih => exact inRot_comp h ih
    exact h2 _
  · exact InRot.id

def allMoves : List Move :=
  (List.finRange 3).flatMap fun a =>
  (List.finRange 4).flatMap fun lo =>
  (List.finRange 4).flatMap fun hi =>
  (List.finRange 3).map fun ang => ⟨a, lo, hi, ang⟩

theorem mem_allMoves (m : Move) : m ∈ allMoves := by
  cases m with | mk a lo hi ang =>
  simp only [allMoves, List.mem_flatMap, List.mem_map]
  exact ⟨a, List.mem_finRange a, lo, List.mem_finRange lo, hi, List.mem_finRange hi, ang, List.mem_finRange ang, rfl⟩

theorem movePerm_factor_all :
    ∀ m ∈ allMoves, Metric.BTM.valid m = true →
      m.perm = (blockPerm m.axis (moveAncBlock m)).comp (moveRot m) := by
  decide +kernel

theorem movePerm_factor (m : Move) (hm : Metric.BTM.valid m = true) :
    m.perm = (blockPerm m.axis (moveAncBlock m)).comp (moveRot m) :=
  movePerm_factor_all m (mem_allMoves m) hm

/-- Conjugating any valid move `m` by any `wholeTurn a` yields a valid move in the same metric. -/
theorem wholeTurn_conj_move_all (M : Metric) :
    ∀ (a : Fin 3) (m : Move), m ∈ allMoves → M.valid m = true →
      ∃ m' ∈ allMoves, M.valid m' = true ∧
        (wholeTurn a).comp m.perm = m'.perm.comp (wholeTurn a) := by
  cases M <;> decide +kernel

theorem inRot_conj_move {M : Metric} {r : Perm} (hr : InRot r) (m : Move) (hm : M.valid m = true) :
    ∃ m' : Move, M.valid m' = true ∧ r.comp m.perm = m'.perm.comp r := by
  induction hr generalizing m with
  | id =>
    refine ⟨m, hm, ?_⟩
    have hc : m.perm.IsCanon := by unfold Move.perm; exact Perm.isCanon_comp _ _
    rw [Perm.id_comp hc, Perm.comp_id hc]
  | @step a r0 hr0 ih =>
    obtain ⟨m1, _, hm1, h1⟩ := wholeTurn_conj_move_all M a m (mem_allMoves m) hm
    obtain ⟨m2, hm2, h2⟩ := ih m1 hm1
    refine ⟨m2, hm2, ?_⟩
    calc (r0.comp (wholeTurn a)).comp m.perm
      = r0.comp ((wholeTurn a).comp m.perm) := Perm.comp_assoc _ _ _
      _ = r0.comp (m1.perm.comp (wholeTurn a)) := by rw [h1]
      _ = (r0.comp m1.perm).comp (wholeTurn a) := (Perm.comp_assoc _ _ _).symm
      _ = (m2.perm.comp r0).comp (wholeTurn a) := by rw [h2]
      _ = m2.perm.comp (r0.comp (wholeTurn a)) := Perm.comp_assoc _ _ _

/-- Exact packed 192-bit `blockDist` tables (3 bits per `u ∈ 0..63`), verified via triangle inequality below. -/
def distPacked (M : Metric) : Nat :=
  match M with
  | .BTM   => 0x29149a492491492451492491492692489491291451489248
  | .SSTM  => 0x29249a4d249149a4526924914d269248a491491491491248
  | .SSQTM => 0x29a4e371a4d14e369c8d371a71a8d368a4d14d171a4d1288

def blockDist (M : Metric) (u : AxisBlock) : Nat :=
  (distPacked M >>> (u.val * 3)) &&& 7

theorem blockDist_zero (M : Metric) : blockDist M ⟨0, by omega⟩ = 0 := by
  cases M <;> decide +kernel

theorem blockDist_neg (M : Metric) : ∀ u : AxisBlock, blockDist M (blockNeg u) = blockDist M u := by
  cases M <;> decide +kernel

theorem blockDist_tri (M : Metric) :
    ∀ (m : Move), m ∈ allMoves → M.valid m = true → ∀ u : AxisBlock,
      blockDist M (blockAdd u (moveAncBlock m)) ≤ blockDist M u + 1 := by
  cases M <;> decide +kernel

/-- Canonical alternating-axis word: list of `(axis, block)` with `u ≠ 0` and no two adjacent
    entries sharing the same axis. -/
abbrev CanWord := List (Fin 3 × AxisBlock)

def IsCanonical : CanWord → Bool
  | [] => true
  | (_, u) :: [] => u.val != 0
  | (a1, u1) :: (a2, u2) :: rest => u1.val != 0 && a1 != a2 && IsCanonical ((a2, u2) :: rest)

def wordCost (M : Metric) : CanWord → Nat
  | [] => 0
  | (_, u) :: rest => blockDist M u + wordCost M rest

def evalCanWord : CanWord → Perm
  | [] => Perm.id
  | (a, u) :: rest => (blockPerm a u).comp (evalCanWord rest)

theorem evalCanWord_inAnchored (w : CanWord) : InAnchored (evalCanWord w) := by
  induction w with
  | nil => exact InAnchored.id
  | cons hd tl ih => exact inAnchored_comp (blockPerm_inAnchored hd.1 hd.2) ih

def revNegCanWord : CanWord → CanWord
  | [] => []
  | (a, u) :: rest => revNegCanWord rest ++ [(a, blockNeg u)]

theorem evalCanWord_append (w1 w2 : CanWord) :
    evalCanWord (w1 ++ w2) = (evalCanWord w1).comp (evalCanWord w2) := by
  induction w1 with
  | nil => simp [evalCanWord, Perm.id_comp (inAnchored_isCanon (evalCanWord_inAnchored w2))]
  | cons hd tl ih => simp [evalCanWord, ih, Perm.comp_assoc]

theorem evalCanWord_revNeg (w : CanWord) :
    (evalCanWord w).comp (evalCanWord (revNegCanWord w)) = Perm.id := by
  induction w with
  | nil => exact Perm.id_comp Perm.isCanon_id
  | cons hd tl ih =>
    simp only [evalCanWord, revNegCanWord, evalCanWord_append]
    calc ((blockPerm hd.1 hd.2).comp (evalCanWord tl)).comp
           ((evalCanWord (revNegCanWord tl)).comp ((blockPerm hd.1 (blockNeg hd.2)).comp Perm.id))
      = (blockPerm hd.1 hd.2).comp (((evalCanWord tl).comp (evalCanWord (revNegCanWord tl))).comp
          ((blockPerm hd.1 (blockNeg hd.2)).comp Perm.id)) := by simp [Perm.comp_assoc]
      _ = (blockPerm hd.1 hd.2).comp (Perm.id.comp ((blockPerm hd.1 (blockNeg hd.2)).comp Perm.id)) := by rw [ih]
      _ = (blockPerm hd.1 hd.2).comp (blockPerm hd.1 (blockNeg hd.2)) := by
          rw [Perm.comp_id (inAnchored_isCanon (blockPerm_inAnchored _ _)),
              Perm.id_comp (inAnchored_isCanon (blockPerm_inAnchored _ _))]
      _ = Perm.id := blockPerm_neg_right hd.1 hd.2

theorem isCanonical_append_singleton {w : CanWord} {a : Fin 3} {u : AxisBlock}
    (hw : IsCanonical w = true) (hu : u.val ≠ 0)
    (hlast : ∀ a0 u0, w.getLast? = some (a0, u0) → a0 ≠ a) :
    IsCanonical (w ++ [(a, u)]) = true := by
  induction w with
  | nil => simp [IsCanonical, hu]
  | cons hd tl ih =>
    cases tl with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsCanonical, Bool.and_eq_true, bne_iff_ne]
      have h1 : hd.2.val ≠ 0 := by simpa [IsCanonical] using hw
      have h2 : hd.1 ≠ a := hlast hd.1 hd.2 (by simp)
      exact ⟨⟨h1, h2⟩, hu⟩
    | cons hd2 tl2 =>
      simp only [List.cons_append, IsCanonical, Bool.and_eq_true, bne_iff_ne] at hw ⊢
      refine ⟨hw.1, ih hw.2 ?_⟩
      intro a0 u0 hgl
      exact hlast a0 u0 (by simpa using hgl)

theorem isCanonical_revNeg {w : CanWord} (hw : IsCanonical w = true) :
    IsCanonical (revNegCanWord w) = true := by
  induction w with
  | nil => rfl
  | cons hd tl ih =>
    cases tl with
    | nil =>
      have h1 : hd.2.val ≠ 0 := by simpa [IsCanonical] using hw
      have hneg : (blockNeg hd.2).val ≠ 0 := by
        unfold blockNeg blockU1 blockU2 blockU3; dsimp; omega
      simp [revNegCanWord, IsCanonical, hneg]
    | cons hd2 tl2 =>
      simp only [IsCanonical, Bool.and_eq_true, bne_iff_ne] at hw
      have hneg : (blockNeg hd.2).val ≠ 0 := by
        unfold blockNeg blockU1 blockU2 blockU3; dsimp; omega
      simp only [revNegCanWord]
      apply isCanonical_append_singleton (ih hw.2) hneg
      intro a0 u0 hgl
      have hhead : (revNegCanWord (hd2 :: tl2)).getLast? = some (hd2.1, blockNeg hd2.2) := by
        simp [revNegCanWord]
      rw [hhead] at hgl
      injection hgl with hpair
      have ha : hd2.1 = a0 := congrArg Prod.fst hpair
      rw [← ha]; exact hw.1.2.symm

theorem wordCost_append (M : Metric) (w1 w2 : CanWord) :
    wordCost M (w1 ++ w2) = wordCost M w1 + wordCost M w2 := by
  induction w1 with
  | nil => simp [wordCost]
  | cons hd tl ih => simp [wordCost, ih, Nat.add_assoc]

theorem wordCost_revNeg (M : Metric) (w : CanWord) :
    wordCost M (revNegCanWord w) = wordCost M w := by
  induction w with
  | nil => rfl
  | cons hd tl ih =>
    simp [revNegCanWord, wordCost_append, wordCost, ih, blockDist_neg, Nat.add_comm]

/-- Prepend `(a, u)` at the front of a canonical word, merging if the first axis is `a`. -/
def consBlock (a : Fin 3) (u : AxisBlock) : CanWord → CanWord
  | [] => if u.val == 0 then [] else [(a, u)]
  | (a0, u0) :: rest =>
    if a == a0 then
      let s := blockAdd u u0
      if s.val == 0 then rest else (a0, s) :: rest
    else if u.val == 0 then (a0, u0) :: rest else (a, u) :: (a0, u0) :: rest

theorem evalCanWord_consBlock (a : Fin 3) (u : AxisBlock) (w : CanWord) :
    evalCanWord (consBlock a u w) = (blockPerm a u).comp (evalCanWord w) := by
  cases w with
  | nil =>
    dsimp only [consBlock]
    by_cases hu : u.val = 0
    · have hu0 : u = ⟨0, by omega⟩ := Fin.ext hu
      simp only [hu, beq_self_eq_true, ↓reduceIte, evalCanWord]
      rw [hu0, blockPerm_zero, Perm.id_comp Perm.isCanon_id]
    · have hne : (u.val == 0) = false := beq_false_of_ne hu
      simp [hne, evalCanWord]
  | cons hd tl =>
    cases hd with | mk a0 u0 =>
    dsimp only [consBlock]
    by_cases ha : a = a0
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : (blockAdd u u0).val = 0
      · have h0 : blockAdd u u0 = ⟨0, by omega⟩ := Fin.ext hs
        simp only [hs, beq_self_eq_true, ↓reduceIte, evalCanWord]
        rw [← Perm.comp_assoc, blockPerm_comp, h0, blockPerm_zero,
            Perm.id_comp (inAnchored_isCanon (evalCanWord_inAnchored tl))]
      · have hne : ((blockAdd u u0).val == 0) = false := beq_false_of_ne hs
        simp only [hne, Bool.false_eq_true, ↓reduceIte, evalCanWord]
        rw [← Perm.comp_assoc, blockPerm_comp]
    · have hne : (a == a0) = false := beq_false_of_ne ha
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : u.val = 0
      · have h0 : u = ⟨0, by omega⟩ := Fin.ext hu
        simp only [hu, beq_self_eq_true, ↓reduceIte]
        rw [h0, blockPerm_zero, Perm.id_comp (inAnchored_isCanon (evalCanWord_inAnchored _))]
      · have hnu : (u.val == 0) = false := beq_false_of_ne hu
        simp [hnu, evalCanWord]

theorem isCanonical_consBlock (a : Fin 3) (u : AxisBlock) {w : CanWord} (hw : IsCanonical w = true) :
    IsCanonical (consBlock a u w) = true := by
  cases w with
  | nil =>
    dsimp only [consBlock]
    by_cases hu : u.val = 0
    · simp [hu, IsCanonical]
    · have hnu : (u.val == 0) = false := beq_false_of_ne hu
      simp [hnu, IsCanonical, hu]
  | cons hd tl =>
    cases hd with | mk a0 u0 =>
    dsimp only [consBlock]
    by_cases ha : a = a0
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : (blockAdd u u0).val = 0
      · simp only [hs, beq_self_eq_true, ↓reduceIte]
        cases tl with
        | nil => rfl
        | cons hd2 tl2 =>
          simp only [IsCanonical, Bool.and_eq_true] at hw
          exact hw.2
      · have hns : ((blockAdd u u0).val == 0) = false := beq_false_of_ne hs
        simp only [hns, Bool.false_eq_true, ↓reduceIte]
        cases tl with
        | nil => simp [IsCanonical, hs]
        | cons hd2 tl2 =>
          simp only [IsCanonical, Bool.and_eq_true, bne_iff_ne] at hw ⊢
          exact ⟨⟨hs, hw.1.2⟩, hw.2⟩
    · have hne : (a == a0) = false := beq_false_of_ne ha
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : u.val = 0
      · simp [hu, hw]
      · have hnu : (u.val == 0) = false := beq_false_of_ne hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte, IsCanonical, Bool.and_eq_true, bne_iff_ne]
        exact ⟨⟨hu, ha⟩, hw⟩

theorem wordCost_consBlock (M : Metric) (m : Move) (hm : M.valid m = true) (w : CanWord) :
    wordCost M (consBlock m.axis (moveAncBlock m) w) ≤ wordCost M w + 1 := by
  have htri := blockDist_tri M m (mem_allMoves m) hm
  have h1 : blockDist M (moveAncBlock m) ≤ 1 := by
    have h := htri ⟨0, by omega⟩
    have hz : blockAdd ⟨0, by omega⟩ (moveAncBlock m) = moveAncBlock m := by
      unfold blockAdd blockU1 blockU2 blockU3
      apply Fin.ext; dsimp; omega
    rw [hz, blockDist_zero] at h
    exact h
  cases w with
  | nil =>
    dsimp only [consBlock]
    by_cases hu : (moveAncBlock m).val = 0
    · simp [hu, wordCost]
    · have hnu : ((moveAncBlock m).val == 0) = false := beq_false_of_ne hu
      simp [hnu, wordCost, h1]
  | cons hd tl =>
    cases hd with | mk a0 u0 =>
    dsimp only [consBlock]
    by_cases ha : m.axis = a0
    · subst ha
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : (blockAdd (moveAncBlock m) u0).val = 0
      · simp only [hs, beq_self_eq_true, ↓reduceIte, wordCost]; omega
      · have hns : ((blockAdd (moveAncBlock m) u0).val == 0) = false := beq_false_of_ne hs
        simp only [hns, Bool.false_eq_true, ↓reduceIte, wordCost]
        have hcomm : blockAdd (moveAncBlock m) u0 = blockAdd u0 (moveAncBlock m) := by
          unfold blockAdd blockU1 blockU2 blockU3
          apply Fin.ext; dsimp; omega
        rw [hcomm]
        have h := htri u0
        omega
    · have hne : (m.axis == a0) = false := beq_false_of_ne ha
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : (moveAncBlock m).val = 0
      · simp only [hu, beq_self_eq_true, ↓reduceIte, wordCost]; omega
      · have hnu : ((moveAncBlock m).val == 0) = false := beq_false_of_ne hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte, wordCost]; omega

theorem inRot_conj_moves {M : Metric} {r0 : Perm} (hr0 : InRot r0)
    (l : List Move) (hl : ∀ x ∈ l, M.valid x = true) :
    ∃ l' : List Move, l'.length = l.length ∧ (∀ x ∈ l', M.valid x = true) ∧
      r0.comp (evalMoves l) = (evalMoves l').comp r0 := by
  induction l with
  | nil =>
    refine ⟨[], rfl, ?_, ?_⟩
    · intro _ h; cases h
    simp only [evalMoves]
    rw [Perm.comp_id (inRot_isCanon hr0), Perm.id_comp (inRot_isCanon hr0)]
  | cons x xs ihxs =>
    have hx : M.valid x = true := hl x (by simp)
    obtain ⟨x', hx', hcx⟩ := inRot_conj_move hr0 x hx
    obtain ⟨xs', hlen, hxs', hcxs⟩ := ihxs (fun y hy => hl y (by simp [hy]))
    refine ⟨x' :: xs', by simp [hlen], ?_, ?_⟩
    · intro y hy; simp at hy; rcases hy with rfl | hy'
      · exact hx'
      · exact hxs' y hy'
    · simp only [evalMoves]
      calc r0.comp (x.perm.comp (evalMoves xs))
        = (r0.comp x.perm).comp (evalMoves xs) := (Perm.comp_assoc _ _ _).symm
        _ = (x'.perm.comp r0).comp (evalMoves xs) := by rw [hcx]
        _ = x'.perm.comp (r0.comp (evalMoves xs)) := Perm.comp_assoc _ _ _
        _ = x'.perm.comp ((evalMoves xs').comp r0) := by rw [hcxs]
        _ = (x'.perm.comp (evalMoves xs')).comp r0 := (Perm.comp_assoc _ _ _).symm

/-- Core normal-form factorization: every valid move list `w` in metric `M` factors as
    `(evalCanWord cw).comp r` for a canonical word `cw` of cost `≤ w.length` and `r ∈ O`. -/
theorem factor_valid_moves_len (M : Metric) : ∀ (n : Nat) (w : List Move),
    w.length = n → (∀ m ∈ w, M.valid m = true) →
    ∃ (cw : CanWord) (r : Perm),
      IsCanonical cw = true ∧ wordCost M cw ≤ n ∧ InRot r ∧
      evalMoves w = (evalCanWord cw).comp r := by
  intro n
  induction n with
  | zero =>
    intro w hlen _
    cases w with
    | nil =>
      exact ⟨[], Perm.id, rfl, Nat.le_refl 0, InRot.id, (Perm.id_comp Perm.isCanon_id).symm⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro w hlen hw
    cases w with
    | nil => simp at hlen
    | cons m rest =>
      have hk : rest.length = k := by simpa using hlen
      have hm : M.valid m = true := hw m (by simp)
      have hbtm : Metric.BTM.valid m = true := by
        cases M <;> simp [Metric.valid] at hm ⊢
        · exact hm
        · omega
        · omega
      have hrest : ∀ x ∈ rest, M.valid x = true := fun x hx => hw x (by simp [hx])
      obtain ⟨rest', hlen', hrest', hpush⟩ := inRot_conj_moves (moveRot_inRot m) rest hrest
      obtain ⟨cw, r, hcan, hcost, hr, hev⟩ := ih rest' (by omega) hrest'
      refine ⟨consBlock m.axis (moveAncBlock m) cw, r.comp (moveRot m),
              isCanonical_consBlock m.axis (moveAncBlock m) hcan,
              Nat.le_trans (wordCost_consBlock M m hm cw) (Nat.add_le_add_right hcost 1),
              inRot_comp hr (moveRot_inRot m), ?_⟩
      simp only [evalMoves]
      rw [movePerm_factor m hbtm, Perm.comp_assoc, hpush, hev, evalCanWord_consBlock]
      simp [Perm.comp_assoc]

/-- Master normal-form theorem: if an anchored state `act p solved` is solvable in `≤ d` moves
    under metric `M`, then `act p solved = act (evalCanWord cw) solved` for some canonical word
    `cw` of cost `≤ d`. -/
theorem canonical_of_solvable_anchored {M : Metric} {d : Nat} {p : Perm}
    (hp : InAnchored p) (hsol : SolvableIn M d (act p solved)) :
    ∃ cw : CanWord, IsCanonical cw = true ∧ wordCost M cw ≤ d ∧
      act p solved = act (evalCanWord cw) solved := by
  obtain ⟨w, hw, hlen, r0, hr0, heq⟩ := hsol
  obtain ⟨cw, r, hcan, hcost, hr, hev⟩ := factor_valid_moves_len M w.length w rfl hw
  obtain ⟨r_inv, hr_inv, hrr, hr_r⟩ := inRot_inv hr
  have heq2 : act (p.comp (evalCanWord cw)) solved = act (r0.comp r_inv) solved := by
    have h1 : act (p.comp ((evalCanWord cw).comp r)) solved = act r0 solved := by
      rw [← hev, act_comp]; exact heq
    have h2 : act r_inv (act (p.comp ((evalCanWord cw).comp r)) solved) = act r_inv (act r0 solved) :=
      congrArg (act r_inv) h1
    rw [← act_comp, ← act_comp, Perm.comp_assoc, Perm.comp_assoc, hrr,
        Perm.comp_id (inAnchored_isCanon (evalCanWord_inAnchored cw))] at h2
    exact h2
  have hrig : r0.comp r_inv = Perm.id := by
    have h3 : act (p.comp (evalCanWord cw)) solved = act ((r0.comp r_inv).comp Perm.id) solved := by
      rw [Perm.comp_id (inRot_isCanon (inRot_comp hr0 hr_inv))]; exact heq2
    exact anchored_rot_rigidity (inAnchored_comp hp (evalCanWord_inAnchored cw)) InAnchored.id
      (inRot_comp hr0 hr_inv) h3
  rw [hrig, act_id] at heq2
  refine ⟨revNegCanWord cw, isCanonical_revNeg hcan, by rw [wordCost_revNeg]; omega, ?_⟩
  have h4 := congrArg (act (evalCanWord (revNegCanWord cw))) heq2
  rw [← act_comp, Perm.comp_assoc, evalCanWord_revNeg cw, Perm.comp_id (inAnchored_isCanon hp)] at h4
  exact h4

/-! ### SSQTM Parity Theorem -/

/-- Exact parity of an SSQTM axis block `u`: `(u1 + u2 + u3) % 2 == 1`. -/
def blockSSQTMParity (u : AxisBlock) : Bool :=
  (blockU1 u + blockU2 u + blockU3 u) % 2 == 1

theorem blockDist_ssqtm_parity :
    ∀ u : AxisBlock, (blockDist Metric.SSQTM u % 2 == 1) = blockSSQTMParity u := by
  decide +kernel

theorem wordCost_ssqtm_parity (cw : CanWord) :
    (wordCost Metric.SSQTM cw % 2 == 1) =
      cw.foldl (fun acc (_, u) => xor acc (blockSSQTMParity u)) false := by
  have hgen : ∀ (b : Bool) (w : CanWord),
      xor b (wordCost Metric.SSQTM w % 2 == 1) =
        w.foldl (fun acc (_, u) => xor acc (blockSSQTMParity u)) b := by
    intro b w
    induction w generalizing b with
    | nil => simp [wordCost]
    | cons hd tl ih =>
      simp only [wordCost, List.foldl]
      rw [← ih (xor b (blockSSQTMParity hd.2)), ← blockDist_ssqtm_parity hd.2]
      have hmod : ((blockDist Metric.SSQTM hd.2 + wordCost Metric.SSQTM tl) % 2 == 1) =
          xor (blockDist Metric.SSQTM hd.2 % 2 == 1) (wordCost Metric.SSQTM tl % 2 == 1) := by
        rcases Nat.mod_two_eq_zero_or_one (blockDist Metric.SSQTM hd.2) with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (wordCost Metric.SSQTM tl) with h2 | h2 <;>
        simp [Nat.add_mod, h1, h2]
      rw [hmod]
      cases b <;> cases (blockDist Metric.SSQTM hd.2 % 2 == 1) <;>
        cases (wordCost Metric.SSQTM tl % 2 == 1) <;> rfl
  simpa using hgen false cw

end Rubik4x4
