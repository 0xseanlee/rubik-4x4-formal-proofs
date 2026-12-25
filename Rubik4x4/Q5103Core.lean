import Rubik4x4.CornerQuotient

/-!
# `Q_5103` Corner Quotient Core Definitions and `Vec7` Packed Representation

Zero `sorry`, zero `admit`, zero `native_decide`.
-/

namespace Rubik4x4.KernelSSQTM38

open Rubik4x4

abbrev Q5103 := Fin 7 × Fin 729

def negMod3 (x : Fin 3) : Fin 3 := ⟨(3 - x.val) % 3, Nat.mod_lt _ (by omega)⟩

def encodeTw (d : Fin 7 → Fin 3) : Fin 729 :=
  ⟨(((((d 0).val * 3 + (d 1).val) * 3 + (d 2).val) * 3 + (d 3).val) * 3 + (d 4).val) * 3 + (d 5).val, by
    have h0 := (d 0).isLt; have h1 := (d 1).isLt; have h2 := (d 2).isLt
    have h3 := (d 3).isLt; have h4 := (d 4).isLt; have h5 := (d 5).isLt
    omega⟩

theorem encodeTw_ext {d1 d2 : Fin 7 → Fin 3} (h : ∀ c, d1 c = d2 c) :
    encodeTw d1 = encodeTw d2 := by
  unfold encodeTw; simp only [h]

def decodeTw (t : Fin 729) (c : Fin 7) : Fin 3 :=
  let d5 := t.val % 3
  let d4 := (t.val / 3) % 3
  let d3 := (t.val / 9) % 3
  let d2 := (t.val / 27) % 3
  let d1 := (t.val / 81) % 3
  let d0 := (t.val / 243) % 3
  match c.val with
  | 0 => ⟨d0, Nat.mod_lt _ (by omega)⟩
  | 1 => ⟨d1, Nat.mod_lt _ (by omega)⟩
  | 2 => ⟨d2, Nat.mod_lt _ (by omega)⟩
  | 3 => ⟨d3, Nat.mod_lt _ (by omega)⟩
  | 4 => ⟨d4, Nat.mod_lt _ (by omega)⟩
  | 5 => ⟨d5, Nat.mod_lt _ (by omega)⟩
  | _ => ⟨(3 - (d0 + d1 + d2 + d3 + d4 + d5) % 3) % 3, Nat.mod_lt _ (by omega)⟩

theorem base3_digits (a0 a1 a2 a3 a4 a5 : Nat)
    (h0 : a0 < 3) (h1 : a1 < 3) (h2 : a2 < 3) (h3 : a3 < 3) (h4 : a4 < 3) (h5 : a5 < 3) :
    let N := (((((a0 * 3 + a1) * 3 + a2) * 3 + a3) * 3 + a4) * 3 + a5)
    (N / 243) % 3 = a0 ∧ (N / 81) % 3 = a1 ∧ (N / 27) % 3 = a2 ∧
    (N / 9) % 3 = a3 ∧ (N / 3) % 3 = a4 ∧ N % 3 = a5 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem decodeTw_encodeTw (d : Fin 7 → Fin 3)
    (hsum : ((d 0).val + (d 1).val + (d 2).val + (d 3).val + (d 4).val + (d 5).val + (d 6).val) % 3 = 0) :
    ∀ c : Fin 7, decodeTw (encodeTw d) c = d c := by
  intro c
  have hd := base3_digits (d 0).val (d 1).val (d 2).val (d 3).val (d 4).val (d 5).val
    (d 0).isLt (d 1).isLt (d 2).isLt (d 3).isLt (d 4).isLt (d 5).isLt
  have h6 := (d 6).isLt
  rcases c with ⟨v, hv⟩
  match v with
  | 0 => apply Fin.ext; exact hd.1
  | 1 => apply Fin.ext; exact hd.2.1
  | 2 => apply Fin.ext; exact hd.2.2.1
  | 3 => apply Fin.ext; exact hd.2.2.2.1
  | 4 => apply Fin.ext; exact hd.2.2.2.2.1
  | 5 => apply Fin.ext; exact hd.2.2.2.2.2
  | 6 =>
    apply Fin.ext
    change (3 - (((encodeTw d).val / 243) % 3 + ((encodeTw d).val / 81) % 3 + ((encodeTw d).val / 27) % 3 +
                 ((encodeTw d).val / 9) % 3 + ((encodeTw d).val / 3) % 3 + (encodeTw d).val % 3) % 3) % 3 = (d 6).val
    dsimp only [encodeTw]
    rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]; omega

theorem encodeTw_decodeTw : ∀ t : Fin 729, encodeTw (decodeTw t) = t := by
  decide +kernel

/-- Unique movable cubie `c` mapped to cubie `1` by `cPos p`. -/
def invPos1 (p : Perm) : Fin 7 :=
  ((List.finRange 7).find? (fun c => cPos p c == 1)).getD 0

def proj5103 (p : Perm) : Q5103 :=
  (invPos1 p, encodeTw (fun c => negMod3 (cOri p c)))

def q0_5103 : Q5103 := (1, 0)
def qStar_5103 : Q5103 := (3, 303)

def genCPosInv (a : Fin 3) (c : Fin 7) : Fin 7 :=
  ((List.finRange 7).find? (fun x => genCPos a x == c)).getD 0

theorem genCPos_inv_left : ∀ (a : Fin 3) (c : Fin 7), genCPosInv a (genCPos a c) = c := by
  decide +kernel

theorem genCPos_inv_right : ∀ (a : Fin 3) (c : Fin 7), genCPos a (genCPosInv a c) = c := by
  decide +kernel

def stepTw5103 (a : Fin 3) (t : Fin 729) : Fin 729 :=
  encodeTw (fun c => ⟨((decodeTw t (genCPos a c)).val + 3 - (genCOri a c).val) % 3, Nat.mod_lt _ (by omega)⟩)

def invStepTw5103 (a : Fin 3) (t : Fin 729) : Fin 729 :=
  encodeTw (fun c => addMod3 (decodeTw t (genCPosInv a c)) (genCOri a (genCPosInv a c)))

def stepQ5103 (a : Fin 3) (q : Q5103) : Q5103 :=
  (genCPosInv a q.1, stepTw5103 a q.2)

def invStepQ5103 (a : Fin 3) (q : Q5103) : Q5103 :=
  (genCPos a q.1, invStepTw5103 a q.2)

theorem invStepTw5103_left : ∀ (a : Fin 3) (t : Fin 729), invStepTw5103 a (stepTw5103 a t) = t := by
  decide +kernel

theorem invStepQ5103_left (a : Fin 3) (q : Q5103) : invStepQ5103 a (stepQ5103 a q) = q := by
  rcases q with ⟨p, t⟩
  dsimp [invStepQ5103, stepQ5103]
  rw [genCPos_inv_right, invStepTw5103_left]

theorem finRange7_find_eq : ∀ c : Fin 7, (List.finRange 7).find? (fun x => x == c) = some c := by
  decide +kernel

theorem invPos1_spec {p : Perm} (hp : InAnchored p) (c : Fin 7) (hc : cPos p c = 1) :
    invPos1 p = c := by
  have huniq : ∀ x : Fin 7, (cPos p x == 1) = (x == c) := by
    intro x
    by_cases hx : x = c
    · subst hx; simp [hc]
    · have hne : cPos p x ≠ 1 := fun h => hx ((anchored_corner_cyclic hp).2.1 x c (h.trans hc.symm))
      rw [beq_false_of_ne hne, beq_false_of_ne hx]
  have hfind : (List.finRange 7).find? (fun x => cPos p x == 1) = some c := by
    have heq : (fun x : Fin 7 => cPos p x == 1) = (fun x : Fin 7 => x == c) := funext huniq
    rw [heq]; exact finRange7_find_eq c
  unfold invPos1; rw [hfind]; rfl

theorem proj5103_id : proj5103 Perm.id = q0_5103 := by
  decide +kernel

theorem proj5103_comp_inner1 {p : Perm} (_hp : InAnchored p) (a : Fin 3) :
    proj5103 (p.comp (layerTurn a 1)) = proj5103 p := by
  have hcpos : ∀ c, cPos (p.comp (layerTurn a 1)) c = cPos p c := fun c => by
    unfold cPos cornerPlace0; rw [Perm.apply_comp, layerTurn_inner1_fixes_movable]
  have hcori : ∀ c, cOri (p.comp (layerTurn a 1)) c = cOri p c := fun c => by
    unfold cOri cornerPlace0; rw [Perm.apply_comp, layerTurn_inner1_fixes_movable]
  unfold proj5103 invPos1
  simp only [hcpos, hcori]

theorem proj5103_comp_inner2 {p : Perm} (_hp : InAnchored p) (a : Fin 3) :
    proj5103 (p.comp (layerTurn a 2)) = proj5103 p := by
  have hcpos : ∀ c, cPos (p.comp (layerTurn a 2)) c = cPos p c := fun c => by
    unfold cPos cornerPlace0; rw [Perm.apply_comp, layerTurn_inner2_fixes_movable]
  have hcori : ∀ c, cOri (p.comp (layerTurn a 2)) c = cOri p c := fun c => by
    unfold cOri cornerPlace0; rw [Perm.apply_comp, layerTurn_inner2_fixes_movable]
  unfold proj5103 invPos1
  simp only [hcpos, hcori]

theorem cPos_layerTurn3 : ∀ (a : Fin 3) (c : Fin 7), cPos (layerTurn a 3) c = genCPos a c := by
  decide +kernel

theorem cOri_layerTurn3 : ∀ (a : Fin 3) (c : Fin 7), cOri (layerTurn a 3) c = genCOri a c := by
  decide +kernel

theorem proj5103_comp_gen {p q : Perm} (hp : InAnchored p) (hq : InAnchored q) (a : Fin 3)
    (hpos : ∀ c, cPos q c = genCPos a c) (hori : ∀ c, cOri q c = genCOri a c) :
    proj5103 (p.comp q) = stepQ5103 a (proj5103 p) := by
  have hpg := inAnchored_comp hp hq
  have hpos_eq : invPos1 (p.comp q) = genCPosInv a (invPos1 p) := by
    obtain ⟨c0, hc0⟩ := (anchored_corner_cyclic hp).2.2.1 1
    have hi : invPos1 p = c0 := invPos1_spec hp c0 hc0
    rw [hi]
    apply invPos1_spec hpg
    rw [cPos_comp hp hq, hpos, genCPos_inv_right, hc0]
  have hsum_neg :
      ((negMod3 (cOri p 0)).val + (negMod3 (cOri p 1)).val + (negMod3 (cOri p 2)).val +
       (negMod3 (cOri p 3)).val + (negMod3 (cOri p 4)).val + (negMod3 (cOri p 5)).val +
       (negMod3 (cOri p 6)).val) % 3 = 0 := by
    have hs := (anchored_corner_cyclic hp).2.2.2
    have hneg : ∀ x : Fin 3, x.val + (negMod3 x).val = 0 ∨ x.val + (negMod3 x).val = 3 := by decide +kernel
    have h0 := hneg (cOri p 0); have h1 := hneg (cOri p 1); have h2 := hneg (cOri p 2)
    have h3 := hneg (cOri p 3); have h4 := hneg (cOri p 4); have h5 := hneg (cOri p 5); have h6 := hneg (cOri p 6)
    omega
  have htw_eq : encodeTw (fun c => negMod3 (cOri (p.comp q) c)) =
      stepTw5103 a (encodeTw (fun c => negMod3 (cOri p c))) := by
    unfold stepTw5103
    apply encodeTw_ext; intro c
    apply Fin.ext
    dsimp only
    rw [decodeTw_encodeTw (fun x => negMod3 (cOri p x)) hsum_neg, cOri_comp hp hq, hpos, hori]
    dsimp only [negMod3, addMod3]
    have ha := (cOri p (genCPos a c)).isLt
    have hb := (genCOri a c).isLt
    omega
  unfold proj5103 stepQ5103; exact Prod.ext hpos_eq htw_eq

theorem proj5103_comp_outer {p : Perm} (hp : InAnchored p) (a : Fin 3) :
    proj5103 (p.comp (layerTurn a 3)) = stepQ5103 a (proj5103 p) :=
  proj5103_comp_gen hp (layerTurn3_inAnchored a) a (cPos_layerTurn3 a) (cOri_layerTurn3 a)

theorem proj5103_comp_pow_inner1 {p : Perm} (hp : InAnchored p) (a : Fin 3) (k : Nat) :
    proj5103 (p.comp ((layerTurn a 1).pow k)) = proj5103 p := by
  have hg : InAnchored (layerTurn a 1) := by
    have h := InAnchored.step a ⟨0, by omega⟩ InAnchored.id
    change InAnchored (Perm.id.comp (layerTurn a 1)) at h
    rwa [Perm.id_comp (layerTurn_isCanon _ _)] at h
  induction k generalizing p with
  | zero => rw [Perm.pow, Perm.comp_id (inAnchored_isCanon hp)]
  | succ m ih =>
    change proj5103 (p.comp ((layerTurn a 1).comp ((layerTurn a 1).pow m))) = proj5103 p
    rw [← Perm.comp_assoc, ih (inAnchored_comp hp hg), proj5103_comp_inner1 hp a]

theorem proj5103_comp_pow_inner2 {p : Perm} (hp : InAnchored p) (a : Fin 3) (k : Nat) :
    proj5103 (p.comp ((layerTurn a 2).pow k)) = proj5103 p := by
  have hg : InAnchored (layerTurn a 2) := by
    have h := InAnchored.step a ⟨1, by omega⟩ InAnchored.id
    change InAnchored (Perm.id.comp (layerTurn a 2)) at h
    rwa [Perm.id_comp (layerTurn_isCanon _ _)] at h
  induction k generalizing p with
  | zero => rw [Perm.pow, Perm.comp_id (inAnchored_isCanon hp)]
  | succ m ih =>
    change proj5103 (p.comp ((layerTurn a 2).comp ((layerTurn a 2).pow m))) = proj5103 p
    rw [← Perm.comp_assoc, ih (inAnchored_comp hp hg), proj5103_comp_inner2 hp a]

theorem proj5103_comp_pow_gen {g : Perm} (hg : InAnchored g) (f : Q5103 → Q5103)
    (hstep : ∀ p, InAnchored p → proj5103 (p.comp g) = f (proj5103 p)) :
    ∀ (k : Nat) (p : Perm), InAnchored p → proj5103 (p.comp (g.pow k)) = iterateN f k (proj5103 p) := by
  intro k
  induction k with
  | zero => intro p hp; rw [Perm.pow, Perm.comp_id (inAnchored_isCanon hp)]; rfl
  | succ m ih =>
    intro p hp
    rw [Perm.pow, ← Perm.comp_assoc, ih _ (inAnchored_comp hp hg), hstep p hp]
    rfl

theorem proj5103_comp_pow_outer {p : Perm} (hp : InAnchored p) (a : Fin 3) (k : Nat) :
    proj5103 (p.comp ((layerTurn a 3).pow k)) = iterateN (stepQ5103 a) k (proj5103 p) :=
  proj5103_comp_pow_gen (layerTurn3_inAnchored a) (stepQ5103 a) (fun _ h => proj5103_comp_outer h a) k p hp

theorem proj5103_step (p : Perm) (a : Fin 3) (u : AxisBlock) (hp : InAnchored p) :
    proj5103 (p.comp (blockPerm a u)) = iterateN (stepQ5103 a) (blockU3 u) (proj5103 p) := by
  have hg1 : InAnchored (layerTurn a 1) := by
    have h := InAnchored.step a ⟨0, by omega⟩ InAnchored.id
    change InAnchored (Perm.id.comp (layerTurn a 1)) at h
    rwa [Perm.id_comp (layerTurn_isCanon _ _)] at h
  have hg2 : InAnchored (layerTurn a 2) := by
    have h := InAnchored.step a ⟨1, by omega⟩ InAnchored.id
    change InAnchored (Perm.id.comp (layerTurn a 2)) at h
    rwa [Perm.id_comp (layerTurn_isCanon _ _)] at h
  unfold blockPerm
  rw [← Perm.comp_assoc, ← Perm.comp_assoc]
  rw [proj5103_comp_pow_outer (inAnchored_comp (inAnchored_comp hp (inAnchored_pow hg1 _)) (inAnchored_pow hg2 _))]
  rw [proj5103_comp_pow_inner2 (inAnchored_comp hp (inAnchored_pow hg1 _))]
  rw [proj5103_comp_pow_inner1 hp]

theorem proj5103_eq_of_corner_eq {p q : Perm}
    (h : ∀ u : Place, isCornerPlace u = true → p.apply u = q.apply u) :
    proj5103 p = proj5103 q := by
  have hcpos : ∀ c, cPos p c = cPos q c := fun c => by
    unfold cPos cornerPlace0; rw [h _ (cornerSticker_isCorner c 0)]
  have hcori : ∀ c, cOri p c = cOri q c := fun c => by
    unfold cOri cornerPlace0; rw [h _ (cornerSticker_isCorner c 0)]
  unfold proj5103 invPos1
  simp only [hcpos, hcori]

def W5103 : Nat := 152
def slotMask5103 : Nat := 0xffffffffffffffffffffffffffffffffffffff
def bitPred (bm : Nat) (i : Nat) : Bool := ((bm >>> i) &&& 1) == 1

structure Vec7 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat

def Vec7.zero : Vec7 := ⟨0, 0, 0, 0, 0, 0, 0⟩
def Vec7.add (a b : Vec7) : Vec7 :=
  ⟨a.v0 + b.v0, a.v1 + b.v1, a.v2 + b.v2, a.v3 + b.v3, a.v4 + b.v4, a.v5 + b.v5, a.v6 + b.v6⟩
def Vec7.scale (k : Nat) (a : Vec7) : Vec7 :=
  ⟨k * a.v0, k * a.v1, k * a.v2, k * a.v3, k * a.v4, k * a.v5, k * a.v6⟩

def Vec7.coord (v : Vec7) (p : Fin 7) : Nat :=
  match p.val with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4 | 5 => v.v5 | _ => v.v6

def Vec7.Represents (v : Vec7) (f : Q5103 → Nat) (B : Nat) : Prop :=
  (∀ p : Fin 7, v.coord p < 2 ^ (729 * W5103)) ∧
  (∀ q : Q5103, getSlot W5103 (v.coord q.1) q.2.val = f q ∧ f q ≤ B)

theorem Vec7.zero_rep : Vec7.zero.Represents (fun _ => 0) 0 := by
  refine ⟨fun p => ?_, fun q => ?_⟩
  · have hpos : 0 < 2 ^ (729 * W5103) := Nat.pow_pos (by omega)
    match p with
    | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => exact hpos
  · rcases q with ⟨p, t⟩
    have h0 : Vec7.zero.coord p = 0 := by
      match p with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => rfl
    rw [h0]; exact ⟨by unfold getSlot; simp, Nat.le_refl 0⟩

theorem Vec7.add_rep {a b : Vec7} {fa fb : Q5103 → Nat} {Ba Bb : Nat}
    (ha : a.Represents fa Ba) (hb : b.Represents fb Bb) (hB : Ba + Bb < 2 ^ W5103) :
    (a.add b).Represents (fun q => fa q + fb q) (Ba + Bb) := by
  have hcoord : ∀ p : Fin 7, (a.add b).coord p = a.coord p + b.coord p := by
    intro p; match p with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => rfl
  have hslot : ∀ p : Fin 7,
      a.coord p + b.coord p < 2 ^ (729 * W5103) ∧
      ∀ j, j < 729 → getSlot W5103 (a.coord p + b.coord p) j =
        getSlot W5103 (a.coord p) j + getSlot W5103 (b.coord p) j := fun p =>
    slots_add (ha.1 p) (hb.1 p) (fun j hj => by
      have h1 := ha.2 (p, ⟨j, hj⟩); have h2 := hb.2 (p, ⟨j, hj⟩)
      rw [h1.1, h2.1]; omega)
  refine ⟨fun p => by rw [hcoord]; exact (hslot p).1, fun q => ?_⟩
  rcases q with ⟨p, t⟩
  rw [hcoord, (hslot p).2 t.val t.isLt, (ha.2 (p, t)).1, (hb.2 (p, t)).1]
  exact ⟨rfl, Nat.add_le_add (ha.2 (p, t)).2 (hb.2 (p, t)).2⟩

theorem Vec7.scale_rep {a : Vec7} {fa : Q5103 → Nat} {Ba : Nat}
    (k : Nat) (ha : a.Represents fa Ba) (hB : k * Ba < 2 ^ W5103) :
    (a.scale k).Represents (fun q => k * fa q) (k * Ba) := by
  have hcoord : ∀ p : Fin 7, (a.scale k).coord p = k * a.coord p := by
    intro p; match p with | ⟨0,_⟩ | ⟨1,_⟩ | ⟨2,_⟩ | ⟨3,_⟩ | ⟨4,_⟩ | ⟨5,_⟩ | ⟨6,_⟩ => rfl
  have hslot : ∀ p : Fin 7,
      k * a.coord p < 2 ^ (729 * W5103) ∧
      ∀ j, j < 729 → getSlot W5103 (k * a.coord p) j = k * getSlot W5103 (a.coord p) j := fun p =>
    slots_mul_left (ha.1 p) (fun j hj => by
      have h1 := ha.2 (p, ⟨j, hj⟩)
      rw [h1.1]
      have hle : k * fa (p, ⟨j, hj⟩) ≤ k * Ba := Nat.mul_le_mul_left k h1.2
      omega)
  refine ⟨fun p => by rw [hcoord]; exact (hslot p).1, fun q => ?_⟩
  rcases q with ⟨p, t⟩
  rw [hcoord, (hslot p).2 t.val t.isLt, (ha.2 (p, t)).1]
  exact ⟨rfl, Nat.mul_le_mul_left k (ha.2 (p, t)).2⟩

end Rubik4x4.KernelSSQTM38
