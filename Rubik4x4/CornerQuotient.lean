import Rubik4x4.PackedNat

/-!
# Shared Corner-Cubie Structure and Fast Packed-`Nat` Operator Soundness

Provides:
1. Exact indexing of the 7 movable corners (`cornerSticker : Fin 7 → Fin 3 → Place`)
   and their induced position/orientation maps `cPos`, `cOri` on any `InAnchored` permutation.
2. `evalCornerWordL` for building anchored corner permutations from short layer-3 words.
3. `specMaskFast` (O(S) shift-and-or mask builder proved equal to `specMask`) and generic
   packed-`Nat` shift-operator soundness lemmas (`eval_shift2_rl`, `eval_shift5`).
-/

namespace Rubik4x4

/-! ### 1. Movable Corner Stickers and Induced Action -/

/-- The 7 movable corners (cubies 1..7, excluding anchored cubie `(0,0,0)`),
    with sticker 0 on the `x0`-exterior face and stickers 1, 2 in cyclic order. -/
def cornerSticker (c : Fin 7) (o : Fin 3) : Place :=
  match c.val, o.val with
  | 0, 0 => ⟨3, by omega⟩  | 0, 1 => ⟨21, by omega⟩ | 0, _ => ⟨19, by omega⟩
  | 1, 0 => ⟨12, by omega⟩ | 1, 1 => ⟨26, by omega⟩ | 1, _ => ⟨28, by omega⟩
  | 2, 0 => ⟨15, by omega⟩ | 2, 1 => ⟨31, by omega⟩ | 2, _ => ⟨27, by omega⟩
  | 3, 0 => ⟨80, by omega⟩ | 3, 1 => ⟨68, by omega⟩ | 3, _ => ⟨64, by omega⟩
  | 4, 0 => ⟨83, by omega⟩ | 4, 1 => ⟨67, by omega⟩ | 4, _ => ⟨69, by omega⟩
  | 5, 0 => ⟨92, by omega⟩ | 5, 1 => ⟨76, by omega⟩ | 5, _ => ⟨74, by omega⟩
  | _, 0 => ⟨95, by omega⟩ | _, 1 => ⟨75, by omega⟩ | _, _ => ⟨79, by omega⟩

def cornerPlace0 (c : Fin 7) : Place := cornerSticker c 0

def placeCornerPos (u : Place) : Fin 7 :=
  match u.val with
  | 3 | 21 | 19 => ⟨0, by omega⟩
  | 12 | 26 | 28 => ⟨1, by omega⟩
  | 15 | 31 | 27 => ⟨2, by omega⟩
  | 80 | 68 | 64 => ⟨3, by omega⟩
  | 83 | 67 | 69 => ⟨4, by omega⟩
  | 92 | 76 | 74 => ⟨5, by omega⟩
  | _ => ⟨6, by omega⟩

def placeCornerOri (u : Place) : Fin 3 :=
  match u.val with
  | 3 | 12 | 15 | 80 | 83 | 92 | 95 => ⟨0, by omega⟩
  | 21 | 26 | 31 | 68 | 67 | 76 | 75 => ⟨1, by omega⟩
  | _ => ⟨2, by omega⟩

def isMovableCorner (u : Place) : Bool :=
  (List.finRange 7).any fun c => (List.finRange 3).any fun o => cornerSticker c o == u

theorem cornerSticker_isCorner : ∀ (c : Fin 7) (o : Fin 3), isCornerPlace (cornerSticker c o) = true := by
  decide +kernel

theorem cornerSticker_isMovable : ∀ (c : Fin 7) (o : Fin 3), isMovableCorner (cornerSticker c o) = true := by
  decide +kernel

theorem placeCorner_cornerSticker :
    ∀ (c : Fin 7) (o : Fin 3),
      placeCornerPos (cornerSticker c o) = c ∧ placeCornerOri (cornerSticker c o) = o := by
  decide +kernel

theorem cornerSticker_placeCorner :
    ∀ u : Place, isMovableCorner u = true →
      cornerSticker (placeCornerPos u) (placeCornerOri u) = u := by
  decide +kernel

/-- Induced movable-corner position and orientation of `p : Perm`. -/
def cPos (p : Perm) (c : Fin 7) : Fin 7 := placeCornerPos (p.apply (cornerPlace0 c))
def cOri (p : Perm) (c : Fin 7) : Fin 3 := placeCornerOri (p.apply (cornerPlace0 c))

def addMod3 (a b : Fin 3) : Fin 3 := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩

theorem addMod3_assoc (a b c : Fin 3) : addMod3 (addMod3 a b) c = addMod3 a (addMod3 b c) := by
  apply Fin.ext; dsimp [addMod3]; omega

theorem addMod3_zero (a : Fin 3) : addMod3 a 0 = a := by
  apply Fin.ext; dsimp [addMod3]; have := a.isLt; omega

/-- Generator action on movable corners for `layerTurn a 3` (`a = 0, 1, 2`). -/
def genCPos (a : Fin 3) (c : Fin 7) : Fin 7 := cPos (layerTurn a 3) c
def genCOri (a : Fin 3) (c : Fin 7) : Fin 3 := cOri (layerTurn a 3) c

theorem layerTurn_inner1_fixes_movable :
    ∀ (a : Fin 3) (c : Fin 7) (o : Fin 3),
      (layerTurn a 1).apply (cornerSticker c o) = cornerSticker c o := by
  decide +kernel

theorem layerTurn_inner2_fixes_movable :
    ∀ (a : Fin 3) (c : Fin 7) (o : Fin 3),
      (layerTurn a 2).apply (cornerSticker c o) = cornerSticker c o := by
  decide +kernel

theorem layerTurn_outer_movable_spec :
    ∀ (a : Fin 3) (c : Fin 7) (o : Fin 3),
      (layerTurn a 3).apply (cornerSticker c o) =
        cornerSticker (genCPos a c) (addMod3 (genCOri a c) o) := by
  decide +kernel

theorem genCPos_bij :
    ∀ (a : Fin 3),
      (∀ c1 c2, genCPos a c1 = genCPos a c2 → c1 = c2) ∧
      (∀ y, ∃ c, genCPos a c = y) := by
  decide +kernel

theorem genCPos_vals0 :
    genCPos 0 0 = 0 ∧ genCPos 0 1 = 1 ∧ genCPos 0 2 = 2 ∧ genCPos 0 3 = 5 ∧
    genCPos 0 4 = 3 ∧ genCPos 0 5 = 6 ∧ genCPos 0 6 = 4 := by
  decide +kernel

theorem genCPos_vals1 :
    genCPos 1 0 = 0 ∧ genCPos 1 1 = 2 ∧ genCPos 1 2 = 6 ∧ genCPos 1 3 = 3 ∧
    genCPos 1 4 = 4 ∧ genCPos 1 5 = 1 ∧ genCPos 1 6 = 5 := by
  decide +kernel

theorem genCPos_vals2 :
    genCPos 2 0 = 4 ∧ genCPos 2 1 = 1 ∧ genCPos 2 2 = 0 ∧ genCPos 2 3 = 3 ∧
    genCPos 2 4 = 6 ∧ genCPos 2 5 = 5 ∧ genCPos 2 6 = 2 := by
  decide +kernel

theorem sum_genCOri_mod3 :
    ∀ a : Fin 3,
      ((genCOri a 0).val + (genCOri a 1).val + (genCOri a 2).val +
       (genCOri a 3).val + (genCOri a 4).val + (genCOri a 5).val +
       (genCOri a 6).val) % 3 = 0 := by
  decide +kernel

/-- Every `InAnchored` permutation preserves movable corners cyclically, acts bijectively
    on their 7 positions, and has zero total twist mod 3. -/
theorem anchored_corner_cyclic {p : Perm} (hp : InAnchored p) :
    (∀ (c : Fin 7) (o : Fin 3),
      p.apply (cornerSticker c o) = cornerSticker (cPos p c) (addMod3 (cOri p c) o)) ∧
    (∀ c1 c2, cPos p c1 = cPos p c2 → c1 = c2) ∧
    (∀ y, ∃ c, cPos p c = y) ∧
    (((cOri p 0).val + (cOri p 1).val + (cOri p 2).val +
      (cOri p 3).val + (cOri p 4).val + (cOri p 5).val +
      (cOri p 6).val) % 3 = 0) := by
  induction hp with
  | id =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c o
      simp only [Perm.apply_id, cPos, cOri, cornerPlace0, (placeCorner_cornerSticker c 0).1,
                 (placeCorner_cornerSticker c 0).2]
      have h0 : addMod3 0 o = o := by apply Fin.ext; dsimp [addMod3]; have := o.isLt; omega
      rw [h0]
    · intro c1 c2 h
      simpa [cPos, cornerPlace0, Perm.apply_id, (placeCorner_cornerSticker _ 0).1] using h
    · intro y
      exact ⟨y, by simp [cPos, cornerPlace0, Perm.apply_id, (placeCorner_cornerSticker y 0).1]⟩
    · decide +kernel
  | @step a l p0 hp0 ih =>
    obtain ⟨hcyc, hinj, hsurj, hsum⟩ := ih
    match l with
    | ⟨0, _⟩ =>
      have hl : (⟨(⟨0, by omega⟩ : Fin 3).val + 1, by omega⟩ : Fin 4) = 1 := Fin.ext rfl
      rw [hl]
      have hfix : ∀ c o, (p0.comp (layerTurn a 1)).apply (cornerSticker c o) = p0.apply (cornerSticker c o) := by
        intro c o; rw [Perm.apply_comp, layerTurn_inner1_fixes_movable a c o]
      have hcpos : ∀ c, cPos (p0.comp (layerTurn a 1)) c = cPos p0 c := fun c => by
        unfold cPos cornerPlace0; rw [hfix c 0]
      have hcori : ∀ c, cOri (p0.comp (layerTurn a 1)) c = cOri p0 c := fun c => by
        unfold cOri cornerPlace0; rw [hfix c 0]
      refine ⟨fun c o => by rw [hfix, hcpos, hcori, hcyc],
              fun c1 c2 h => hinj c1 c2 (by rwa [hcpos, hcpos] at h),
              fun y => let ⟨c, hc⟩ := hsurj y; ⟨c, by rw [hcpos]; exact hc⟩,
              by simp only [hcori]; exact hsum⟩
    | ⟨1, _⟩ =>
      have hl : (⟨(⟨1, by omega⟩ : Fin 3).val + 1, by omega⟩ : Fin 4) = 2 := Fin.ext rfl
      rw [hl]
      have hfix : ∀ c o, (p0.comp (layerTurn a 2)).apply (cornerSticker c o) = p0.apply (cornerSticker c o) := by
        intro c o; rw [Perm.apply_comp, layerTurn_inner2_fixes_movable a c o]
      have hcpos : ∀ c, cPos (p0.comp (layerTurn a 2)) c = cPos p0 c := fun c => by
        unfold cPos cornerPlace0; rw [hfix c 0]
      have hcori : ∀ c, cOri (p0.comp (layerTurn a 2)) c = cOri p0 c := fun c => by
        unfold cOri cornerPlace0; rw [hfix c 0]
      refine ⟨fun c o => by rw [hfix, hcpos, hcori, hcyc],
              fun c1 c2 h => hinj c1 c2 (by rwa [hcpos, hcpos] at h),
              fun y => let ⟨c, hc⟩ := hsurj y; ⟨c, by rw [hcpos]; exact hc⟩,
              by simp only [hcori]; exact hsum⟩
    | ⟨2, _⟩ =>
      have hl : (⟨(⟨2, by omega⟩ : Fin 3).val + 1, by omega⟩ : Fin 4) = 3 := Fin.ext rfl
      rw [hl]
      have hcomp : ∀ c o, (p0.comp (layerTurn a 3)).apply (cornerSticker c o) =
          cornerSticker (cPos p0 (genCPos a c)) (addMod3 (addMod3 (cOri p0 (genCPos a c)) (genCOri a c)) o) := by
        intro c o
        rw [Perm.apply_comp, layerTurn_outer_movable_spec a c o, hcyc, addMod3_assoc]
      have hcpos : ∀ c, cPos (p0.comp (layerTurn a 3)) c = cPos p0 (genCPos a c) := fun c => by
        unfold cPos cornerPlace0
        rw [hcomp c 0, (placeCorner_cornerSticker _ _).1]
        rfl
      have hcori : ∀ c, cOri (p0.comp (layerTurn a 3)) c = addMod3 (cOri p0 (genCPos a c)) (genCOri a c) := fun c => by
        unfold cOri cornerPlace0
        rw [hcomp c 0, (placeCorner_cornerSticker _ _).2, addMod3_zero]
        rfl
      refine ⟨fun c o => by rw [hcomp, hcpos, hcori],
              fun c1 c2 h => (genCPos_bij a).1 c1 c2 (hinj _ _ (by rwa [hcpos, hcpos] at h)),
              fun y => let ⟨z, hz⟩ := hsurj y; let ⟨c, hc⟩ := (genCPos_bij a).2 z; ⟨c, by rw [hcpos, hc, hz]⟩, ?_⟩
      simp only [hcori, addMod3]
      have hsum_g := sum_genCOri_mod3 a
      have hperm_sum :
          ((cOri p0 (genCPos a 0)).val + (cOri p0 (genCPos a 1)).val + (cOri p0 (genCPos a 2)).val +
           (cOri p0 (genCPos a 3)).val + (cOri p0 (genCPos a 4)).val + (cOri p0 (genCPos a 5)).val +
           (cOri p0 (genCPos a 6)).val) =
          ((cOri p0 0).val + (cOri p0 1).val + (cOri p0 2).val +
           (cOri p0 3).val + (cOri p0 4).val + (cOri p0 5).val +
           (cOri p0 6).val) := by
        match a with
        | ⟨0, _⟩ =>
          have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
          rw [h0, genCPos_vals0.1, genCPos_vals0.2.1, genCPos_vals0.2.2.1, genCPos_vals0.2.2.2.1,
              genCPos_vals0.2.2.2.2.1, genCPos_vals0.2.2.2.2.2.1, genCPos_vals0.2.2.2.2.2.2]
          omega
        | ⟨1, _⟩ =>
          have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
          rw [h1, genCPos_vals1.1, genCPos_vals1.2.1, genCPos_vals1.2.2.1, genCPos_vals1.2.2.2.1,
              genCPos_vals1.2.2.2.2.1, genCPos_vals1.2.2.2.2.2.1, genCPos_vals1.2.2.2.2.2.2]
          omega
        | ⟨2, _⟩ =>
          have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
          rw [h2, genCPos_vals2.1, genCPos_vals2.2.1, genCPos_vals2.2.2.1, genCPos_vals2.2.2.2.1,
              genCPos_vals2.2.2.2.2.1, genCPos_vals2.2.2.2.2.2.1, genCPos_vals2.2.2.2.2.2.2]
          omega
      omega

theorem cPos_comp {p q : Perm} (hp : InAnchored p) (hq : InAnchored q) (c : Fin 7) :
    cPos (p.comp q) c = cPos p (cPos q c) := by
  have h1 : (p.comp q).apply (cornerPlace0 c) =
      cornerSticker (cPos p (cPos q c)) (addMod3 (cOri p (cPos q c)) (addMod3 (cOri q c) 0)) := by
    rw [Perm.apply_comp, cornerPlace0, (anchored_corner_cyclic hq).1 c 0, (anchored_corner_cyclic hp).1]
  unfold cPos
  rw [h1, (placeCorner_cornerSticker _ _).1]
  rfl

theorem cOri_comp {p q : Perm} (hp : InAnchored p) (hq : InAnchored q) (c : Fin 7) :
    cOri (p.comp q) c = addMod3 (cOri p (cPos q c)) (cOri q c) := by
  have h1 : (p.comp q).apply (cornerPlace0 c) =
      cornerSticker (cPos p (cPos q c)) (addMod3 (cOri p (cPos q c)) (addMod3 (cOri q c) 0)) := by
    rw [Perm.apply_comp, cornerPlace0, (anchored_corner_cyclic hq).1 c 0, (anchored_corner_cyclic hp).1]
  unfold cOri
  rw [h1, (placeCorner_cornerSticker _ _).2, addMod3_zero]
  rfl

/-! ### 2. Short Corner-Word Evaluator (`InAnchored` by Construction) -/

/-- Left-to-right evaluator matching `find_corner_words.cpp`: `((id ∘ g1) ∘ g2) ...`. -/
def evalCornerWordL (w : List (Fin 3 × Nat)) : Perm :=
  w.foldl (fun acc ak => acc.comp ((layerTurn ak.1 3).pow ak.2)) Perm.id

theorem layerTurn3_inAnchored (a : Fin 3) : InAnchored (layerTurn a 3) := by
  have h := InAnchored.step a ⟨2, by omega⟩ InAnchored.id
  change InAnchored (Perm.id.comp (layerTurn a 3)) at h
  rwa [Perm.id_comp (layerTurn_isCanon _ _)] at h

theorem evalCornerWordL_inAnchored (w : List (Fin 3 × Nat)) : InAnchored (evalCornerWordL w) := by
  have haux : ∀ (l : List (Fin 3 × Nat)) (acc : Perm),
      InAnchored acc → InAnchored (l.foldl (fun a ak => a.comp ((layerTurn ak.1 3).pow ak.2)) acc) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons hd tl ih =>
      intro acc h
      exact ih _ (inAnchored_comp h (inAnchored_pow (layerTurn3_inAnchored hd.1) hd.2))
  exact haux w Perm.id InAnchored.id

/-! ### 3. Fast O(S) `specMaskFast` and Generic Packed-`Nat` Shift Lemmas -/

def specMaskFastAux (W : Nat) (p : Nat → Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let v := if p n then (1 <<< W) - 1 else 0
    specMaskFastAux W p n ((acc <<< W) + v)

def specMaskFast (W S : Nat) (p : Nat → Bool) : Nat :=
  specMaskFastAux W p S 0

theorem specMaskFastAux_eq (W : Nat) (p : Nat → Bool) :
    ∀ (k acc : Nat),
      specMaskFastAux W p k acc = packOf W k (fun i => if p i then 2 ^ W - 1 else 0) + acc * 2 ^ (k * W)
  | 0, acc => by simp [specMaskFastAux, packOf]
  | k + 1, acc => by
    unfold specMaskFastAux
    rw [specMaskFastAux_eq W p k]
    change packOf W k (fun i => if p i then 2 ^ W - 1 else 0) +
        ((acc <<< W) + (if p k then (1 <<< W) - 1 else 0)) * 2 ^ (k * W) =
      (packOf W k (fun i => if p i then 2 ^ W - 1 else 0) +
        (if p k then 2 ^ W - 1 else 0) * 2 ^ (k * W)) +
      acc * 2 ^ ((k + 1) * W)
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ ((k + 1) * W) = 2 ^ W * 2 ^ (k * W) := by
      rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
    rw [hpow, Nat.add_mul, Nat.mul_assoc]
    omega

theorem specMaskFast_eq_specMask (W S : Nat) (p : Nat → Bool) :
    specMaskFast W S p = specMask W S p := by
  unfold specMaskFast specMask
  rw [specMaskFastAux_eq, Nat.zero_mul, Nat.add_zero]

/-- Soundness for a 2-term shift permutation operator:
    `op x = ((x &&& m0) >>> (d0 * W)) + ((x &&& m1) <<< (d1 * W))`. -/
theorem eval_shift2_rl {W S d0 d1 m0 m1 : Nat} (hW : 0 < W)
    (p0 p1 : Nat → Bool) (f : Nat → Nat)
    (hm0 : m0 = specMaskFast W S p0)
    (hm1 : m1 = specMaskFast W S p1)
    (hbound1 : ∀ i, i < S → p1 i = true → i + d1 < S)
    (hspec : ∀ j : Fin S,
      ((j.val + d0 < S ∧ p0 (j.val + d0) = true) ∧
       ¬ (d1 ≤ j.val ∧ j.val - d1 < S ∧ p1 (j.val - d1) = true) ∧
       f j.val = j.val + d0) ∨
      (¬ (j.val + d0 < S ∧ p0 (j.val + d0) = true) ∧
       (d1 ≤ j.val ∧ j.val - d1 < S ∧ p1 (j.val - d1) = true) ∧
       f j.val = j.val - d1))
    (x : Nat) :
    (((x &&& m0) >>> (d0 * W)) + ((x &&& m1) <<< (d1 * W)) < 2 ^ (S * W)) ∧
    ∀ j, j < S →
      getSlot W (((x &&& m0) >>> (d0 * W)) + ((x &&& m1) <<< (d1 * W))) j = getSlot W x (f j) := by
  rw [hm0, hm1, specMaskFast_eq_specMask, specMaskFast_eq_specMask]
  have h0_lt : (x &&& specMask W S p0) >>> (d0 * W) < 2 ^ (S * W) :=
    shr_lt (slots_and_specMask (S := S) (x := x) hW p0).1
  have h1_lt : (x &&& specMask W S p1) <<< (d1 * W) < 2 ^ (S * W) :=
    shl_and_specMask_lt hW p1 hbound1
  have h0_gs : ∀ j, getSlot W ((x &&& specMask W S p0) >>> (d0 * W)) j =
      if j + d0 < S ∧ p0 (j + d0) = true then getSlot W x (j + d0) else 0 := fun j => by
    rw [getSlot_shr, (slots_and_specMask hW p0).2]
  have h1_gs : ∀ j, getSlot W ((x &&& specMask W S p1) <<< (d1 * W)) j =
      if d1 ≤ j then (if j - d1 < S ∧ p1 (j - d1) = true then getSlot W x (j - d1) else 0) else 0 := fun j => by
    rw [getSlot_shl, (slots_and_specMask hW p1).2]
  have hsum_lt : ∀ j, j < S →
      getSlot W ((x &&& specMask W S p0) >>> (d0 * W)) j +
      getSlot W ((x &&& specMask W S p1) <<< (d1 * W)) j < 2 ^ W := by
    intro j hj
    rw [h0_gs, h1_gs]
    rcases hspec ⟨j, hj⟩ with ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
    · have h1z : (if d1 ≤ j then (if j - d1 < S ∧ p1 (j - d1) = true then getSlot W x (j - d1) else 0) else 0) = 0 := by
        by_cases hd : d1 ≤ j
        · simp only [hd, ↓reduceIte]; exact ite_eq_right_iff.mpr (fun hc => absurd ⟨hd, hc⟩ hB)
        · simp [hd]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn), h1z, Nat.add_zero]; exact getSlot_lt W x _
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hA), Nat.zero_add,
          ite_eq_left_iff.mpr (fun hn => absurd hB.1 hn), ite_eq_left_iff.mpr (fun hn => absurd hB.2 hn)]
      exact getSlot_lt W x _
  obtain ⟨hlt, hgs⟩ := slots_add h0_lt h1_lt hsum_lt
  refine ⟨hlt, fun j hj => ?_⟩
  rw [hgs j hj, h0_gs, h1_gs]
  rcases hspec ⟨j, hj⟩ with ⟨hA, hB, hf⟩ | ⟨hA, hB, hf⟩
  · have h1z : (if d1 ≤ j then (if j - d1 < S ∧ p1 (j - d1) = true then getSlot W x (j - d1) else 0) else 0) = 0 := by
      by_cases hd : d1 ≤ j
      · simp only [hd, ↓reduceIte]; exact ite_eq_right_iff.mpr (fun hc => absurd ⟨hd, hc⟩ hB)
      · simp [hd]
    rw [ite_eq_left_iff.mpr (fun hn => absurd hA hn), h1z, Nat.add_zero, hf]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hA), Nat.zero_add,
        ite_eq_left_iff.mpr (fun hn => absurd hB.1 hn), ite_eq_left_iff.mpr (fun hn => absurd hB.2 hn), hf]

/-- Soundness for a 5-term symmetric shift-swap operator:
    `((x &&& m0) >>> (2*d*W)) + ((x &&& m1) >>> (d*W)) + (x &&& m2) + ((x &&& m3) <<< (d*W)) + ((x &&& m4) <<< (2*d*W))`. -/
theorem eval_shift5 {W S d m0 m1 m2 m3 m4 : Nat} (hW : 0 < W)
    (p0 p1 p2 p3 p4 : Nat → Bool) (f : Nat → Nat)
    (hm0 : m0 = specMaskFast W S p0)
    (hm1 : m1 = specMaskFast W S p1)
    (hm2 : m2 = specMaskFast W S p2)
    (hm3 : m3 = specMaskFast W S p3)
    (hm4 : m4 = specMaskFast W S p4)
    (hbound3 : ∀ i, i < S → p3 i = true → i + d < S)
    (hbound4 : ∀ i, i < S → p4 i = true → i + (2 * d) < S)
    (hspec : ∀ j : Fin S,
      let b0 := decide (j.val + 2 * d < S ∧ p0 (j.val + 2 * d) = true)
      let b1 := decide (j.val + d < S ∧ p1 (j.val + d) = true)
      let b2 := decide (p2 j.val = true)
      let b3 := decide (d ≤ j.val ∧ j.val - d < S ∧ p3 (j.val - d) = true)
      let b4 := decide (2 * d ≤ j.val ∧ j.val - 2 * d < S ∧ p4 (j.val - 2 * d) = true)
      (b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat = 1) ∧
      (b0 = true → f j.val = j.val + 2 * d) ∧
      (b1 = true → f j.val = j.val + d) ∧
      (b2 = true → f j.val = j.val) ∧
      (b3 = true → f j.val = j.val - d) ∧
      (b4 = true → f j.val = j.val - 2 * d))
    (x : Nat) :
    let t0 := (x &&& m0) >>> (2 * d * W)
    let t1 := (x &&& m1) >>> (d * W)
    let t2 := x &&& m2
    let t3 := (x &&& m3) <<< (d * W)
    let t4 := (x &&& m4) <<< (2 * d * W)
    (t0 + t1 + t2 + t3 + t4 < 2 ^ (S * W)) ∧
    ∀ j, j < S → getSlot W (t0 + t1 + t2 + t3 + t4) j = getSlot W x (f j) := by
  intro t0 t1 t2 t3 t4
  have ht0_lt : t0 < 2 ^ (S * W) := by
    dsimp [t0]; rw [hm0, specMaskFast_eq_specMask]
    exact shr_lt (slots_and_specMask (S := S) (x := x) hW p0).1
  have ht1_lt : t1 < 2 ^ (S * W) := by
    dsimp [t1]; rw [hm1, specMaskFast_eq_specMask]
    exact shr_lt (slots_and_specMask (S := S) (x := x) hW p1).1
  have ht2_lt : t2 < 2 ^ (S * W) := by
    dsimp [t2]; rw [hm2, specMaskFast_eq_specMask]
    exact (slots_and_specMask (S := S) (x := x) hW p2).1
  have ht3_lt : t3 < 2 ^ (S * W) := by
    dsimp [t3]; rw [hm3, specMaskFast_eq_specMask]
    exact shl_and_specMask_lt hW p3 hbound3
  have ht4_lt : t4 < 2 ^ (S * W) := by
    dsimp [t4]; rw [hm4, specMaskFast_eq_specMask]
    exact shl_and_specMask_lt hW p4 hbound4
  have hgs0 : ∀ j, j < S → getSlot W t0 j =
      if decide (j + 2 * d < S ∧ p0 (j + 2 * d) = true) then getSlot W x (j + 2 * d) else 0 := fun j _ => by
    dsimp [t0]; rw [hm0, specMaskFast_eq_specMask, getSlot_shr, (slots_and_specMask hW p0).2]
    by_cases h : j + 2 * d < S ∧ p0 (j + 2 * d) = true <;> simp [h]
  have hgs1 : ∀ j, j < S → getSlot W t1 j =
      if decide (j + d < S ∧ p1 (j + d) = true) then getSlot W x (j + d) else 0 := fun j _ => by
    dsimp [t1]; rw [hm1, specMaskFast_eq_specMask, getSlot_shr, (slots_and_specMask hW p1).2]
    by_cases h : j + d < S ∧ p1 (j + d) = true <;> simp [h]
  have hgs2 : ∀ j, j < S → getSlot W t2 j =
      if decide (p2 j = true) then getSlot W x j else 0 := fun j hj => by
    dsimp [t2]; rw [hm2, specMaskFast_eq_specMask, (slots_and_specMask hW p2).2]
    by_cases h : p2 j = true <;> simp [hj, h]
  have hgs3 : ∀ j, j < S → getSlot W t3 j =
      if decide (d ≤ j ∧ j - d < S ∧ p3 (j - d) = true) then getSlot W x (j - d) else 0 := fun j _ => by
    dsimp [t3]; rw [hm3, specMaskFast_eq_specMask, getSlot_shl, (slots_and_specMask hW p3).2]
    by_cases hd : d ≤ j
    · by_cases hp : j - d < S ∧ p3 (j - d) = true <;> simp [hd, hp]
    · simp [hd]
  have hgs4 : ∀ j, j < S → getSlot W t4 j =
      if decide (2 * d ≤ j ∧ j - 2 * d < S ∧ p4 (j - 2 * d) = true) then getSlot W x (j - 2 * d) else 0 := fun j _ => by
    dsimp [t4]; rw [hm4, specMaskFast_eq_specMask, getSlot_shl, (slots_and_specMask hW p4).2]
    by_cases hd : 2 * d ≤ j
    · by_cases hp : j - 2 * d < S ∧ p4 (j - 2 * d) = true <;> simp [hd, hp]
    · simp [hd]
  have h5 : ∀ j, j < S →
      getSlot W t0 j + getSlot W t1 j + getSlot W t2 j + getSlot W t3 j + getSlot W t4 j = getSlot W x (f j) := by
    intro j hj
    rw [hgs0 j hj, hgs1 j hj, hgs2 j hj, hgs3 j hj, hgs4 j hj]
    obtain ⟨hsum1, hf0, hf1, hf2, hf3, hf4⟩ := hspec ⟨j, hj⟩
    cases hb0 : decide (j + 2 * d < S ∧ p0 (j + 2 * d) = true) <;>
    cases hb1 : decide (j + d < S ∧ p1 (j + d) = true) <;>
    cases hb2 : decide (p2 j = true) <;>
    cases hb3 : decide (d ≤ j ∧ j - d < S ∧ p3 (j - d) = true) <;>
    cases hb4 : decide (2 * d ≤ j ∧ j - 2 * d < S ∧ p4 (j - 2 * d) = true) <;>
    simp [hb0, hb1, hb2, hb3, hb4] at hsum1 ⊢
    · rw [hf4 hb4]
    · rw [hf3 hb3]
    · rw [hf2 hb2]
    · rw [hf1 hb1]
    · rw [hf0 hb0]
  have h01 := slots_add ht0_lt ht1_lt (fun j hj => by
    have := h5 j hj; have := getSlot_lt W x (f j); omega)
  have h012 := slots_add h01.1 ht2_lt (fun j hj => by
    rw [h01.2 j hj]; have := h5 j hj; have := getSlot_lt W x (f j); omega)
  have h0123 := slots_add h012.1 ht3_lt (fun j hj => by
    rw [h012.2 j hj, h01.2 j hj]; have := h5 j hj; have := getSlot_lt W x (f j); omega)
  have h01234 := slots_add h0123.1 ht4_lt (fun j hj => by
    rw [h0123.2 j hj, h012.2 j hj, h01.2 j hj]; have := h5 j hj; have := getSlot_lt W x (f j); omega)
  refine ⟨h01234.1, fun j hj => ?_⟩
  rw [h01234.2 j hj, h0123.2 j hj, h012.2 j hj, h01.2 j hj, h5 j hj]

end Rubik4x4
