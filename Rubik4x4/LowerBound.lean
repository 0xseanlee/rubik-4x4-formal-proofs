import Rubik4x4.FiberCard

/-!
# Parity, Centre-Colour Fiber Bound, and Master Lower-Bound Theorems

Provides:
1. Exact inversion-parity `invPar24` on `Fin 24 → Fin 24` with proof that swapping flips parity
   and `invPar24 (f ∘ g) = xor (invPar24 f) (invPar24 g)` for all bijections.
2. `ssqtmPar (p : Perm) : Bool` (XOR of wing-rep parity and corner-sticker parity), proved
   invariant under colour equivalence and matching `wordCost Metric.SSQTM cw % 2 == 1`.
3. Exact injection of `(S_4)^6 ∩ A_24` into `Fin (12 * 24 ^ 5)`.
4. Master lower-bound theorems `lower_bound_anchored` (BTM / SSTM) and
   `lower_bound_anchored_ssqtm` (SSQTM with parity).
-/

namespace Rubik4x4

/-! ### 1. XOR-Fold and Inversion Parity on `Fin 24` -/

def xorFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, g => xor (xorFin n (fun i => g ⟨i.val, by omega⟩)) (g ⟨n, by omega⟩)

theorem xorFin_ext {n : Nat} {g1 g2 : Fin n → Bool} (h : ∀ i, g1 i = g2 i) :
    xorFin n g1 = xorFin n g2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold xorFin
    rw [ih (fun i => h _), h]

theorem xorFin_const_false (n : Nat) : xorFin n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ k ih => unfold xorFin; rw [ih]; rfl

theorem xorFin_xor (n : Nat) (g1 g2 : Fin n → Bool) :
    xorFin n (fun i => xor (g1 i) (g2 i)) = xor (xorFin n g1) (xorFin n g2) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold xorFin
    rw [ih (fun i => g1 _) (fun i => g2 _)]
    dsimp only
    cases xorFin k (fun i => g1 _) <;> cases xorFin k (fun i => g2 _) <;>
      cases g1 ⟨k, by omega⟩ <;> cases g2 ⟨k, by omega⟩ <;> rfl

theorem xorFin_single {n : Nat} (k : Fin n) (b : Bool) :
    xorFin n (fun i => if i = k then b else false) = b := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    unfold xorFin
    by_cases hk : k.val = m
    · have hkeq : k = ⟨m, by omega⟩ := Fin.ext hk
      have h0 : xorFin m (fun i : Fin m => if (⟨i.val, by omega⟩ : Fin (m + 1)) = k then b else false) = false := by
        rw [xorFin_ext (g2 := fun _ => false) (fun i => by
          have hne : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ k := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hne])]
        exact xorFin_const_false m
      rw [h0, hkeq]; simp
    · have hlt : k.val < m := by omega
      have hne : (⟨m, by omega⟩ : Fin (m + 1)) ≠ k := fun h => hk (congrArg Fin.val h).symm
      have hsub : xorFin m (fun i : Fin m => if (⟨i.val, by omega⟩ : Fin (m + 1)) = k then b else false) =
          xorFin m (fun i : Fin m => if i = ⟨k.val, hlt⟩ then b else false) := by
        apply xorFin_ext; intro i
        by_cases h : i = ⟨k.val, hlt⟩
        · have heq : (⟨i.val, by omega⟩ : Fin (m + 1)) = k := Fin.ext (by simpa using congrArg Fin.val h)
          simp [h, heq]
        · have hne' : (⟨i.val, by omega⟩ : Fin (m + 1)) ≠ k := fun heq =>
            h (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [h, hne']
      rw [hsub, ih ⟨k.val, hlt⟩]; simp [hne]

theorem xorFin_comm (n m : Nat) (g : Fin n → Fin m → Bool) :
    xorFin n (fun i => xorFin m (fun j => g i j)) = xorFin m (fun j => xorFin n (fun i => g i j)) := by
  induction n with
  | zero =>
    change false = xorFin m (fun _ => false)
    exact (xorFin_const_false m).symm
  | succ k ih =>
    change xor (xorFin k (fun i => xorFin m (fun j => g ⟨i.val, by omega⟩ j)))
               (xorFin m (fun j => g ⟨k, by omega⟩ j)) =
           xorFin m (fun j => xor (xorFin k (fun i => g ⟨i.val, by omega⟩ j)) (g ⟨k, by omega⟩ j))
    rw [ih (fun i j => g ⟨i.val, by omega⟩ j), ← xorFin_xor]

def invPar24 (f : Fin 24 → Fin 24) : Bool :=
  xorFin 24 fun i => xorFin 24 fun j => decide (i.val < j.val ∧ (f j).val < (f i).val)

theorem invPar24_ext {f g : Fin 24 → Fin 24} (h : ∀ x, f x = g x) : invPar24 f = invPar24 g := by
  unfold invPar24
  apply xorFin_ext; intro i
  apply xorFin_ext; intro j
  rw [h i, h j]

theorem invPar24_id : invPar24 id = false := by decide +kernel

/-- Swapping two distinct inputs flips `invPar24` for any injective function `f : Fin 24 → Fin 24`. -/
theorem invPar24_comp_swap24_lt (f : Fin 24 → Fin 24) (hf : ∀ x y, f x = f y → x = y)
    (a b : Fin 24) (hab : a.val < b.val) :
    invPar24 (fun x => f (swap24 a b x)) = !(invPar24 f) := by
  have hxor : xor (invPar24 f) (invPar24 (fun x => f (swap24 a b x))) = true := by
    unfold invPar24
    rw [← xorFin_xor]
    have hstep1 : (xorFin 24 fun i => xor (xorFin 24 fun j => decide (i.val < j.val ∧ (f j).val < (f i).val))
        (xorFin 24 fun j => decide (i.val < j.val ∧ (f (swap24 a b j)).val < (f (swap24 a b i)).val))) =
      xorFin 24 fun i => xorFin 24 fun j =>
        xor (decide (i.val < j.val ∧ (f j).val < (f i).val))
            (decide (i.val < j.val ∧ (f (swap24 a b j)).val < (f (swap24 a b i)).val)) := by
      apply xorFin_ext; intro i; exact (xorFin_xor 24 _ _).symm
    rw [hstep1]
    -- Split the 2D XOR into:
    --   A(i, j): i < a ∧ (j = a ∨ j = b)  [cancels per row i]
    --   B(i, j): b < j ∧ (i = a ∨ i = b)  [cancels per col j]
    --   C(i, j): (i = a ∧ a < j ∧ j < b) ∨ (j = b ∧ a < i ∧ i < b)  [cancels diagonally]
    --   E(i, j): i = a ∧ j = b  [equals true once!]
    let D (i j : Fin 24) : Bool :=
      xor (decide (i.val < j.val ∧ (f j).val < (f i).val))
          (decide (i.val < j.val ∧ (f (swap24 a b j)).val < (f (swap24 a b i)).val))
    let A (i j : Fin 24) : Bool := if i.val < a.val && (j == a || j == b) then D i j else false
    let B (i j : Fin 24) : Bool := if b.val < j.val && (i == a || i == b) then D i j else false
    let C (i j : Fin 24) : Bool :=
      if (i == a && a.val < j.val && j.val < b.val) || (j == b && a.val < i.val && i.val < b.val) then D i j else false
    let E (i j : Fin 24) : Bool := if i = a ∧ j = b then true else false
    have hdecomp : ∀ i j : Fin 24, D i j = xor (A i j) (xor (B i j) (xor (C i j) (E i j))) := by
      intro i j
      have hne_ab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
      have hfa_fb : (f a).val ≠ (f b).val := fun h => hne_ab (hf a b (Fin.ext h))
      by_cases hia : i = a
      · subst hia
        by_cases hjb : j = b
        · subst hjb
          have hD : D i j = true := by
            dsimp [D]
            have hs1 : swap24 i j i = j := by unfold swap24; simp
            have hs2 : swap24 i j j = i := by unfold swap24; simp [hne_ab.symm]
            rw [hs1, hs2]
            by_cases hlt : (f j).val < (f i).val
            · have hgt : ¬ (f i).val < (f j).val := by omega
              simp [hab, hlt, hgt]
            · have hgt : (f i).val < (f j).val := by omega
              simp [hab, hlt, hgt]
          have hA : A i j = false := by dsimp [A]; simp
          have hB : B i j = false := by dsimp [B]; simp
          have hC : C i j = false := by dsimp [C]; simp
          have hE : E i j = true := by dsimp [E]; simp
          rw [hD, hA, hB, hC, hE]; rfl
        · by_cases hj_lt : j.val < b.val
          · by_cases hj_gt : i.val < j.val
            · have hA : A i j = false := by dsimp [A]; simp
              have hB : B i j = false := by dsimp [B]; simp [show ¬ b.val < j.val by omega]
              have hC : C i j = D i j := by dsimp [C]; simp [hj_gt, hj_lt]
              have hE : E i j = false := by dsimp [E]; simp [hjb]
              rw [hA, hB, hC, hE]; cases D i j <;> rfl
            · have hD : D i j = false := by dsimp [D]; simp [hj_gt]
              have hA : A i j = false := by dsimp [A]; simp
              have hB : B i j = false := by dsimp [B]; simp [show ¬ b.val < j.val by omega]
              have hC : C i j = false := by dsimp [C]; simp [hj_gt, hjb]
              have hE : E i j = false := by dsimp [E]; simp [hjb]
              rw [hD, hA, hB, hC, hE]; rfl
          · have hj_gt : b.val < j.val := by
              have : j.val ≠ b.val := fun h => hjb (Fin.ext h)
              omega
            have hA : A i j = false := by dsimp [A]; simp
            have hB : B i j = D i j := by dsimp [B]; simp [hj_gt]
            have hC : C i j = false := by dsimp [C]; simp [show ¬ j.val < b.val by omega, hjb]
            have hE : E i j = false := by dsimp [E]; simp [hjb]
            rw [hA, hB, hC, hE]; cases D i j <;> rfl
      · by_cases hib : i = b
        · subst hib
          by_cases hj_gt : i.val < j.val
          · have hA : A i j = false := by dsimp [A]; simp [show ¬ i.val < a.val by omega]
            have hB : B i j = D i j := by dsimp [B]; simp [hj_gt]
            have hC : C i j = false := by
              dsimp [C]; simp [hia, show ¬ j = i by intro h; subst h; omega]
            have hE : E i j = false := by dsimp [E]; simp [hia]
            rw [hA, hB, hC, hE]; cases D i j <;> rfl
          · have hD : D i j = false := by dsimp [D]; simp [hj_gt]
            have hA : A i j = false := by dsimp [A]; simp [show ¬ i.val < a.val by omega]
            have hB : B i j = false := by dsimp [B]; simp [hj_gt]
            have hC : C i j = false := by dsimp [C]; simp [hia, show ¬ i.val < i.val by omega]
            have hE : E i j = false := by dsimp [E]; simp [hia]
            rw [hD, hA, hB, hC, hE]; rfl
        · -- i ≠ a ∧ i ≠ b
          by_cases hja : j = a
          · subst hja
            by_cases hi_lt : i.val < j.val
            · have hA : A i j = D i j := by dsimp [A]; simp [hi_lt]
              have hB : B i j = false := by dsimp [B]; simp [hia, hib]
              have hC : C i j = false := by dsimp [C]; simp [hia, hne_ab]
              have hE : E i j = false := by dsimp [E]; simp [hia]
              rw [hA, hB, hC, hE]; cases D i j <;> rfl
            · have hD : D i j = false := by dsimp [D]; simp [hi_lt]
              have hA : A i j = false := by dsimp [A]; simp [hi_lt]
              have hB : B i j = false := by dsimp [B]; simp [hia, hib]
              have hC : C i j = false := by dsimp [C]; simp [hia, hne_ab]
              have hE : E i j = false := by dsimp [E]; simp [hia]
              rw [hD, hA, hB, hC, hE]; rfl
          · by_cases hjb : j = b
            · subst hjb
              by_cases hi_lta : i.val < a.val
              · have hA : A i j = D i j := by dsimp [A]; simp [hi_lta]
                have hB : B i j = false := by dsimp [B]; simp [hia, hib]
                have hC : C i j = false := by dsimp [C]; simp [hia, show ¬ a.val < i.val by omega]
                have hE : E i j = false := by dsimp [E]; simp [hia]
                rw [hA, hB, hC, hE]; cases D i j <;> rfl
              · by_cases hi_ltb : i.val < j.val
                · have hi_gta : a.val < i.val := by
                    have : i.val ≠ a.val := fun h => hia (Fin.ext h)
                    omega
                  have hA : A i j = false := by dsimp [A]; simp [hi_lta]
                  have hB : B i j = false := by dsimp [B]; simp [hia, hib]
                  have hC : C i j = D i j := by dsimp [C]; simp [hia, hi_gta, hi_ltb]
                  have hE : E i j = false := by dsimp [E]; simp [hia]
                  rw [hA, hB, hC, hE]; cases D i j <;> rfl
                · have hD : D i j = false := by dsimp [D]; simp [hi_ltb]
                  have hA : A i j = false := by dsimp [A]; simp [hi_lta]
                  have hB : B i j = false := by dsimp [B]; simp [hia, hib]
                  have hC : C i j = false := by dsimp [C]; simp [hia, hi_ltb]
                  have hE : E i j = false := by dsimp [E]; simp [hia]
                  rw [hD, hA, hB, hC, hE]; rfl
            · -- i, j ∉ {a, b}
              have hswi : swap24 a b i = i := by unfold swap24; simp [hia, hib]
              have hswj : swap24 a b j = j := by unfold swap24; simp [hja, hjb]
              have hD : D i j = false := by
                dsimp [D]; rw [hswi, hswj]
                cases decide (i.val < j.val ∧ (f j).val < (f i).val) <;> rfl
              have hA : A i j = false := by dsimp [A]; simp [hja, hjb]
              have hB : B i j = false := by dsimp [B]; simp [hia, hib]
              have hC : C i j = false := by dsimp [C]; simp [hia, hjb]
              have hE : E i j = false := by dsimp [E]; simp [hia]
              rw [hD, hA, hB, hC, hE]; rfl
    -- Now sum A, B, C, E separately!
    have hsumA : (xorFin 24 fun i => xorFin 24 fun j => A i j) = false := by
      rw [xorFin_ext (g2 := fun _ => false) (fun i => by
        by_cases hia : i.val < a.val
        · have hi_nea : i ≠ a := fun h => by have := congrArg Fin.val h; omega
          have hi_neb : i ≠ b := fun h => by have := congrArg Fin.val h; omega
          have hswi : swap24 a b i = i := by unfold swap24; simp [hi_nea, hi_neb]
          have hne_ab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
          have hDa : D i a = xor (decide ((f a).val < (f i).val)) (decide ((f b).val < (f i).val)) := by
            dsimp [D]; rw [hswi, show swap24 a b a = b by unfold swap24; simp]; simp [hia]
          have hDb : D i b = xor (decide ((f b).val < (f i).val)) (decide ((f a).val < (f i).val)) := by
            dsimp [D]; rw [hswi, show swap24 a b b = a by unfold swap24; simp [hne_ab.symm]]
            simp [show i.val < b.val by omega]
          have hEq : D i a = D i b := by
            rw [hDa, hDb]; cases decide ((f a).val < (f i).val) <;> cases decide ((f b).val < (f i).val) <;> rfl
          let v := D i a
          have hrow : (fun j => A i j) = fun j => xor (if j = a then v else false) (if j = b then v else false) := by
            funext j; dsimp [A]
            by_cases hja : j = a
            · subst hja; simp [hia, hne_ab, v]
            · by_cases hjb : j = b
              · subst hjb; simp [hia, hja, hEq, v]
              · simp [hia, hja, hjb]
          rw [hrow, xorFin_xor, xorFin_single a v, xorFin_single b v]; cases v <;> rfl
        · rw [xorFin_ext (g2 := fun _ => false) (fun j => by dsimp [A]; simp [hia])]
          exact xorFin_const_false 24)]
      exact xorFin_const_false 24
    have hsumB : (xorFin 24 fun i => xorFin 24 fun j => B i j) = false := by
      rw [xorFin_comm]
      rw [xorFin_ext (g2 := fun _ => false) (fun j => by
        by_cases hjb : b.val < j.val
        · have hj_nea : j ≠ a := fun h => by have := congrArg Fin.val h; omega
          have hj_neb : j ≠ b := fun h => by have := congrArg Fin.val h; omega
          have hswj : swap24 a b j = j := by unfold swap24; simp [hj_nea, hj_neb]
          have hne_ab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
          have hDa : D a j = xor (decide ((f j).val < (f a).val)) (decide ((f j).val < (f b).val)) := by
            dsimp [D]; rw [hswj, show swap24 a b a = b by unfold swap24; simp]
            simp [show a.val < j.val by omega]
          have hDb : D b j = xor (decide ((f j).val < (f b).val)) (decide ((f j).val < (f a).val)) := by
            dsimp [D]; rw [hswj, show swap24 a b b = a by unfold swap24; simp [hne_ab.symm]]
            simp [hjb]
          have hEq : D a j = D b j := by
            rw [hDa, hDb]; cases decide ((f j).val < (f a).val) <;> cases decide ((f j).val < (f b).val) <;> rfl
          let v := D a j
          have hcol : (fun i => B i j) = fun i => xor (if i = a then v else false) (if i = b then v else false) := by
            funext i; dsimp [B]
            by_cases hia : i = a
            · subst hia; simp [hjb, hne_ab, v]
            · by_cases hib : i = b
              · subst hib; simp [hjb, hia, hEq, v]
              · simp [hjb, hia, hib]
          rw [hcol, xorFin_xor, xorFin_single a v, xorFin_single b v]; cases v <;> rfl
        · rw [xorFin_ext (g2 := fun _ => false) (fun i => by dsimp [B]; simp [hjb])]
          exact xorFin_const_false 24)]
      exact xorFin_const_false 24
    have hsumC : (xorFin 24 fun i => xorFin 24 fun j => C i j) = false := by
      let C1 (i j : Fin 24) : Bool := if i = a ∧ a.val < j.val ∧ j.val < b.val then D i j else false
      let C2 (i j : Fin 24) : Bool := if j = b ∧ a.val < i.val ∧ i.val < b.val then D i j else false
      have hCeq : ∀ i j, C i j = xor (C1 i j) (C2 i j) := by
        intro i j; dsimp [C, C1, C2]
        by_cases h1 : i = a ∧ a.val < j.val ∧ j.val < b.val
        · have h2 : ¬ (j = b ∧ a.val < i.val ∧ i.val < b.val) := by intro h; omega
          simp [h1, h2]
        · by_cases h2 : j = b ∧ a.val < i.val ∧ i.val < b.val
          · simp [h1, h2]
          · have hc_f : C i j = false := by
              dsimp [C]
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ite_eq_right_iff]
              intro h; rcases h with ⟨⟨h1a, h1b⟩, h1c⟩ | ⟨⟨h2a, h2b⟩, h2c⟩
              · exact absurd ⟨h1a, h1b, h1c⟩ h1
              · exact absurd ⟨h2a, h2b, h2c⟩ h2
            change C i j = xor (C1 i j) (C2 i j)
            rw [hc_f]; dsimp [C1, C2]; simp [h1, h2]
      have hsplit : (xorFin 24 fun i => xorFin 24 fun j => C i j) =
          xor (xorFin 24 fun i => xorFin 24 fun j => C1 i j)
              (xorFin 24 fun i => xorFin 24 fun j => C2 i j) := by
        rw [← xorFin_xor]
        apply xorFin_ext; intro i
        rw [← xorFin_xor]
        apply xorFin_ext; intro j
        exact hCeq i j
      rw [hsplit]
      have hC1 : (xorFin 24 fun i => xorFin 24 fun j => C1 i j) =
          xorFin 24 fun k => if a.val < k.val ∧ k.val < b.val then D a k else false := by
        rw [xorFin_ext (g2 := fun i => if i = a then xorFin 24 (fun k => if a.val < k.val ∧ k.val < b.val then D a k else false) else false) (fun i => by
          by_cases hia : i = a
          · subst hia; simp [C1]
          · simp [C1, hia, xorFin_const_false])]
        exact xorFin_single a _
      have hC2 : (xorFin 24 fun i => xorFin 24 fun j => C2 i j) =
          xorFin 24 fun k => if a.val < k.val ∧ k.val < b.val then D k b else false := by
        rw [xorFin_comm]
        rw [xorFin_ext (g2 := fun j => if j = b then xorFin 24 (fun k => if a.val < k.val ∧ k.val < b.val then D k b else false) else false) (fun j => by
          by_cases hjb : j = b
          · subst hjb; simp [C2]
          · simp [C2, hjb, xorFin_const_false])]
        exact xorFin_single b _
      rw [hC1, hC2, ← xorFin_xor]
      rw [xorFin_ext (g2 := fun _ => false) (fun k => by
        by_cases hk : a.val < k.val ∧ k.val < b.val
        · have hk_nea : k ≠ a := fun h => by have := congrArg Fin.val h; omega
          have hk_neb : k ≠ b := fun h => by have := congrArg Fin.val h; omega
          have hne_ab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
          have hswk : swap24 a b k = k := by unfold swap24; simp [hk_nea, hk_neb]
          have hfk_a : (f k).val ≠ (f a).val := fun h => hk_nea (hf k a (Fin.ext h))
          have hfk_b : (f k).val ≠ (f b).val := fun h => hk_neb (hf k b (Fin.ext h))
          have h1 : D a k = xor (decide ((f k).val < (f a).val)) (decide ((f k).val < (f b).val)) := by
            dsimp [D]; rw [hswk, show swap24 a b a = b by unfold swap24; simp]; simp [hk.1]
          have h2 : D k b = xor (decide ((f b).val < (f k).val)) (decide ((f a).val < (f k).val)) := by
            dsimp [D]; rw [hswk, show swap24 a b b = a by unfold swap24; simp [hne_ab.symm]]; simp [hk.2]
          have hEq : D a k = D k b := by
            rw [h1, h2]
            by_cases hka : (f k).val < (f a).val
            · have hak : ¬ (f a).val < (f k).val := by omega
              by_cases hkb : (f k).val < (f b).val
              · have hbk : ¬ (f b).val < (f k).val := by omega
                simp [hka, hak, hkb, hbk]
              · have hbk : (f b).val < (f k).val := by omega
                simp [hka, hak, hkb, hbk]
            · have hak : (f a).val < (f k).val := by omega
              by_cases hkb : (f k).val < (f b).val
              · have hbk : ¬ (f b).val < (f k).val := by omega
                simp [hka, hak, hkb, hbk]
              · have hbk : (f b).val < (f k).val := by omega
                simp [hka, hak, hkb, hbk]
          simp [hk, hEq]
        · simp [hk])]
      exact xorFin_const_false 24
    have hsumE : (xorFin 24 fun i => xorFin 24 fun j => E i j) = true := by
      rw [xorFin_ext (g2 := fun i => if i = a then true else false) (fun i => by
        by_cases hia : i = a
        · subst hia
          rw [xorFin_ext (g2 := fun j => if j = b then true else false) (fun j => by dsimp [E]; simp)]
          simpa using xorFin_single b true
        · rw [xorFin_ext (g2 := fun _ => false) (fun j => by dsimp [E]; simp [hia])]
          simp [hia, xorFin_const_false])]
      exact xorFin_single a true
    have htotal : (xorFin 24 fun i => xorFin 24 fun j => D i j) =
        xor (xorFin 24 fun i => xorFin 24 fun j => A i j)
          (xor (xorFin 24 fun i => xorFin 24 fun j => B i j)
            (xor (xorFin 24 fun i => xorFin 24 fun j => C i j)
                 (xorFin 24 fun i => xorFin 24 fun j => E i j))) := by
      rw [← xorFin_xor, ← xorFin_xor, ← xorFin_xor]
      apply xorFin_ext; intro i
      rw [← xorFin_xor, ← xorFin_xor, ← xorFin_xor]
      apply xorFin_ext; intro j
      exact hdecomp i j
    change (xorFin 24 fun i => xorFin 24 fun j => D i j) = true
    rw [htotal, hsumA, hsumB, hsumC, hsumE]; rfl
  cases h : invPar24 f <;> rw [h] at hxor <;>
    cases h2 : invPar24 (fun x => f (swap24 a b x)) <;> rw [h2] at hxor <;> simp at hxor ⊢

theorem invPar24_comp_swap24 (f : Fin 24 → Fin 24) (hf : ∀ x y, f x = f y → x = y)
    (a b : Fin 24) (hab : a ≠ b) :
    invPar24 (fun x => f (swap24 a b x)) = !(invPar24 f) := by
  by_cases hlt : a.val < b.val
  · exact invPar24_comp_swap24_lt f hf a b hlt
  · have hgt : b.val < a.val := by
      have : a.val ≠ b.val := fun h => hab (Fin.ext h)
      omega
    rw [invPar24_ext (g := fun x => f (swap24 b a x)) (fun x => by rw [swap24_comm])]
    exact invPar24_comp_swap24_lt f hf b a hgt

/-- Inversion parity is a homomorphism on bijections of `Fin 24`. -/
theorem invPar24_comp_bij (f g : Fin 24 → Fin 24)
    (hf : ∀ x y, f x = f y → x = y)
    (hg : ∀ x y, g x = g y → x = y)
    (hg_surj : ∀ y, ∃ x, g x = y) :
    invPar24 (fun x => f (g x)) = xor (invPar24 f) (invPar24 g) := by
  have haux : ∀ (n : Nat), n ≤ 24 →
      ∀ (g' : Fin 24 → Fin 24),
        (∀ x y, g' x = g' y → x = y) →
        (∀ y, ∃ x, g' x = y) →
        (∀ x : Fin 24, n ≤ x.val → g' x = x) →
        invPar24 (fun x => f (g' x)) = xor (invPar24 f) (invPar24 g') := by
    intro n
    induction n with
    | zero =>
      intro _ g' _ _ hfix
      have hgid : g' = id := funext fun x => hfix x (Nat.zero_le _)
      rw [hgid, invPar24_id]
      rw [invPar24_ext (g := f) (fun _ => rfl)]
      simp
    | succ k ih =>
      intro hk g' hg' hsurj hfix
      let kf : Fin 24 := ⟨k, by omega⟩
      obtain ⟨x0, hx0⟩ := hsurj kf
      have hx0_le : x0.val ≤ k := by
        apply Classical.byContradiction; intro hgt
        have := hfix x0 (by omega)
        rw [hx0] at this
        have := congrArg Fin.val this; dsimp [kf] at this; omega
      by_cases heq : x0 = kf
      · apply ih (by omega) g' hg' hsurj
        intro x hx
        by_cases hxk : x.val = k
        · have : x = kf := Fin.ext hxk
          rw [heq] at hx0; rw [this]; exact hx0
        · exact hfix x (by omega)
      · let g'' : Fin 24 → Fin 24 := fun x => g' (swap24 kf x0 x)
        have hg'' : ∀ x y, g'' x = g'' y → x = y := by
          intro x y h
          have h1 := hg' _ _ h
          have h2 := congrArg (swap24 kf x0) h1
          simpa [swap24_invol] using h2
        have hsurj'' : ∀ y, ∃ x, g'' x = y := by
          intro y; obtain ⟨x, hx⟩ := hsurj y
          exact ⟨swap24 kf x0 x, by dsimp [g'']; rw [swap24_invol]; exact hx⟩
        have hfix'' : ∀ x : Fin 24, k ≤ x.val → g'' x = x := by
          intro x hx
          by_cases hxk : x.val = k
          · have hxf : x = kf := Fin.ext hxk
            rw [hxf]
            change g' (swap24 kf x0 kf) = kf
            rw [show swap24 kf x0 kf = x0 by unfold swap24; simp]
            exact hx0
          · have hx_ne_k : x ≠ kf := fun h => hxk (congrArg Fin.val h)
            have hx_ne_x0 : x ≠ x0 := fun h => by have := congrArg Fin.val h; omega
            dsimp [g'']
            rw [show swap24 kf x0 x = x by unfold swap24; simp [hx_ne_k, hx_ne_x0]]
            exact hfix x (by omega)
        have hih := ih (by omega) g'' hg'' hsurj'' hfix''
        have hsw1 : invPar24 (fun x => f (g' x)) = !(invPar24 (fun x => f (g'' x))) := by
          have := invPar24_comp_swap24 (fun x => f (g'' x)) (fun x y h => hg'' x y (hf _ _ h)) kf x0 (Ne.symm heq)
          rw [invPar24_ext (g := fun x => f (g' x)) (fun x => by dsimp [g'']; rw [swap24_invol])] at this
          exact this
        have hsw2 : invPar24 g' = !(invPar24 g'') := by
          have := invPar24_comp_swap24 g'' hg'' kf x0 (Ne.symm heq)
          rw [invPar24_ext (g := g') (fun x => by dsimp [g'']; rw [swap24_invol])] at this
          exact this
        rw [hsw1, hsw2, hih]
        cases invPar24 f <;> cases invPar24 g'' <;> rfl
  exact haux 24 (Nat.le_refl 24) g hg hg_surj (fun x hx => absurd x.isLt (by omega))

theorem invPar24_cyc3 : ∀ k : Fin 22, invPar24 (cyc3 k) = false := by decide +kernel

theorem invPar24_inA24Gen {f : Fin 24 → Fin 24} (hf : InA24Gen f) : invPar24 f = false := by
  induction hf with
  | id => exact invPar24_id
  | @step k f0 hf0 ih =>
    have hf_bij : ∀ x y : Fin 24, f0 x = f0 y → x = y := by
      obtain ⟨g, _, hgf, _⟩ := inA24Gen_inv hf0
      intro x y h; have := congrArg g h; rw [hgf, hgf] at this; exact this
    have hc_inj : ∀ k' : Fin 22, ∀ x y : Fin 24, cyc3 k' x = cyc3 k' y → x = y := by decide +kernel
    have hc_surj : ∀ k' : Fin 22, ∀ y : Fin 24, ∃ x : Fin 24, cyc3 k' x = y := by decide +kernel
    rw [invPar24_comp_bij _ (cyc3 k) hf_bij (hc_inj k) (hc_surj k), ih, invPar24_cyc3 k]; rfl

theorem invPar24_evenFyPerm (c : Nat) : invPar24 (evenFyPerm c) = false :=
  invPar24_inA24Gen (evenFyPerm_inA24Gen c)

/-! ### 2. Induced Permutations on Wings, Centres, and Corners, and SSQTM Parity -/

def cornerPlaces : Array Place :=
  ((List.finRange 96).filter (fun u => isCornerPlace u)).toArray

theorem cornerPlaces_size : cornerPlaces.size = 24 := by decide +kernel

def cornerPlace (i : Fin 24) : Place :=
  cornerPlaces[i.val]'(by rw [cornerPlaces_size]; exact i.isLt)

def cornerIdxOf (p : Place) : Fin 24 :=
  ((List.finRange 24).find? (fun i => cornerPlace i == p)).getD ⟨0, by omega⟩

def wingIdxOf (p : Place) : Fin 24 :=
  ((List.finRange 24).find? (fun i => wingRep i == p)).getD ⟨0, by omega⟩

def centIdxOf (p : Place) : Fin 24 :=
  ((List.finRange 24).find? (fun i => centrePlace i == p)).getD ⟨0, by omega⟩

theorem cornerIdxOf_cornerPlace : ∀ i : Fin 24, cornerIdxOf (cornerPlace i) = i := by decide +kernel
theorem wingIdxOf_wingRep : ∀ i : Fin 24, wingIdxOf (wingRep i) = i := by decide +kernel
theorem centIdxOf_centrePlace : ∀ i : Fin 24, centIdxOf (centrePlace i) = i := by decide +kernel

theorem cornerPlace_mem : ∀ u : Place, isCornerPlace u = true → cornerPlace (cornerIdxOf u) = u := by
  decide +kernel
theorem wingRep_mem : ∀ u : Place, isWingRep u = true → wingRep (wingIdxOf u) = u := by
  decide +kernel
def isCentrePlace (u : Place) : Bool := (List.finRange 24).any (fun c => centrePlace c == u)

theorem centrePlace_mem : ∀ u : Place, isCentrePlace u = true → centrePlace (centIdxOf u) = u := by
  decide +kernel

theorem isCornerPlace_cornerPlace : ∀ i : Fin 24, isCornerPlace (cornerPlace i) = true := by decide +kernel
theorem isWingRep_wingRep : ∀ i : Fin 24, isWingRep (wingRep i) = true := by decide +kernel
theorem isCentrePlace_centrePlace : ∀ i : Fin 24, isCentrePlace (centrePlace i) = true := by decide +kernel

theorem layerTurn_preserves_centre :
    ∀ (a : Fin 3) (l : Fin 3) (u : Place),
      isCentrePlace u = true → isCentrePlace ((layerTurn a ⟨l.val + 1, by omega⟩).apply u) = true := by
  decide +kernel

theorem anchored_preserves_centre {p : Perm} (hp : InAnchored p) {u : Place}
    (hu : isCentrePlace u = true) : isCentrePlace (p.apply u) = true := by
  induction hp generalizing u with
  | id => rw [Perm.apply_id]; exact hu
  | step a l _ ih =>
    rw [Perm.apply_comp]
    exact ih (layerTurn_preserves_centre a l u hu)

def wingPermOf (p : Perm) : Fin 24 → Fin 24 := fun i => wingIdxOf (p.apply (wingRep i))
def centPermOf (p : Perm) : Fin 24 → Fin 24 := fun i => centIdxOf (p.apply (centrePlace i))
def cornerPermOf (p : Perm) : Fin 24 → Fin 24 := fun i => cornerIdxOf (p.apply (cornerPlace i))

theorem wingPermOf_comp {p q : Perm} (hq : InAnchored q) (i : Fin 24) :
    wingPermOf (p.comp q) i = wingPermOf p (wingPermOf q i) := by
  unfold wingPermOf
  rw [Perm.apply_comp, wingRep_mem _ (anchored_preserves_wingRep hq (isWingRep_wingRep i))]

theorem cornerPermOf_comp {p q : Perm} (hq : InAnchored q) (i : Fin 24) :
    cornerPermOf (p.comp q) i = cornerPermOf p (cornerPermOf q i) := by
  unfold cornerPermOf
  rw [Perm.apply_comp, cornerPlace_mem _ (anchored_preserves_corner hq (isCornerPlace_cornerPlace i))]

theorem centPermOf_comp {p q : Perm} (hq : InAnchored q) (i : Fin 24) :
    centPermOf (p.comp q) i = centPermOf p (centPermOf q i) := by
  unfold centPermOf
  rw [Perm.apply_comp, centrePlace_mem _ (anchored_preserves_centre hq (isCentrePlace_centrePlace i))]

theorem layerTurn_inj :
    ∀ (a : Fin 3) (l : Fin 3) (u v : Place),
      (layerTurn a ⟨l.val + 1, by omega⟩).apply u = (layerTurn a ⟨l.val + 1, by omega⟩).apply v → u = v := by
  decide +kernel

theorem anchored_apply_inj {p : Perm} (hp : InAnchored p) {u v : Place}
    (h : p.apply u = p.apply v) : u = v := by
  induction hp generalizing u v with
  | id => simpa [Perm.apply_id] using h
  | step a l _ ih =>
    rw [Perm.apply_comp, Perm.apply_comp] at h
    exact layerTurn_inj a l u v (ih h)

/-- Every `p ∈ InAnchored` has a left/right inverse in `InAnchored` (since `layerTurn^4 = id`). -/

theorem anchored_inv {p : Perm} (hp : InAnchored p) :
    ∃ q : Perm, InAnchored q ∧ p.comp q = Perm.id ∧ q.comp p = Perm.id := by
  induction hp with
  | id => exact ⟨Perm.id, InAnchored.id, Perm.id_comp Perm.isCanon_id, Perm.id_comp Perm.isCanon_id⟩
  | @step a l p0 hp0 ih =>
    obtain ⟨q0, hq0, hpq, hqp⟩ := ih
    let g := layerTurn a ⟨l.val + 1, by omega⟩
    let g3 := g.pow 3
    have hg_anc : InAnchored g := by
      have h := InAnchored.step a l InAnchored.id
      change InAnchored (Perm.id.comp g) at h
      rwa [Perm.id_comp (layerTurn_isCanon _ _)] at h
    have hg3_anc : InAnchored g3 := inAnchored_pow hg_anc 3
    have hgg3 : g.comp g3 = Perm.id := by
      have h4 := layerTurn_pow4 a ⟨l.val + 1, by omega⟩
      simpa [Perm.pow, g, g3] using h4
    have hg3g : g3.comp g = Perm.id := by
      have h4 := layerTurn_pow4 a ⟨l.val + 1, by omega⟩
      have hpow : g3.comp g = g.comp g3 := by
        dsimp [g3, Perm.pow]
        have hc : g.IsCanon := layerTurn_isCanon _ _
        rw [Perm.comp_id hc, Perm.comp_assoc, Perm.comp_assoc]
      rw [hpow]; exact hgg3
    refine ⟨g3.comp q0, inAnchored_comp hg3_anc hq0, ?_, ?_⟩
    · calc (p0.comp g).comp (g3.comp q0)
        = p0.comp ((g.comp g3).comp q0) := by rw [Perm.comp_assoc, Perm.comp_assoc]
        _ = p0.comp q0 := by rw [hgg3, Perm.id_comp (inAnchored_isCanon hq0)]
        _ = Perm.id := hpq
    · calc (g3.comp q0).comp (p0.comp g)
        = g3.comp ((q0.comp p0).comp g) := by rw [Perm.comp_assoc, Perm.comp_assoc]
        _ = g3.comp g := by rw [hqp, Perm.id_comp (layerTurn_isCanon _ _)]
        _ = Perm.id := hg3g

theorem wingPermOf_bij {p : Perm} (hp : InAnchored p) :
    (∀ x y, wingPermOf p x = wingPermOf p y → x = y) ∧ (∀ y, ∃ x, wingPermOf p x = y) := by
  obtain ⟨q, hq, hpq, hqp⟩ := anchored_inv hp
  refine ⟨?_, ?_⟩
  · intro x y h
    have h1 := congrArg (wingPermOf q) h
    rw [← wingPermOf_comp hp, ← wingPermOf_comp hp, hqp] at h1
    simpa [wingPermOf, Perm.apply_id, wingIdxOf_wingRep] using h1
  · intro y
    refine ⟨wingPermOf q y, ?_⟩
    rw [← wingPermOf_comp hq, hpq]
    simp [wingPermOf, Perm.apply_id, wingIdxOf_wingRep]

theorem cornerPermOf_bij {p : Perm} (hp : InAnchored p) :
    (∀ x y, cornerPermOf p x = cornerPermOf p y → x = y) ∧ (∀ y, ∃ x, cornerPermOf p x = y) := by
  obtain ⟨q, hq, hpq, hqp⟩ := anchored_inv hp
  refine ⟨?_, ?_⟩
  · intro x y h
    have h1 := congrArg (cornerPermOf q) h
    rw [← cornerPermOf_comp hp, ← cornerPermOf_comp hp, hqp] at h1
    simpa [cornerPermOf, Perm.apply_id, cornerIdxOf_cornerPlace] using h1
  · intro y
    refine ⟨cornerPermOf q y, ?_⟩
    rw [← cornerPermOf_comp hq, hpq]
    simp [cornerPermOf, Perm.apply_id, cornerIdxOf_cornerPlace]

theorem centPermOf_bij {p : Perm} (hp : InAnchored p) :
    (∀ x y, centPermOf p x = centPermOf p y → x = y) ∧ (∀ y, ∃ x, centPermOf p x = y) := by
  obtain ⟨q, hq, hpq, hqp⟩ := anchored_inv hp
  refine ⟨?_, ?_⟩
  · intro x y h
    have h1 := congrArg (centPermOf q) h
    rw [← centPermOf_comp hp, ← centPermOf_comp hp, hqp] at h1
    simpa [centPermOf, Perm.apply_id, centIdxOf_centrePlace] using h1
  · intro y
    refine ⟨centPermOf q y, ?_⟩
    rw [← centPermOf_comp hq, hpq]
    simp [centPermOf, Perm.apply_id, centIdxOf_centrePlace]

theorem oddWingPerm_wingPar : invPar24 (wingPermOf oddWingPerm) = true := by decide +kernel

/-- Total SSQTM parity of an anchored permutation: XOR of wing-rep parity and corner-sticker parity. -/
def ssqtmPar (p : Perm) : Bool :=
  xor (invPar24 (wingPermOf p)) (invPar24 (cornerPermOf p))

theorem ssqtmPar_comp {p q : Perm} (hp : InAnchored p) (hq : InAnchored q) :
    ssqtmPar (p.comp q) = xor (ssqtmPar p) (ssqtmPar q) := by
  unfold ssqtmPar
  have hw := invPar24_comp_bij (wingPermOf p) (wingPermOf q) (wingPermOf_bij hp).1 (wingPermOf_bij hq).1 (wingPermOf_bij hq).2
  have hc := invPar24_comp_bij (cornerPermOf p) (cornerPermOf q) (cornerPermOf_bij hp).1 (cornerPermOf_bij hq).1 (cornerPermOf_bij hq).2
  rw [invPar24_ext (g := fun i => wingPermOf p (wingPermOf q i)) (wingPermOf_comp hq)]
  rw [invPar24_ext (g := fun i => cornerPermOf p (cornerPermOf q i)) (cornerPermOf_comp hq)]
  rw [hw, hc]
  cases invPar24 (wingPermOf p) <;> cases invPar24 (wingPermOf q) <;>
    cases invPar24 (cornerPermOf p) <;> cases invPar24 (cornerPermOf q) <;> rfl

theorem ssqtmPar_id : ssqtmPar Perm.id = false := by decide +kernel

theorem ssqtmPar_layerTurn :
    ∀ (a : Fin 3) (l : Fin 3), ssqtmPar (layerTurn a ⟨l.val + 1, by omega⟩) = true := by
  decide +kernel

theorem ssqtmPar_pow_layerTurn (a : Fin 3) (l : Fin 3) (k : Nat) :
    ssqtmPar ((layerTurn a ⟨l.val + 1, by omega⟩).pow k) = (k % 2 == 1) := by
  have hg : InAnchored (layerTurn a ⟨l.val + 1, by omega⟩) := by
    have h := InAnchored.step a l InAnchored.id
    change InAnchored (Perm.id.comp (layerTurn a ⟨l.val + 1, by omega⟩)) at h
    rwa [Perm.id_comp (layerTurn_isCanon _ _)] at h
  induction k with
  | zero => exact ssqtmPar_id
  | succ m ih =>
    change ssqtmPar ((layerTurn a ⟨l.val + 1, by omega⟩).comp ((layerTurn a ⟨l.val + 1, by omega⟩).pow m)) = _
    rw [ssqtmPar_comp hg (inAnchored_pow hg m), ssqtmPar_layerTurn a l, ih]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [Nat.add_mod, hm]

theorem ssqtmPar_blockPerm (a : Fin 3) (u : AxisBlock) :
    ssqtmPar (blockPerm a u) = blockSSQTMParity u := by
  have hlt : ∀ (l : Fin 3), InAnchored (layerTurn a ⟨l.val + 1, by omega⟩) := fun l => by
    have h := InAnchored.step a l InAnchored.id
    change InAnchored (Perm.id.comp (layerTurn a ⟨l.val + 1, by omega⟩)) at h
    rwa [Perm.id_comp (layerTurn_isCanon _ _)] at h
  have hlt1 : InAnchored (layerTurn a 1) := hlt 0
  have hlt2 : InAnchored (layerTurn a 2) := hlt 1
  have hlt3 : InAnchored (layerTurn a 3) := hlt 2
  unfold blockPerm blockSSQTMParity
  rw [ssqtmPar_comp (inAnchored_pow hlt1 _) (inAnchored_comp (inAnchored_pow hlt2 _) (inAnchored_pow hlt3 _))]
  rw [ssqtmPar_comp (inAnchored_pow hlt2 _) (inAnchored_pow hlt3 _)]
  have p1 : ssqtmPar ((layerTurn a 1).pow (blockU1 u)) = (blockU1 u % 2 == 1) := ssqtmPar_pow_layerTurn a 0 _
  have p2 : ssqtmPar ((layerTurn a 2).pow (blockU2 u)) = (blockU2 u % 2 == 1) := ssqtmPar_pow_layerTurn a 1 _
  have p3 : ssqtmPar ((layerTurn a 3).pow (blockU3 u)) = (blockU3 u % 2 == 1) := ssqtmPar_pow_layerTurn a 2 _
  rw [p1, p2, p3]
  rcases Nat.mod_two_eq_zero_or_one (blockU1 u) with h1 | h1 <;>
  rcases Nat.mod_two_eq_zero_or_one (blockU2 u) with h2 | h2 <;>
  rcases Nat.mod_two_eq_zero_or_one (blockU3 u) with h3 | h3 <;>
  simp [Nat.add_mod, h1, h2, h3]

theorem ssqtmPar_evalCanWord (cw : CanWord) :
    ssqtmPar (evalCanWord cw) = (wordCost Metric.SSQTM cw % 2 == 1) := by
  induction cw with
  | nil =>
    simp only [evalCanWord, wordCost]
    exact ssqtmPar_id
  | cons hd tl ih =>
    rcases hd with ⟨a, u⟩
    simp only [evalCanWord, wordCost]
    rw [ssqtmPar_comp (blockPerm_inAnchored a u) (evalCanWord_inAnchored tl),
        ssqtmPar_blockPerm a u, ih, ← blockDist_ssqtm_parity u]
    rcases Nat.mod_two_eq_zero_or_one (blockDist Metric.SSQTM u) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (wordCost Metric.SSQTM tl) with h2 | h2 <;>
    simp [Nat.add_mod, h1, h2]

/-! ### 3. Injection of `(S_4)^6 ∩ A_24` into `Fin (12 * 24 ^ 5)` -/

def invPar4 (t : Fin 4 → Fin 4) : Bool :=
  xorFin 4 fun i => xorFin 4 fun j => decide (i.val < j.val ∧ (t j).val < (t i).val)

def rank4FullVal (a b0 c0 : Nat) : Nat :=
  let b := if a < b0 then b0 - 1 else b0
  let c := c0 - (if a < c0 then 1 else 0) - (if b0 < c0 then 1 else 0)
  a * 6 + b * 2 + c

def rank4Full (t : Fin 4 → Fin 4) : Fin 24 :=
  ⟨rank4FullVal (t 0).val (t 1).val (t 2).val % 24, Nat.mod_lt _ (by omega)⟩

def rank4HalfVal (a b0 : Nat) : Nat :=
  let b := if a < b0 then b0 - 1 else b0
  a * 3 + b

def rank4Half (t : Fin 4 → Fin 4) : Fin 12 :=
  ⟨rank4HalfVal (t 0).val (t 1).val % 12, Nat.mod_lt _ (by omega)⟩

theorem rank4FullVal_inj (a1 b1 c1 a2 b2 c2 : Fin 4)
    (hab1 : a1 ≠ b1) (hac1 : a1 ≠ c1) (hbc1 : b1 ≠ c1)
    (hab2 : a2 ≠ b2) (hac2 : a2 ≠ c2) (hbc2 : b2 ≠ c2)
    (heq : rank4FullVal a1.val b1.val c1.val % 24 = rank4FullVal a2.val b2.val c2.val % 24) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have hne1 : a1.val ≠ b1.val := fun h => hab1 (Fin.ext h)
  have hne2 : a1.val ≠ c1.val := fun h => hac1 (Fin.ext h)
  have hne3 : b1.val ≠ c1.val := fun h => hbc1 (Fin.ext h)
  have hne4 : a2.val ≠ b2.val := fun h => hab2 (Fin.ext h)
  have hne5 : a2.val ≠ c2.val := fun h => hac2 (Fin.ext h)
  have hne6 : b2.val ≠ c2.val := fun h => hbc2 (Fin.ext h)
  have ha1 := a1.isLt; have hb1 := b1.isLt; have hc1 := c1.isLt
  have ha2 := a2.isLt; have hb2 := b2.isLt; have hc2 := c2.isLt
  have hlt : ∀ (a b c : Fin 4), a.val ≠ b.val → a.val ≠ c.val → b.val ≠ c.val →
      rank4FullVal a.val b.val c.val < 24 := by
    intro a b c h1 h2 h3
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    dsimp [rank4FullVal]
    by_cases hab : a.val < b.val <;> by_cases hac : a.val < c.val <;> by_cases hbc : b.val < c.val <;>
      simp [hab, hac, hbc] <;> omega
  rw [Nat.mod_eq_of_lt (hlt a1 b1 c1 hne1 hne2 hne3),
      Nat.mod_eq_of_lt (hlt a2 b2 c2 hne4 hne5 hne6)] at heq
  have h1_lt : (if a1.val < b1.val then b1.val - 1 else b1.val) < 3 := by
    by_cases h : a1.val < b1.val <;> simp [h] <;> omega
  have h2_lt : (if a2.val < b2.val then b2.val - 1 else b2.val) < 3 := by
    by_cases h : a2.val < b2.val <;> simp [h] <;> omega
  have hc1_lt : (c1.val - (if a1.val < c1.val then 1 else 0) - (if b1.val < c1.val then 1 else 0)) < 2 := by
    by_cases h1 : a1.val < c1.val <;> by_cases h2 : b1.val < c1.val <;> simp [h1, h2] <;> omega
  have hc2_lt : (c2.val - (if a2.val < c2.val then 1 else 0) - (if b2.val < c2.val then 1 else 0)) < 2 := by
    by_cases h1 : a2.val < c2.val <;> by_cases h2 : b2.val < c2.val <;> simp [h1, h2] <;> omega
  dsimp [rank4FullVal] at heq
  have ha_eq : a1.val = a2.val := by omega
  have hb_eq : b1.val = b2.val := by
    have : (if a1.val < b1.val then b1.val - 1 else b1.val) = (if a2.val < b2.val then b2.val - 1 else b2.val) := by omega
    rw [ha_eq] at this
    by_cases h1 : a2.val < b1.val <;> by_cases h2 : a2.val < b2.val <;> simp [h1, h2] at this <;> omega
  have hc_eq : c1.val = c2.val := by
    have : (c1.val - (if a1.val < c1.val then 1 else 0) - (if b1.val < c1.val then 1 else 0)) =
           (c2.val - (if a2.val < c2.val then 1 else 0) - (if b2.val < c2.val then 1 else 0)) := by omega
    rw [ha_eq, hb_eq] at this
    by_cases h1 : a2.val < c1.val <;> by_cases h2 : b2.val < c1.val <;>
      by_cases h3 : a2.val < c2.val <;> by_cases h4 : b2.val < c2.val <;>
      simp [h1, h2, h3, h4] at this <;> omega
  exact ⟨Fin.ext ha_eq, Fin.ext hb_eq, Fin.ext hc_eq⟩

theorem rank4HalfVal_inj : ∀ (a1 b1 a2 b2 : Fin 4),
    a1 ≠ b1 → a2 ≠ b2 →
    rank4HalfVal a1.val b1.val % 12 = rank4HalfVal a2.val b2.val % 12 →
    a1 = a2 ∧ b1 = b2 := by
  decide +kernel

theorem rank4Full_inj (t1 t2 : Fin 4 → Fin 4)
    (h1 : ∀ x y, t1 x = t1 y → x = y) (h2 : ∀ x y, t2 x = t2 y → x = y)
    (heq : rank4Full t1 = rank4Full t2) : ∀ x : Fin 4, t1 x = t2 x := by
  have hval := congrArg Fin.val heq
  dsimp [rank4Full] at hval
  obtain ⟨h0, h1', h2'⟩ := rank4FullVal_inj (t1 0) (t1 1) (t1 2) (t2 0) (t2 1) (t2 2)
    (fun h => by have := h1 0 1 h; contradiction)
    (fun h => by have := h1 0 2 h; contradiction)
    (fun h => by have := h1 1 2 h; contradiction)
    (fun h => by have := h2 0 1 h; contradiction)
    (fun h => by have := h2 0 2 h; contradiction)
    (fun h => by have := h2 1 2 h; contradiction) hval
  have h3' : t1 3 = t2 3 := by
    have h0v := congrArg Fin.val h0; have h1v := congrArg Fin.val h1'; have h2v := congrArg Fin.val h2'
    have hne01_1 : (t1 0).val ≠ (t1 1).val := fun h => by have := h1 0 1 (Fin.ext h); contradiction
    have hne02_1 : (t1 0).val ≠ (t1 2).val := fun h => by have := h1 0 2 (Fin.ext h); contradiction
    have hne12_1 : (t1 1).val ≠ (t1 2).val := fun h => by have := h1 1 2 (Fin.ext h); contradiction
    have hne03_1 : (t1 0).val ≠ (t1 3).val := fun h => by have := h1 0 3 (Fin.ext h); contradiction
    have hne13_1 : (t1 1).val ≠ (t1 3).val := fun h => by have := h1 1 3 (Fin.ext h); contradiction
    have hne23_1 : (t1 2).val ≠ (t1 3).val := fun h => by have := h1 2 3 (Fin.ext h); contradiction
    have hne03_2 : (t2 0).val ≠ (t2 3).val := fun h => by have := h2 0 3 (Fin.ext h); contradiction
    have hne13_2 : (t2 1).val ≠ (t2 3).val := fun h => by have := h2 1 3 (Fin.ext h); contradiction
    have hne23_2 : (t2 2).val ≠ (t2 3).val := fun h => by have := h2 2 3 (Fin.ext h); contradiction
    have ha1 := (t1 0).isLt; have hb1 := (t1 1).isLt; have hc1 := (t1 2).isLt; have hd1 := (t1 3).isLt
    have hd2 := (t2 3).isLt
    exact Fin.ext (by omega)
  intro x
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1'
  | ⟨2, _⟩ => exact h2'
  | ⟨3, _⟩ => exact h3'

theorem rank4Half_inj (t1 t2 : Fin 4 → Fin 4)
    (h1 : ∀ x y, t1 x = t1 y → x = y) (h2 : ∀ x y, t2 x = t2 y → x = y)
    (hpar : invPar4 t1 = invPar4 t2)
    (heq : rank4Half t1 = rank4Half t2) : ∀ x : Fin 4, t1 x = t2 x := by
  have hval := congrArg Fin.val heq
  dsimp [rank4Half] at hval
  obtain ⟨h0, h1'⟩ := rank4HalfVal_inj (t1 0) (t1 1) (t2 0) (t2 1)
    (fun h => by have := h1 0 1 h; contradiction)
    (fun h => by have := h2 0 1 h; contradiction) hval
  have hne01_1 : (t1 0).val ≠ (t1 1).val := fun h => by have := h1 0 1 (Fin.ext h); contradiction
  have hne02_1 : (t1 0).val ≠ (t1 2).val := fun h => by have := h1 0 2 (Fin.ext h); contradiction
  have hne12_1 : (t1 1).val ≠ (t1 2).val := fun h => by have := h1 1 2 (Fin.ext h); contradiction
  have hne03_1 : (t1 0).val ≠ (t1 3).val := fun h => by have := h1 0 3 (Fin.ext h); contradiction
  have hne13_1 : (t1 1).val ≠ (t1 3).val := fun h => by have := h1 1 3 (Fin.ext h); contradiction
  have hne23_1 : (t1 2).val ≠ (t1 3).val := fun h => by have := h1 2 3 (Fin.ext h); contradiction
  have hne02_2 : (t2 0).val ≠ (t2 2).val := fun h => by have := h2 0 2 (Fin.ext h); contradiction
  have hne12_2 : (t2 1).val ≠ (t2 2).val := fun h => by have := h2 1 2 (Fin.ext h); contradiction
  have hne03_2 : (t2 0).val ≠ (t2 3).val := fun h => by have := h2 0 3 (Fin.ext h); contradiction
  have hne13_2 : (t2 1).val ≠ (t2 3).val := fun h => by have := h2 1 3 (Fin.ext h); contradiction
  have hne23_2 : (t2 2).val ≠ (t2 3).val := fun h => by have := h2 2 3 (Fin.ext h); contradiction
  have ha1 := (t1 0).isLt; have hb1 := (t1 1).isLt; have hc1 := (t1 2).isLt; have hd1 := (t1 3).isLt
  have hc2 := (t2 2).isLt; have hd2 := (t2 3).isLt
  have h0v := congrArg Fin.val h0; have h1v := congrArg Fin.val h1'
  by_cases h2eq : t1 2 = t2 2
  · have h2v := congrArg Fin.val h2eq
    have h3eq : t1 3 = t2 3 := Fin.ext (by omega)
    intro x
    match x with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1'
    | ⟨2, _⟩ => exact h2eq
    | ⟨3, _⟩ => exact h3eq
  · have hsw : t1 2 = t2 3 ∧ t1 3 = t2 2 := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    exfalso
    have hcheck : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        invPar4 (fun x => match x.val with | 0 => a | 1 => b | 2 => c | _ => d) ≠
        invPar4 (fun x => match x.val with | 0 => a | 1 => b | 2 => d | _ => c) := by
      decide +kernel
    have ht1 : t1 = fun x => match x.val with | 0 => t1 0 | 1 => t1 1 | 2 => t1 2 | _ => t1 3 := by
      funext x; match x with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
    have ht2 : t2 = fun x => match x.val with | 0 => t1 0 | 1 => t1 1 | 2 => t1 3 | _ => t1 2 := by
      funext x; match x with
      | ⟨0, _⟩ => exact h0.symm
      | ⟨1, _⟩ => exact h1'.symm
      | ⟨2, _⟩ => exact hsw.2.symm
      | ⟨3, _⟩ => exact hsw.1.symm
    rw [ht1, ht2] at hpar
    exact hcheck (t1 0) (t1 1) (t1 2) (t1 3)
      (fun h => hne01_1 (congrArg Fin.val h)) (fun h => hne02_1 (congrArg Fin.val h))
      (fun h => hne03_1 (congrArg Fin.val h)) (fun h => hne12_1 (congrArg Fin.val h))
      (fun h => hne13_1 (congrArg Fin.val h)) (fun h => hne23_1 (congrArg Fin.val h)) hpar

def blockRestrict (σ : Fin 24 → Fin 24) (f : Fin 6) (k : Fin 4) : Fin 4 :=
  ⟨(σ ⟨4 * f.val + k.val, by omega⟩).val % 4, Nat.mod_lt _ (by omega)⟩

theorem xorFin_24_blocks (g : Fin 24 → Bool) :
    xorFin 24 g = xorFin 6 fun f => xorFin 4 fun k => g ⟨4 * f.val + k.val, by omega⟩ := by
  -- Both sides are explicit 24-term XORs; prove by unfolding!
  have h : ∀ (g : Fin 24 → Bool),
      xorFin 24 g = xorFin 6 fun f => xorFin 4 fun k => g ⟨4 * f.val + k.val, by omega⟩ := by
    intro g
    simp only [xorFin]
    generalize g ⟨0, _⟩ = b0; generalize g ⟨1, _⟩ = b1; generalize g ⟨2, _⟩ = b2; generalize g ⟨3, _⟩ = b3
    generalize g ⟨4, _⟩ = b4; generalize g ⟨5, _⟩ = b5; generalize g ⟨6, _⟩ = b6; generalize g ⟨7, _⟩ = b7
    generalize g ⟨8, _⟩ = b8; generalize g ⟨9, _⟩ = b9; generalize g ⟨10, _⟩ = b10; generalize g ⟨11, _⟩ = b11
    generalize g ⟨12, _⟩ = b12; generalize g ⟨13, _⟩ = b13; generalize g ⟨14, _⟩ = b14; generalize g ⟨15, _⟩ = b15
    generalize g ⟨16, _⟩ = b16; generalize g ⟨17, _⟩ = b17; generalize g ⟨18, _⟩ = b18; generalize g ⟨19, _⟩ = b19
    generalize g ⟨20, _⟩ = b20; generalize g ⟨21, _⟩ = b21; generalize g ⟨22, _⟩ = b22; generalize g ⟨23, _⟩ = b23
    simp only [Bool.false_xor, Bool.xor_assoc]
  exact h g

theorem invPar24_block_decomp (σ : Fin 24 → Fin 24) (hblk : ∀ x : Fin 24, (σ x).val / 4 = x.val / 4) :
    invPar24 σ = xorFin 6 fun f => invPar4 (blockRestrict σ f) := by
  unfold invPar24 invPar4
  rw [xorFin_24_blocks]
  apply xorFin_ext; intro f
  have hrow : ∀ k : Fin 4,
      (xorFin 24 fun j => decide ((4 * f.val + k.val) < j.val ∧ (σ j).val < (σ ⟨4 * f.val + k.val, by omega⟩).val)) =
      (xorFin 4 fun m => decide (k.val < m.val ∧ (blockRestrict σ f m).val < (blockRestrict σ f k).val)) := by
    intro k
    rw [xorFin_24_blocks]
    rw [xorFin_ext (g2 := fun f' => if f' = f then xorFin 4 (fun m => decide (k.val < m.val ∧ (blockRestrict σ f m).val < (blockRestrict σ f k).val)) else false) (fun f' => by
      by_cases hff : f' = f
      · subst hff
        simp only [ite_true]
        apply xorFin_ext; intro m
        have hb1 := hblk ⟨4 * f'.val + k.val, by omega⟩
        have hb2 := hblk ⟨4 * f'.val + m.val, by omega⟩
        dsimp only at hb1 hb2
        have hq1 : (σ ⟨4 * f'.val + k.val, by omega⟩).val / 4 = f'.val := by omega
        have hq2 : (σ ⟨4 * f'.val + m.val, by omega⟩).val / 4 = f'.val := by omega
        dsimp [blockRestrict]
        have hiff : (4 * f'.val + k.val < 4 * f'.val + m.val ∧
            (σ ⟨4 * f'.val + m.val, by omega⟩).val < (σ ⟨4 * f'.val + k.val, by omega⟩).val) ↔
            (k.val < m.val ∧ (σ ⟨4 * f'.val + m.val, by omega⟩).val % 4 < (σ ⟨4 * f'.val + k.val, by omega⟩).val % 4) := by
          omega
        exact decide_eq_decide.mpr hiff
      · simp only [hff, ite_false]
        rw [xorFin_ext (g2 := fun _ => false) (fun m => by
          have hb1 := hblk ⟨4 * f.val + k.val, by omega⟩
          have hb2 := hblk ⟨4 * f'.val + m.val, by omega⟩
          dsimp only at hb1 hb2
          have hne : f'.val ≠ f.val := fun h => hff (Fin.ext h)
          have hnot : ¬ (4 * f.val + k.val < 4 * f'.val + m.val ∧
              (σ ⟨4 * f'.val + m.val, by omega⟩).val < (σ ⟨4 * f.val + k.val, by omega⟩).val) := by
            omega
          exact decide_eq_false hnot)]
        exact xorFin_const_false 4)]
    exact xorFin_single f _
  apply xorFin_ext; intro k
  exact hrow k

def rankBlockEven (σ : Fin 24 → Fin 24) : Fin (12 * 24 ^ 5) :=
  let r0 := (rank4Full (blockRestrict σ 0)).val
  let r1 := (rank4Full (blockRestrict σ 1)).val
  let r2 := (rank4Full (blockRestrict σ 2)).val
  let r3 := (rank4Full (blockRestrict σ 3)).val
  let r4 := (rank4Full (blockRestrict σ 4)).val
  let r5 := (rank4Half (blockRestrict σ 5)).val
  ⟨r0 + 24 * (r1 + 24 * (r2 + 24 * (r3 + 24 * (r4 + 24 * r5)))), by
    have h0 := (rank4Full (blockRestrict σ 0)).isLt
    have h1 := (rank4Full (blockRestrict σ 1)).isLt
    have h2 := (rank4Full (blockRestrict σ 2)).isLt
    have h3 := (rank4Full (blockRestrict σ 3)).isLt
    have h4 := (rank4Full (blockRestrict σ 4)).isLt
    have h5 := (rank4Half (blockRestrict σ 5)).isLt
    omega⟩

theorem rankBlockEven_inj (σ1 σ2 : Fin 24 → Fin 24)
    (hinj1 : ∀ x y, σ1 x = σ1 y → x = y) (hinj2 : ∀ x y, σ2 x = σ2 y → x = y)
    (hblk1 : ∀ x, (σ1 x).val / 4 = x.val / 4) (hblk2 : ∀ x, (σ2 x).val / 4 = x.val / 4)
    (hpar1 : invPar24 σ1 = false) (hpar2 : invPar24 σ2 = false)
    (heq : rankBlockEven σ1 = rankBlockEven σ2) : ∀ x : Fin 24, σ1 x = σ2 x := by
  have hval := congrArg Fin.val heq
  dsimp [rankBlockEven] at hval
  have hlt0_1 := (rank4Full (blockRestrict σ1 0)).isLt; have hlt0_2 := (rank4Full (blockRestrict σ2 0)).isLt
  have hlt1_1 := (rank4Full (blockRestrict σ1 1)).isLt; have hlt1_2 := (rank4Full (blockRestrict σ2 1)).isLt
  have hlt2_1 := (rank4Full (blockRestrict σ1 2)).isLt; have hlt2_2 := (rank4Full (blockRestrict σ2 2)).isLt
  have hlt3_1 := (rank4Full (blockRestrict σ1 3)).isLt; have hlt3_2 := (rank4Full (blockRestrict σ2 3)).isLt
  have hlt4_1 := (rank4Full (blockRestrict σ1 4)).isLt; have hlt4_2 := (rank4Full (blockRestrict σ2 4)).isLt
  have hlt5_1 := (rank4Half (blockRestrict σ1 5)).isLt; have hlt5_2 := (rank4Half (blockRestrict σ2 5)).isLt
  have hr0 : rank4Full (blockRestrict σ1 0) = rank4Full (blockRestrict σ2 0) := Fin.ext (by omega)
  have hr1 : rank4Full (blockRestrict σ1 1) = rank4Full (blockRestrict σ2 1) := Fin.ext (by omega)
  have hr2 : rank4Full (blockRestrict σ1 2) = rank4Full (blockRestrict σ2 2) := Fin.ext (by omega)
  have hr3 : rank4Full (blockRestrict σ1 3) = rank4Full (blockRestrict σ2 3) := Fin.ext (by omega)
  have hr4 : rank4Full (blockRestrict σ1 4) = rank4Full (blockRestrict σ2 4) := Fin.ext (by omega)
  have hr5 : rank4Half (blockRestrict σ1 5) = rank4Half (blockRestrict σ2 5) := Fin.ext (by omega)
  have hbr_inj : ∀ (σ : Fin 24 → Fin 24), (∀ x y, σ x = σ y → x = y) →
      (∀ x, (σ x).val / 4 = x.val / 4) → ∀ f k1 k2,
      blockRestrict σ f k1 = blockRestrict σ f k2 → k1 = k2 := by
    intro σ hinj hblk f k1 k2 hk
    have hm := congrArg Fin.val hk; dsimp [blockRestrict] at hm
    have hq1 := hblk ⟨4 * f.val + k1.val, by omega⟩
    have hq2 := hblk ⟨4 * f.val + k2.val, by omega⟩
    dsimp only at hq1 hq2
    have hσeq : σ ⟨4 * f.val + k1.val, by omega⟩ = σ ⟨4 * f.val + k2.val, by omega⟩ :=
      Fin.ext (by omega)
    have hidx := congrArg Fin.val (hinj _ _ hσeq); dsimp at hidx
    exact Fin.ext (by omega)
  have heq0 := rank4Full_inj _ _ (hbr_inj σ1 hinj1 hblk1 0) (hbr_inj σ2 hinj2 hblk2 0) hr0
  have heq1 := rank4Full_inj _ _ (hbr_inj σ1 hinj1 hblk1 1) (hbr_inj σ2 hinj2 hblk2 1) hr1
  have heq2 := rank4Full_inj _ _ (hbr_inj σ1 hinj1 hblk1 2) (hbr_inj σ2 hinj2 hblk2 2) hr2
  have heq3 := rank4Full_inj _ _ (hbr_inj σ1 hinj1 hblk1 3) (hbr_inj σ2 hinj2 hblk2 3) hr3
  have heq4 := rank4Full_inj _ _ (hbr_inj σ1 hinj1 hblk1 4) (hbr_inj σ2 hinj2 hblk2 4) hr4
  have hpar5 : invPar4 (blockRestrict σ1 5) = invPar4 (blockRestrict σ2 5) := by
    have hd1 := invPar24_block_decomp σ1 hblk1
    have hd2 := invPar24_block_decomp σ2 hblk2
    rw [hpar1] at hd1; rw [hpar2] at hd2
    have h5eq : xorFin 6 (fun f => invPar4 (blockRestrict σ1 f)) =
        xorFin 6 (fun f => invPar4 (blockRestrict σ2 f)) := by rw [← hd1, ← hd2]
    unfold xorFin at h5eq
    have h04 : xorFin 5 (fun i => invPar4 (blockRestrict σ1 ⟨i.val, by omega⟩)) =
        xorFin 5 (fun i => invPar4 (blockRestrict σ2 ⟨i.val, by omega⟩)) := by
      apply xorFin_ext; intro i
      match i with
      | ⟨0, _⟩ => exact congrArg invPar4 (funext heq0)
      | ⟨1, _⟩ => exact congrArg invPar4 (funext heq1)
      | ⟨2, _⟩ => exact congrArg invPar4 (funext heq2)
      | ⟨3, _⟩ => exact congrArg invPar4 (funext heq3)
      | ⟨4, _⟩ => exact congrArg invPar4 (funext heq4)
    dsimp only at h5eq
    rw [h04] at h5eq
    generalize xorFin 5 (fun i => invPar4 (blockRestrict σ2 ⟨i.val, by omega⟩)) = z at h5eq
    cases h1p : invPar4 (blockRestrict σ1 5) <;> cases h2p : invPar4 (blockRestrict σ2 5) <;>
      cases z <;> simp [h1p, h2p] at h5eq ⊢
  have heq5 := rank4Half_inj _ _ (hbr_inj σ1 hinj1 hblk1 5) (hbr_inj σ2 hinj2 hblk2 5) hpar5 hr5
  intro x
  let f : Fin 6 := ⟨x.val / 4, by omega⟩
  let k : Fin 4 := ⟨x.val % 4, Nat.mod_lt _ (by omega)⟩
  have hxeq : x = ⟨4 * f.val + k.val, by omega⟩ := Fin.ext (by dsimp [f, k]; omega)
  have hmod : blockRestrict σ1 f k = blockRestrict σ2 f k := by
    match f with
    | ⟨0, _⟩ => exact heq0 k
    | ⟨1, _⟩ => exact heq1 k
    | ⟨2, _⟩ => exact heq2 k
    | ⟨3, _⟩ => exact heq3 k
    | ⟨4, _⟩ => exact heq4 k
    | ⟨5, _⟩ => exact heq5 k
  have hm := congrArg Fin.val hmod; dsimp [blockRestrict] at hm
  rw [← hxeq] at hm
  have hq1 := hblk1 x; have hq2 := hblk2 x
  exact Fin.ext (by omega)

/-! ### 4. Master Lower-Bound Theorems -/

theorem centrePlace_color : ∀ c : Fin 24, solved (centrePlace c) = ⟨c.val / 4, by omega⟩ := by
  decide +kernel

theorem evenFyPerm_bij (c : Nat) :
    (∀ x y, evenFyPerm c x = evenFyPerm c y → x = y) ∧ (∀ y, ∃ x, evenFyPerm c x = y) := by
  obtain ⟨g, _, hgf, hfg⟩ := inA24Gen_inv (evenFyPerm_inA24Gen c)
  exact ⟨fun x y h => by have := congrArg g h; rw [hgf, hgf] at this; exact this,
         fun y => ⟨g y, hfg y⟩⟩

theorem inAnchored_reachable {p : Perm} (hp : InAnchored p) : Reachable (act p solved) := by
  induction hp with
  | id => rw [act_id]; exact Reachable.solved
  | step a l _ ih =>
    have h := Reachable.step a ⟨l.val + 1, by omega⟩ ih
    rwa [← act_comp] at h

/-- Master lower-bound theorem for BTM and SSTM (both wing parities). -/
theorem lower_bound_anchored
    (M : Metric) (d W H : Nat)
    (corners : Fin H → Perm)
    (h_anc : ∀ i, InAnchored (corners i))
    (h_dist : ∀ i j, (∀ u : Place, isCornerPlace u = true → (corners i).apply u = (corners j).apply u) → i = j)
    (rank : ∀ (cw : CanWord), IsCanonical cw = true → wordCost M cw ≤ d →
      (∃ i : Fin H, ∀ u : Place, isCornerPlace u = true → (evalCanWord cw).apply u = (corners i).apply u) →
      Fin W)
    (hrank_inj : ∀ cw1 h1 hc1 hi1 cw2 h2 hc2 hi2,
      rank cw1 h1 hc1 hi1 = rank cw2 h2 hc2 hi2 → cw1 = cw2)
    (hW : W * (12 * 24 ^ 5) < H * (2 * (fact 24 / 2) * (fact 24 / 2))) :
    ∃ s : CubeState, Reachable s ∧ ¬ SolvableIn M d s := by
  classical
  let A := fact 24 / 2
  have hApos : 0 < A := by decide +kernel
  -- Build the concrete Perm for each (i : Fin H, b : Bool, w : Fin A, c : Fin A)
  have hperm : ∀ (x : Fin (H * (2 * A * A))),
      ∃ p : Perm, InAnchored p ∧
        (let idx := x.val
         let i : Fin H := ⟨idx / (2 * A * A), by
           have := x.isLt; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
         let rem1 := idx % (2 * A * A)
         let b : Bool := (rem1 / (A * A)) == 1
         let rem2 := rem1 % (A * A)
         let w : Nat := rem2 / A
         let c : Nat := rem2 % A
         (∀ u : Place, isCornerPlace u = true → p.apply u = (corners i).apply u) ∧
         (∀ j : Fin 24, wingPermOf p j =
           wingPermOf (corners i) (if b then wingPermOf oddWingPerm (evenFyPerm w j) else evenFyPerm w j)) ∧
         (∀ j : Fin 24, centPermOf p j =
           evenFyPerm c (centPermOf (corners i) (if b then centPermOf oddWingPerm j else j)))) := by
    intro x
    let idx := x.val
    let i : Fin H := ⟨idx / (2 * A * A), by
      have := x.isLt; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let rem1 := idx % (2 * A * A)
    let b : Bool := (rem1 / (A * A)) == 1
    let rem2 := rem1 % (A * A)
    let w : Nat := rem2 / A
    let c : Nat := rem2 % A
    obtain ⟨pc, hpc_anc, hpc_cor, hpc_wing, hpc_cent⟩ := realize_cent_A24 (evenFyPerm_inA24Gen c)
    obtain ⟨pw, hpw_anc, hpw_cor, hpw_cent, hpw_wing⟩ := realize_wing_A24 (evenFyPerm_inA24Gen w)
    let q : Perm := if b then oddWingPerm.comp pw else pw
    have hq_anc : InAnchored q := by
      dsimp [q]; split
      · exact inAnchored_comp oddWingPerm_inAnchored hpw_anc
      · exact hpw_anc
    let p : Perm := pc.comp ((corners i).comp q)
    refine ⟨p, inAnchored_comp hpc_anc (inAnchored_comp (h_anc i) hq_anc), ?_, ?_, ?_⟩
    · intro u hu
      dsimp [p]
      rw [Perm.apply_comp, Perm.apply_comp]
      have hqu : q.apply u = u := by
        dsimp [q]; split
        · rw [Perm.apply_comp, hpw_cor u hu, oddWingPerm_fixes_corners u hu]
        · exact hpw_cor u hu
      rw [hqu]
      exact hpc_cor _ (anchored_preserves_corner (h_anc i) hu)
    · intro j
      dsimp [p]
      rw [wingPermOf_comp (inAnchored_comp (h_anc i) hq_anc)]
      rw [wingPermOf_comp hq_anc]
      have hpc_w : ∀ k, wingPermOf pc k = k := fun k => by
        unfold wingPermOf; rw [hpc_wing k, wingIdxOf_wingRep]
      rw [hpc_w]
      dsimp [q]; split
      · rw [wingPermOf_comp hpw_anc]
        have hpw_w : wingPermOf pw j = evenFyPerm w j := by
          unfold wingPermOf; rw [hpw_wing j, wingIdxOf_wingRep]
        rw [hpw_w]
      · have hpw_w : wingPermOf pw j = evenFyPerm w j := by
          unfold wingPermOf; rw [hpw_wing j, wingIdxOf_wingRep]
        rw [hpw_w]
    · intro j
      dsimp [p]
      rw [centPermOf_comp (inAnchored_comp (h_anc i) hq_anc)]
      rw [centPermOf_comp hq_anc]
      have hpc_c : ∀ k, centPermOf pc k = evenFyPerm c k := fun k => by
        unfold centPermOf; rw [hpc_cent k, centIdxOf_centrePlace]
      rw [hpc_c]
      dsimp [q]; split
      · rw [centPermOf_comp hpw_anc]
        have hpw_c : centPermOf pw j = j := by
          unfold centPermOf; rw [hpw_cent j, centIdxOf_centrePlace]
        rw [hpw_c]
      · have hpw_c : centPermOf pw j = j := by
          unfold centPermOf; rw [hpw_cent j, centIdxOf_centrePlace]
        rw [hpw_c]
  -- Proof by contradiction: suppose every such state is solvable in ≤ d moves
  apply Classical.byContradiction; intro hno
  have hall : ∀ x : Fin (H * (2 * A * A)),
      SolvableIn M d (act (Classical.choose (hperm x)) solved) := by
    intro x
    apply Classical.byContradiction; intro hns
    exact hno ⟨act (Classical.choose (hperm x)) solved,
      inAnchored_reachable (Classical.choose_spec (hperm x)).1, hns⟩
  -- Map each x to a Fin W via canonical_of_solvable_anchored + rank
  have hcw : ∀ x : Fin (H * (2 * A * A)),
      ∃ cw : CanWord, IsCanonical cw = true ∧ wordCost M cw ≤ d ∧
        act (evalCanWord cw) solved = act (Classical.choose (hperm x)) solved := by
    intro x
    obtain ⟨cw, h1, h2, h3⟩ := canonical_of_solvable_anchored (Classical.choose_spec (hperm x)).1 (hall x)
    exact ⟨cw, h1, h2, h3.symm⟩
  let f : Fin (H * (2 * A * A)) → Fin W := fun x =>
    let cw := Classical.choose (hcw x)
    let hspec := Classical.choose_spec (hcw x)
    let px := Classical.choose (hperm x)
    let hpx := Classical.choose_spec (hperm x)
    have hcor : ∃ i : Fin H, ∀ u : Place, isCornerPlace u = true → (evalCanWord cw).apply u = (corners i).apply u := by
      refine ⟨⟨x.val / (2 * A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm _ _))⟩, ?_⟩
      intro u hu
      have heq := anchored_color_eq_corners_wings (evalCanWord_inAnchored cw) hpx.1 hspec.2.2 u (Or.inl hu)
      rw [heq]; exact hpx.2.1 u hu
    rank cw hspec.1 hspec.2.1 hcor
  -- Prove every fiber of f injects into Fin (12 * 24^5)
  have hfib : ∀ y : Fin W, ∃ g : Fin (H * (2 * A * A)) → Fin (12 * 24 ^ 5),
      ∀ x1 x2, f x1 = y → f x2 = y → g x1 = g x2 → x1 = x2 := by
    intro y
    by_cases hex : ∃ x0 : Fin (H * (2 * A * A)), f x0 = y
    · obtain ⟨x0, hx0⟩ := hex
      let c0 := (x0.val % (2 * A * A) % (A * A)) % A
      obtain ⟨c0_inv, _, hc0_l, hc0_r⟩ := inA24Gen_inv (evenFyPerm_inA24Gen c0)
      let g : Fin (H * (2 * A * A)) → Fin (12 * 24 ^ 5) := fun x =>
        let c := (x.val % (2 * A * A) % (A * A)) % A
        rankBlockEven (fun j => evenFyPerm c (c0_inv j))
      refine ⟨g, fun x1 x2 hf1 hf2 hg12 => ?_⟩
      have hcw_eq : Classical.choose (hcw x1) = Classical.choose (hcw x2) :=
        hrank_inj _ _ _ _ _ _ _ _ (hf1.trans hf2.symm)
      have hcw_01 : Classical.choose (hcw x0) = Classical.choose (hcw x1) :=
        hrank_inj _ _ _ _ _ _ _ _ (hx0.trans hf1.symm)
      have hstate12 : act (Classical.choose (hperm x1)) solved = act (Classical.choose (hperm x2)) solved := by
        have s1 := (Classical.choose_spec (hcw x1)).2.2
        have s2 := (Classical.choose_spec (hcw x2)).2.2
        rw [← s1, hcw_eq, s2]
      have hstate01 : act (Classical.choose (hperm x0)) solved = act (Classical.choose (hperm x1)) solved := by
        have s0 := (Classical.choose_spec (hcw x0)).2.2
        have s1 := (Classical.choose_spec (hcw x1)).2.2
        rw [← s0, hcw_01, s1]
      have hstate02 : act (Classical.choose (hperm x0)) solved = act (Classical.choose (hperm x2)) solved :=
        hstate01.trans hstate12
      let p0 := Classical.choose (hperm x0); let hp0 := Classical.choose_spec (hperm x0)
      let p1 := Classical.choose (hperm x1); let hp1 := Classical.choose_spec (hperm x1)
      let p2 := Classical.choose (hperm x2); let hp2 := Classical.choose_spec (hperm x2)
      -- 1. Corner indices agree: i0 = i1 = i2
      let i0 : Fin H := ⟨x0.val / (2 * A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x0.isLt (Nat.mul_comm _ _))⟩
      let i1 : Fin H := ⟨x1.val / (2 * A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x1.isLt (Nat.mul_comm _ _))⟩
      let i2 : Fin H := ⟨x2.val / (2 * A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x2.isLt (Nat.mul_comm _ _))⟩
      have hi01 : i0 = i1 := h_dist i0 i1 fun u hu => by
        rw [← hp0.2.1 u hu, ← hp1.2.1 u hu]
        exact anchored_color_eq_corners_wings hp0.1 hp1.1 hstate01 u (Or.inl hu)
      have hi02 : i0 = i2 := h_dist i0 i2 fun u hu => by
        rw [← hp0.2.1 u hu, ← hp2.2.1 u hu]
        exact anchored_color_eq_corners_wings hp0.1 hp2.1 hstate02 u (Or.inl hu)
      -- 2. Wing parities and wing codes agree: b0 = b1 = b2, w0 = w1 = w2
      let b0 := ((x0.val % (2 * A * A)) / (A * A)) == 1
      let b1 := ((x1.val % (2 * A * A)) / (A * A)) == 1
      let b2 := ((x2.val % (2 * A * A)) / (A * A)) == 1
      let w0 := ((x0.val % (2 * A * A)) % (A * A)) / A
      let w1 := ((x1.val % (2 * A * A)) % (A * A)) / A
      let w2 := ((x2.val % (2 * A * A)) % (A * A)) / A
      have hbw_eq : ∀ (xa xb : Fin (H * (2 * A * A)))
          (hi_eq : (⟨xa.val / (2 * A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq xa.isLt (Nat.mul_comm _ _))⟩ : Fin H) =
                   ⟨xb.val / (2 * A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq xb.isLt (Nat.mul_comm _ _))⟩)
          (hst : act (Classical.choose (hperm xa)) solved = act (Classical.choose (hperm xb)) solved),
          (((xa.val % (2 * A * A)) / (A * A)) == 1) = (((xb.val % (2 * A * A)) / (A * A)) == 1) ∧
          ((xa.val % (2 * A * A)) % (A * A)) / A = ((xb.val % (2 * A * A)) % (A * A)) / A := by
        intro xa xb hi_eq hst
        let hpa := Classical.choose_spec (hperm xa)
        let hpb := Classical.choose_spec (hperm xb)
        let ia : Fin H := ⟨xa.val / (2 * A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq xa.isLt (Nat.mul_comm _ _))⟩
        let ba := ((xa.val % (2 * A * A)) / (A * A)) == 1
        let bb := ((xb.val % (2 * A * A)) / (A * A)) == 1
        let wa := ((xa.val % (2 * A * A)) % (A * A)) / A
        let wb := ((xb.val % (2 * A * A)) % (A * A)) / A
        have hw_fn : (fun j => if ba then wingPermOf oddWingPerm (evenFyPerm wa j) else evenFyPerm wa j) =
            (fun j => if bb then wingPermOf oddWingPerm (evenFyPerm wb j) else evenFyPerm wb j) := by
          funext j
          have h1 := hpa.2.2.1 j
          have h2 := hpb.2.2.1 j
          rw [← hi_eq] at h2
          have hweq : wingPermOf (Classical.choose (hperm xa)) j = wingPermOf (Classical.choose (hperm xb)) j :=
            congrArg wingIdxOf (anchored_color_eq_corners_wings hpa.1 hpb.1 hst (wingRep j) (Or.inr (isWingRep_wingRep j)))
          rw [h1, h2] at hweq
          exact (wingPermOf_bij (h_anc ia)).1 _ _ hweq
        have hba_bb : ba = bb := by
          have hp_eq := congrArg invPar24 hw_fn
          have hpa_val : invPar24 (fun j => if ba then wingPermOf oddWingPerm (evenFyPerm wa j) else evenFyPerm wa j) = ba := by
            cases ba
            · simpa using invPar24_evenFyPerm wa
            · simp only [ite_true]
              rw [invPar24_comp_bij _ _ (wingPermOf_bij oddWingPerm_inAnchored).1 (evenFyPerm_bij wa).1 (evenFyPerm_bij wa).2]
              rw [oddWingPerm_wingPar, invPar24_evenFyPerm wa]; rfl
          have hpb_val : invPar24 (fun j => if bb then wingPermOf oddWingPerm (evenFyPerm wb j) else evenFyPerm wb j) = bb := by
            cases bb
            · simpa using invPar24_evenFyPerm wb
            · simp only [ite_true]
              rw [invPar24_comp_bij _ _ (wingPermOf_bij oddWingPerm_inAnchored).1 (evenFyPerm_bij wb).1 (evenFyPerm_bij wb).2]
              rw [oddWingPerm_wingPar, invPar24_evenFyPerm wb]; rfl
          rw [hpa_val, hpb_val] at hp_eq; exact hp_eq
        refine ⟨hba_bb, ?_⟩
        rw [hba_bb] at hw_fn
        have heven : evenFyPerm wa = evenFyPerm wb := by
          funext j
          have hj := congrFun hw_fn j
          cases hbb : bb
          · simpa [hbb] using hj
          · simp only [hbb, ite_true] at hj
            exact (wingPermOf_bij oddWingPerm_inAnchored).1 _ _ hj
        have hwa_lt : wa < A := by
          dsimp [wa]; exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hApos hApos))
        have hwb_lt : wb < A := by
          dsimp [wb]; exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hApos hApos))
        exact evenFyPerm_inj hwa_lt hwb_lt heven
      obtain ⟨hb01, hw01⟩ := hbw_eq x0 x1 hi01 hstate01
      obtain ⟨hb02, hw02⟩ := hbw_eq x0 x2 hi02 hstate02
      -- 3. Centre codes c1, c2 agree via rankBlockEven_inj!
      let c1 := ((x1.val % (2 * A * A)) % (A * A)) % A
      let c2 := ((x2.val % (2 * A * A)) % (A * A)) % A
      let σ1 : Fin 24 → Fin 24 := fun j => evenFyPerm c1 (c0_inv j)
      let σ2 : Fin 24 → Fin 24 := fun j => evenFyPerm c2 (c0_inv j)
      have hc0_inv_bij : (∀ a b, c0_inv a = c0_inv b → a = b) ∧ (∀ b, ∃ a, c0_inv a = b) :=
        ⟨fun a b h => by have := congrArg (evenFyPerm c0) h; rw [hc0_r, hc0_r] at this; exact this,
         fun b => ⟨evenFyPerm c0 b, hc0_l b⟩⟩
      have hblk_of : ∀ (xk : Fin (H * (2 * A * A)))
          (hik : i0 = ⟨xk.val / (2 * A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq xk.isLt (Nat.mul_comm _ _))⟩)
          (hbk : b0 = (((xk.val % (2 * A * A)) / (A * A)) == 1))
          (hstk : act p0 solved = act (Classical.choose (hperm xk)) solved),
          ∀ j : Fin 24, (evenFyPerm (((xk.val % (2 * A * A)) % (A * A)) % A) (c0_inv j)).val / 4 = j.val / 4 := by
        intro xk hik hbk hstk j
        let hpk := Classical.choose_spec (hperm xk)
        let fbase : Fin 24 → Fin 24 := fun m => centPermOf (corners i0) (if b0 then centPermOf oddWingPerm m else m)
        have hfbase_surj : ∀ y, ∃ m, fbase m = y := by
          intro y
          obtain ⟨z, hz⟩ := (centPermOf_bij (h_anc i0)).2 y
          cases hb0_v : b0
          · exact ⟨z, by dsimp [fbase]; rw [hb0_v]; exact hz⟩
          · obtain ⟨m, hm⟩ := (centPermOf_bij oddWingPerm_inAnchored).2 z
            exact ⟨m, by dsimp [fbase]; rw [hb0_v]; simp only [ite_true]; rw [hm, hz]⟩
        obtain ⟨m, hm⟩ := hfbase_surj (c0_inv j)
        have hcol := congrFun hstk (centrePlace m)
        unfold act at hcol
        have hc_p0 : p0.apply (centrePlace m) = centrePlace (centPermOf p0 m) :=
          (centrePlace_mem _ (anchored_preserves_centre hp0.1 (isCentrePlace_centrePlace m))).symm
        have hc_pk : (Classical.choose (hperm xk)).apply (centrePlace m) =
            centrePlace (centPermOf (Classical.choose (hperm xk)) m) :=
          (centrePlace_mem _ (anchored_preserves_centre hpk.1 (isCentrePlace_centrePlace m))).symm
        rw [hc_p0, hc_pk, centrePlace_color, centrePlace_color] at hcol
        have hdiv := congrArg Fin.val hcol
        dsimp at hdiv
        have hp0m := hp0.2.2.2 m
        have hpkm := hpk.2.2.2 m
        rw [← hik, ← hbk] at hpkm
        change centPermOf p0 m = evenFyPerm c0 (fbase m) at hp0m
        change centPermOf (Classical.choose (hperm xk)) m =
          evenFyPerm (((xk.val % (2 * A * A)) % (A * A)) % A) (fbase m) at hpkm
        rw [hp0m, hpkm, hm, hc0_r] at hdiv
        exact hdiv.symm
      have hσ1_inj : ∀ a b, σ1 a = σ1 b → a = b :=
        fun a b h => hc0_inv_bij.1 a b ((evenFyPerm_bij c1).1 _ _ h)
      have hσ2_inj : ∀ a b, σ2 a = σ2 b → a = b :=
        fun a b h => hc0_inv_bij.1 a b ((evenFyPerm_bij c2).1 _ _ h)
      have hc0_inv_par : invPar24 c0_inv = false := by
        have h := invPar24_comp_bij (evenFyPerm c0) c0_inv (evenFyPerm_bij c0).1 hc0_inv_bij.1 hc0_inv_bij.2
        rw [invPar24_ext (g := id) hc0_r, invPar24_id, invPar24_evenFyPerm c0] at h
        cases hci : invPar24 c0_inv <;> rw [hci] at h <;> simp at h ⊢
      have hσ1_par : invPar24 σ1 = false := by
        rw [invPar24_comp_bij _ _ (evenFyPerm_bij c1).1 hc0_inv_bij.1 hc0_inv_bij.2,
            invPar24_evenFyPerm c1, hc0_inv_par]; rfl
      have hσ2_par : invPar24 σ2 = false := by
        rw [invPar24_comp_bij _ _ (evenFyPerm_bij c2).1 hc0_inv_bij.1 hc0_inv_bij.2,
            invPar24_evenFyPerm c2, hc0_inv_par]; rfl
      have hσ_eq := rankBlockEven_inj σ1 σ2 hσ1_inj hσ2_inj
        (hblk_of x1 hi01 hb01 hstate01) (hblk_of x2 hi02 hb02 hstate02)
        hσ1_par hσ2_par hg12
      have hc12 : c1 = c2 := by
        have heven : evenFyPerm c1 = evenFyPerm c2 := by
          funext z
          have h := hσ_eq (evenFyPerm c0 z)
          dsimp [σ1, σ2] at h; rw [hc0_l] at h; exact h
        exact evenFyPerm_inj (Nat.mod_lt _ hApos) (Nat.mod_lt _ hApos) heven
      -- Combine i1 = i2, b1 = b2, w1 = w2, c1 = c2 into x1 = x2!
      have hi12 : x1.val / (2 * A * A) = x2.val / (2 * A * A) := by
        have h := hi01.symm.trans hi02
        exact congrArg Fin.val h
      have hb12_val : (x1.val % (2 * A * A)) / (A * A) = (x2.val % (2 * A * A)) / (A * A) := by
        have hAApos : 0 < A * A := Nat.mul_pos hApos hApos
        have h2AA_eq : 2 * A * A = 2 * (A * A) := Nat.mul_assoc 2 A A
        have h2AApos : 0 < 2 * A * A := by rw [h2AA_eq]; omega
        have h2AA_comm : 2 * A * A = (A * A) * 2 := by rw [h2AA_eq, Nat.mul_comm]
        have h1 : (x1.val % (2 * A * A)) / (A * A) < 2 :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt x1.val h2AApos) h2AA_comm)
        have h2 : (x2.val % (2 * A * A)) / (A * A) < 2 :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt x2.val h2AApos) h2AA_comm)
        have hb12 : b1 = b2 := hb01.symm.trans hb02
        dsimp [b1, b2] at hb12
        have hcases1 : (x1.val % (2 * A * A)) / (A * A) = 0 ∨ (x1.val % (2 * A * A)) / (A * A) = 1 := by
          generalize (x1.val % (2 * A * A)) / (A * A) = q at h1 ⊢; omega
        have hcases2 : (x2.val % (2 * A * A)) / (A * A) = 0 ∨ (x2.val % (2 * A * A)) / (A * A) = 1 := by
          generalize (x2.val % (2 * A * A)) / (A * A) = q at h2 ⊢; omega
        rcases hcases1 with e1 | e1 <;> rcases hcases2 with e2 | e2 <;> simp [e1, e2] at hb12 ⊢
      have hw12 : w1 = w2 := hw01.symm.trans hw02
      have hrem2_eq : (x1.val % (2 * A * A)) % (A * A) = (x2.val % (2 * A * A)) % (A * A) := by
        have d1 := Nat.div_add_mod ((x1.val % (2 * A * A)) % (A * A)) A
        have d2 := Nat.div_add_mod ((x2.val % (2 * A * A)) % (A * A)) A
        change A * w1 + c1 = (x1.val % (2 * A * A)) % (A * A) at d1
        change A * w2 + c2 = (x2.val % (2 * A * A)) % (A * A) at d2
        rw [← d1, ← d2, hw12, hc12]
      have hrem1_eq : x1.val % (2 * A * A) = x2.val % (2 * A * A) := by
        have d1 := Nat.div_add_mod (x1.val % (2 * A * A)) (A * A)
        have d2 := Nat.div_add_mod (x2.val % (2 * A * A)) (A * A)
        rw [← d1, ← d2, hb12_val, hrem2_eq]
      have hx_eq : x1.val = x2.val := by
        have d1 := Nat.div_add_mod x1.val (2 * A * A)
        have d2 := Nat.div_add_mod x2.val (2 * A * A)
        rw [← d1, ← d2, hi12, hrem1_eq]
      exact Fin.ext hx_eq
    · exact ⟨fun _ => ⟨0, by omega⟩, fun x1 _ hf1 _ _ => absurd ⟨x1, hf1⟩ hex⟩
  -- Apply pigeonhole_bounded_fiber
  have hle := pigeonhole_bounded_fiber f hfib
  dsimp only [A] at hle
  omega

/-- Master lower-bound theorem for SSQTM with parity: restricts to even-parity states (`ssqtmPar p = false`),
    so any canonical word of SSQTM cost `≤ 2*k + 1` must have even cost `≤ 2*k`. -/
theorem lower_bound_anchored_ssqtm
    (dEven W H : Nat)
    (corners : Fin H → Perm)
    (h_anc : ∀ i, InAnchored (corners i))
    (h_dist : ∀ i j, (∀ u : Place, isCornerPlace u = true → (corners i).apply u = (corners j).apply u) → i = j)
    (rank : ∀ (cw : CanWord), IsCanonical cw = true → wordCost Metric.SSQTM cw ≤ dEven →
      wordCost Metric.SSQTM cw % 2 = 0 →
      (∃ i : Fin H, ∀ u : Place, isCornerPlace u = true → (evalCanWord cw).apply u = (corners i).apply u) →
      Fin W)
    (hrank_inj : ∀ cw1 h1 hc1 hp1 hi1 cw2 h2 hc2 hp2 hi2,
      rank cw1 h1 hc1 hp1 hi1 = rank cw2 h2 hc2 hp2 hi2 → cw1 = cw2)
    (hEven : dEven % 2 = 0)
    (hW : W * (12 * 24 ^ 5) < H * ((fact 24 / 2) * (fact 24 / 2))) :
    ∃ s : CubeState, Reachable s ∧ ¬ SolvableIn Metric.SSQTM (dEven + 1) s := by
  classical
  let A := fact 24 / 2
  have hApos : 0 < A := by decide +kernel
  have hperm : ∀ (x : Fin (H * (A * A))),
      ∃ p : Perm, InAnchored p ∧ ssqtmPar p = false ∧
        (let idx := x.val
         let i : Fin H := ⟨idx / (A * A), by
           have := x.isLt; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
         let b : Bool := ssqtmPar (corners i)
         let rem := idx % (A * A)
         let w : Nat := rem / A
         let c : Nat := rem % A
         (∀ u : Place, isCornerPlace u = true → p.apply u = (corners i).apply u) ∧
         (∀ j : Fin 24, wingPermOf p j =
           wingPermOf (corners i) (if b then wingPermOf oddWingPerm (evenFyPerm w j) else evenFyPerm w j)) ∧
         (∀ j : Fin 24, centPermOf p j =
           evenFyPerm c (centPermOf (corners i) (if b then centPermOf oddWingPerm j else j)))) := by
    intro x
    let idx := x.val
    let i : Fin H := ⟨idx / (A * A), by
      have := x.isLt; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
    let b : Bool := ssqtmPar (corners i)
    let rem := idx % (A * A)
    let w : Nat := rem / A
    let c : Nat := rem % A
    obtain ⟨pc, hpc_anc, hpc_cor, hpc_wing, hpc_cent⟩ := realize_cent_A24 (evenFyPerm_inA24Gen c)
    obtain ⟨pw, hpw_anc, hpw_cor, hpw_cent, hpw_wing⟩ := realize_wing_A24 (evenFyPerm_inA24Gen w)
    let q : Perm := if b then oddWingPerm.comp pw else pw
    have hq_anc : InAnchored q := by
      dsimp [q]; split
      · exact inAnchored_comp oddWingPerm_inAnchored hpw_anc
      · exact hpw_anc
    let p : Perm := pc.comp ((corners i).comp q)
    have hpc_par : ssqtmPar pc = false := by
      unfold ssqtmPar
      have hw : wingPermOf pc = id := funext fun j => by unfold wingPermOf; rw [hpc_wing j, wingIdxOf_wingRep]; rfl
      have hc : cornerPermOf pc = id := funext fun j => by
        unfold cornerPermOf; rw [hpc_cor _ (isCornerPlace_cornerPlace j), cornerIdxOf_cornerPlace]; rfl
      rw [hw, hc, invPar24_id]; rfl
    have hpw_par : ssqtmPar pw = false := by
      unfold ssqtmPar
      have hw : wingPermOf pw = evenFyPerm w := funext fun j => by unfold wingPermOf; rw [hpw_wing j, wingIdxOf_wingRep]
      have hc : cornerPermOf pw = id := funext fun j => by
        unfold cornerPermOf; rw [hpw_cor _ (isCornerPlace_cornerPlace j), cornerIdxOf_cornerPlace]; rfl
      rw [hw, hc, invPar24_evenFyPerm w, invPar24_id]; rfl
    have hodd_par : ssqtmPar oddWingPerm = true := by decide +kernel
    have hq_par : ssqtmPar q = b := by
      dsimp [q]; cases hb : b
      · simpa using hpw_par
      · simp only [ite_true]; rw [ssqtmPar_comp oddWingPerm_inAnchored hpw_anc, hodd_par, hpw_par]; rfl
    have hp_par : ssqtmPar p = false := by
      dsimp [p]
      rw [ssqtmPar_comp hpc_anc (inAnchored_comp (h_anc i) hq_anc), hpc_par]
      rw [ssqtmPar_comp (h_anc i) hq_anc, hq_par]
      dsimp [b]; cases ssqtmPar (corners i) <;> rfl
    refine ⟨p, inAnchored_comp hpc_anc (inAnchored_comp (h_anc i) hq_anc), hp_par, ?_, ?_, ?_⟩
    · intro u hu
      dsimp [p]; rw [Perm.apply_comp, Perm.apply_comp]
      have hqu : q.apply u = u := by
        dsimp [q]; split
        · rw [Perm.apply_comp, hpw_cor u hu, oddWingPerm_fixes_corners u hu]
        · exact hpw_cor u hu
      rw [hqu]; exact hpc_cor _ (anchored_preserves_corner (h_anc i) hu)
    · intro j
      dsimp [p]
      rw [wingPermOf_comp (inAnchored_comp (h_anc i) hq_anc), wingPermOf_comp hq_anc]
      have hpc_w : ∀ k, wingPermOf pc k = k := fun k => by unfold wingPermOf; rw [hpc_wing k, wingIdxOf_wingRep]
      rw [hpc_w]; dsimp [q]; split
      · rw [wingPermOf_comp hpw_anc]
        have hpw_w : wingPermOf pw j = evenFyPerm w j := by unfold wingPermOf; rw [hpw_wing j, wingIdxOf_wingRep]
        rw [hpw_w]
      · have hpw_w : wingPermOf pw j = evenFyPerm w j := by unfold wingPermOf; rw [hpw_wing j, wingIdxOf_wingRep]
        rw [hpw_w]
    · intro j
      dsimp [p]
      rw [centPermOf_comp (inAnchored_comp (h_anc i) hq_anc), centPermOf_comp hq_anc]
      have hpc_c : ∀ k, centPermOf pc k = evenFyPerm c k := fun k => by unfold centPermOf; rw [hpc_cent k, centIdxOf_centrePlace]
      rw [hpc_c]; dsimp [q]; split
      · rw [centPermOf_comp hpw_anc]
        have hpw_c : centPermOf pw j = j := by unfold centPermOf; rw [hpw_cent j, centIdxOf_centrePlace]
        rw [hpw_c]
      · have hpw_c : centPermOf pw j = j := by unfold centPermOf; rw [hpw_cent j, centIdxOf_centrePlace]
        rw [hpw_c]
  apply Classical.byContradiction; intro hno
  have hall : ∀ x : Fin (H * (A * A)),
      SolvableIn Metric.SSQTM (dEven + 1) (act (Classical.choose (hperm x)) solved) := by
    intro x
    apply Classical.byContradiction; intro hns
    exact hno ⟨act (Classical.choose (hperm x)) solved,
      inAnchored_reachable (Classical.choose_spec (hperm x)).1, hns⟩
  have hcw : ∀ x : Fin (H * (A * A)),
      ∃ cw : CanWord, IsCanonical cw = true ∧ wordCost Metric.SSQTM cw ≤ dEven ∧
        wordCost Metric.SSQTM cw % 2 = 0 ∧
        act (evalCanWord cw) solved = act (Classical.choose (hperm x)) solved := by
    intro x
    obtain ⟨cw, hcan, hcost, hact⟩ :=
      canonical_of_solvable_anchored (Classical.choose_spec (hperm x)).1 (hall x)
    have hpx := Classical.choose_spec (hperm x)
    have hpar_eq : ssqtmPar (evalCanWord cw) = ssqtmPar (Classical.choose (hperm x)) := by
      unfold ssqtmPar
      have hw : wingPermOf (evalCanWord cw) = wingPermOf (Classical.choose (hperm x)) := funext fun j =>
        congrArg wingIdxOf (anchored_color_eq_corners_wings (evalCanWord_inAnchored cw) hpx.1 hact.symm (wingRep j) (Or.inr (isWingRep_wingRep j)))
      have hc : cornerPermOf (evalCanWord cw) = cornerPermOf (Classical.choose (hperm x)) := funext fun j =>
        congrArg cornerIdxOf (anchored_color_eq_corners_wings (evalCanWord_inAnchored cw) hpx.1 hact.symm (cornerPlace j) (Or.inl (isCornerPlace_cornerPlace j)))
      rw [hw, hc]; rfl
    rw [ssqtmPar_evalCanWord cw, hpx.2.1] at hpar_eq
    have hmod0 : wordCost Metric.SSQTM cw % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (wordCost Metric.SSQTM cw) with h0 | h1
      · exact h0
      · rw [h1] at hpar_eq; contradiction
    exact ⟨cw, hcan, by omega, hmod0, hact.symm⟩
  let f : Fin (H * (A * A)) → Fin W := fun x =>
    let cw := Classical.choose (hcw x)
    let hspec := Classical.choose_spec (hcw x)
    let hpx := Classical.choose_spec (hperm x)
    have hcor : ∃ i : Fin H, ∀ u : Place, isCornerPlace u = true → (evalCanWord cw).apply u = (corners i).apply u := by
      refine ⟨⟨x.val / (A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x.isLt (Nat.mul_comm _ _))⟩, ?_⟩
      intro u hu
      have heq := anchored_color_eq_corners_wings (evalCanWord_inAnchored cw) hpx.1 hspec.2.2.2 u (Or.inl hu)
      rw [heq]; exact hpx.2.2.1 u hu
    rank cw hspec.1 hspec.2.1 hspec.2.2.1 hcor
  have hfib : ∀ y : Fin W, ∃ g : Fin (H * (A * A)) → Fin (12 * 24 ^ 5),
      ∀ x1 x2, f x1 = y → f x2 = y → g x1 = g x2 → x1 = x2 := by
    intro y
    by_cases hex : ∃ x0 : Fin (H * (A * A)), f x0 = y
    · obtain ⟨x0, hx0⟩ := hex
      let c0 := (x0.val % (A * A)) % A
      obtain ⟨c0_inv, _, hc0_l, hc0_r⟩ := inA24Gen_inv (evenFyPerm_inA24Gen c0)
      let g : Fin (H * (A * A)) → Fin (12 * 24 ^ 5) := fun x =>
        let c := (x.val % (A * A)) % A
        rankBlockEven (fun j => evenFyPerm c (c0_inv j))
      refine ⟨g, fun x1 x2 hf1 hf2 hg12 => ?_⟩
      have hcw_eq : Classical.choose (hcw x1) = Classical.choose (hcw x2) :=
        hrank_inj _ _ _ _ _ _ _ _ _ _ (hf1.trans hf2.symm)
      have hcw_01 : Classical.choose (hcw x0) = Classical.choose (hcw x1) :=
        hrank_inj _ _ _ _ _ _ _ _ _ _ (hx0.trans hf1.symm)
      have hstate12 : act (Classical.choose (hperm x1)) solved = act (Classical.choose (hperm x2)) solved := by
        have s1 := (Classical.choose_spec (hcw x1)).2.2.2
        have s2 := (Classical.choose_spec (hcw x2)).2.2.2
        rw [← s1, hcw_eq, s2]
      have hstate01 : act (Classical.choose (hperm x0)) solved = act (Classical.choose (hperm x1)) solved := by
        have s0 := (Classical.choose_spec (hcw x0)).2.2.2
        have s1 := (Classical.choose_spec (hcw x1)).2.2.2
        rw [← s0, hcw_01, s1]
      have hstate02 : act (Classical.choose (hperm x0)) solved = act (Classical.choose (hperm x2)) solved :=
        hstate01.trans hstate12
      let p0 := Classical.choose (hperm x0); let hp0 := Classical.choose_spec (hperm x0)
      let p1 := Classical.choose (hperm x1); let hp1 := Classical.choose_spec (hperm x1)
      let p2 := Classical.choose (hperm x2); let hp2 := Classical.choose_spec (hperm x2)
      let i0 : Fin H := ⟨x0.val / (A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x0.isLt (Nat.mul_comm _ _))⟩
      let i1 : Fin H := ⟨x1.val / (A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x1.isLt (Nat.mul_comm _ _))⟩
      let i2 : Fin H := ⟨x2.val / (A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq x2.isLt (Nat.mul_comm _ _))⟩
      have hi01 : i0 = i1 := h_dist i0 i1 fun u hu => by
        rw [← hp0.2.2.1 u hu, ← hp1.2.2.1 u hu]
        exact anchored_color_eq_corners_wings hp0.1 hp1.1 hstate01 u (Or.inl hu)
      have hi02 : i0 = i2 := h_dist i0 i2 fun u hu => by
        rw [← hp0.2.2.1 u hu, ← hp2.2.2.1 u hu]
        exact anchored_color_eq_corners_wings hp0.1 hp2.1 hstate02 u (Or.inl hu)
      have hw12 : (x1.val % (A * A)) / A = (x2.val % (A * A)) / A := by
        have hi12 : i1 = i2 := hi01.symm.trans hi02
        have heven : evenFyPerm ((x1.val % (A * A)) / A) = evenFyPerm ((x2.val % (A * A)) / A) := by
          funext j
          have h1 := hp1.2.2.2.1 j
          have h2 := hp2.2.2.2.1 j
          change wingPermOf p1 j = wingPermOf (corners i1) (if ssqtmPar (corners i1) then wingPermOf oddWingPerm (evenFyPerm ((x1.val % (A * A)) / A) j) else evenFyPerm ((x1.val % (A * A)) / A) j) at h1
          change wingPermOf p2 j = wingPermOf (corners i2) (if ssqtmPar (corners i2) then wingPermOf oddWingPerm (evenFyPerm ((x2.val % (A * A)) / A) j) else evenFyPerm ((x2.val % (A * A)) / A) j) at h2
          rw [← hi12] at h2
          have hweq : wingPermOf p1 j = wingPermOf p2 j := by
            unfold wingPermOf
            rw [anchored_color_eq_corners_wings hp1.1 hp2.1 hstate12 (wingRep j) (Or.inr (isWingRep_wingRep j))]
          rw [h1, h2] at hweq
          have h3 := (wingPermOf_bij (h_anc i1)).1 _ _ hweq
          cases hb : ssqtmPar (corners i1)
          · simpa [hb] using h3
          · simp only [hb, ite_true] at h3
            exact (wingPermOf_bij oddWingPerm_inAnchored).1 _ _ h3
        exact evenFyPerm_inj
          (Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hApos hApos)))
          (Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hApos hApos))) heven
      let c1 := (x1.val % (A * A)) % A
      let c2 := (x2.val % (A * A)) % A
      let σ1 : Fin 24 → Fin 24 := fun j => evenFyPerm c1 (c0_inv j)
      let σ2 : Fin 24 → Fin 24 := fun j => evenFyPerm c2 (c0_inv j)
      have hc0_inv_bij : (∀ a b, c0_inv a = c0_inv b → a = b) ∧ (∀ b, ∃ a, c0_inv a = b) :=
        ⟨fun a b h => by have := congrArg (evenFyPerm c0) h; rw [hc0_r, hc0_r] at this; exact this,
         fun b => ⟨evenFyPerm c0 b, hc0_l b⟩⟩
      have hblk_of : ∀ (xk : Fin (H * (A * A)))
          (hik : i0 = ⟨xk.val / (A * A), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq xk.isLt (Nat.mul_comm _ _))⟩)
          (hstk : act p0 solved = act (Classical.choose (hperm xk)) solved),
          ∀ j : Fin 24, (evenFyPerm ((xk.val % (A * A)) % A) (c0_inv j)).val / 4 = j.val / 4 := by
        intro xk hik hstk j
        let hpk := Classical.choose_spec (hperm xk)
        let b0 := ssqtmPar (corners i0)
        let fbase : Fin 24 → Fin 24 := fun m => centPermOf (corners i0) (if b0 then centPermOf oddWingPerm m else m)
        have hfbase_surj : ∀ y, ∃ m, fbase m = y := by
          intro y
          obtain ⟨z, hz⟩ := (centPermOf_bij (h_anc i0)).2 y
          cases hb0_v : b0
          · exact ⟨z, by dsimp [fbase]; rw [hb0_v]; exact hz⟩
          · obtain ⟨m, hm⟩ := (centPermOf_bij oddWingPerm_inAnchored).2 z
            exact ⟨m, by dsimp [fbase]; rw [hb0_v]; simp only [ite_true]; rw [hm, hz]⟩
        obtain ⟨m, hm⟩ := hfbase_surj (c0_inv j)
        have hcol := congrFun hstk (centrePlace m)
        unfold act at hcol
        have hc_p0 : p0.apply (centrePlace m) = centrePlace (centPermOf p0 m) :=
          (centrePlace_mem _ (anchored_preserves_centre hp0.1 (isCentrePlace_centrePlace m))).symm
        have hc_pk : (Classical.choose (hperm xk)).apply (centrePlace m) =
            centrePlace (centPermOf (Classical.choose (hperm xk)) m) :=
          (centrePlace_mem _ (anchored_preserves_centre hpk.1 (isCentrePlace_centrePlace m))).symm
        rw [hc_p0, hc_pk, centrePlace_color, centrePlace_color] at hcol
        have hdiv := congrArg Fin.val hcol; dsimp at hdiv
        have hp0m := hp0.2.2.2.2 m
        have hpkm := hpk.2.2.2.2 m
        rw [← hik] at hpkm
        change centPermOf p0 m = evenFyPerm c0 (fbase m) at hp0m
        change centPermOf (Classical.choose (hperm xk)) m =
          evenFyPerm ((xk.val % (A * A)) % A) (fbase m) at hpkm
        rw [hp0m, hpkm, hm, hc0_r] at hdiv
        exact hdiv.symm
      have hc0_inv_par : invPar24 c0_inv = false := by
        have h := invPar24_comp_bij (evenFyPerm c0) c0_inv (evenFyPerm_bij c0).1 hc0_inv_bij.1 hc0_inv_bij.2
        rw [invPar24_ext (g := id) hc0_r, invPar24_id, invPar24_evenFyPerm c0] at h
        cases hci : invPar24 c0_inv <;> rw [hci] at h <;> simp at h ⊢
      have hσ_eq := rankBlockEven_inj σ1 σ2
        (fun a b h => hc0_inv_bij.1 a b ((evenFyPerm_bij c1).1 _ _ h))
        (fun a b h => hc0_inv_bij.1 a b ((evenFyPerm_bij c2).1 _ _ h))
        (hblk_of x1 hi01 hstate01) (hblk_of x2 hi02 hstate02)
        (by rw [invPar24_comp_bij _ _ (evenFyPerm_bij c1).1 hc0_inv_bij.1 hc0_inv_bij.2, invPar24_evenFyPerm c1, hc0_inv_par]; rfl)
        (by rw [invPar24_comp_bij _ _ (evenFyPerm_bij c2).1 hc0_inv_bij.1 hc0_inv_bij.2, invPar24_evenFyPerm c2, hc0_inv_par]; rfl)
        hg12
      have hc12 : c1 = c2 := by
        have heven : evenFyPerm c1 = evenFyPerm c2 := funext fun z => by
          have h := hσ_eq (evenFyPerm c0 z); dsimp [σ1, σ2] at h; rw [hc0_l] at h; exact h
        exact evenFyPerm_inj (Nat.mod_lt _ hApos) (Nat.mod_lt _ hApos) heven
      have hi12 : x1.val / (A * A) = x2.val / (A * A) := congrArg Fin.val (hi01.symm.trans hi02)
      have hrem_eq : x1.val % (A * A) = x2.val % (A * A) := by
        have d1 := Nat.div_add_mod (x1.val % (A * A)) A
        have d2 := Nat.div_add_mod (x2.val % (A * A)) A
        change A * ((x1.val % (A * A)) / A) + c1 = x1.val % (A * A) at d1
        change A * ((x2.val % (A * A)) / A) + c2 = x2.val % (A * A) at d2
        rw [← d1, ← d2, hw12, hc12]
      have hx_eq : x1.val = x2.val := by
        have d1 := Nat.div_add_mod x1.val (A * A)
        have d2 := Nat.div_add_mod x2.val (A * A)
        rw [← d1, ← d2, hi12, hrem_eq]
      exact Fin.ext hx_eq
    · exact ⟨fun _ => ⟨0, by omega⟩, fun x1 _ hf1 _ _ => absurd ⟨x1, hf1⟩ hex⟩
  have hle := pigeonhole_bounded_fiber f hfib
  dsimp only [A] at hle
  omega

end Rubik4x4

