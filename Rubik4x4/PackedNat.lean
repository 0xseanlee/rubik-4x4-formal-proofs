import Rubik4x4.LowerBound

/-!
# Packed-`Nat` Slot Algebra and Generic Quotient-DP Canonical-Word Ranking

Provides:
1. Overflow-free packed-`Nat` slot arithmetic (`getSlot`, `packOf`, `specMask`) with exact
   soundness theorems for addition, scalar multiplication, masked bit-extraction, and
   slot-aligned shifts.
2. Generic quotient-DP canonical-word ranking (`dpEnd`, `dpAvail`, `dpTotal`, `dpEvenTotal`)
   producing exact injections into `Fin (dpTotal M d q)` and `Fin (dpEvenTotal d q)` for
   any finite corner quotient `(Q, q0, proj, stepQ, invStepQ)`.
-/

namespace Rubik4x4

/-! ### 1. Packed-`Nat` Slot Algebra -/

def getSlot (W x i : Nat) : Nat :=
  (x >>> (i * W)) &&& ((1 <<< W) - 1)

theorem getSlot_eq (W x i : Nat) : getSlot W x i = (x / 2 ^ (i * W)) % 2 ^ W := by
  unfold getSlot
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

theorem getSlot_lt (W x i : Nat) : getSlot W x i < 2 ^ W := by
  rw [getSlot_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos W)

theorem getSlot_zero (W i : Nat) : getSlot W 0 i = 0 := by
  rw [getSlot_eq, Nat.zero_div, Nat.zero_mod]

theorem getSlot_eq_zero_of_lt {W S x i : Nat} (hx : x < 2 ^ (S * W)) (hi : S ≤ i) :
    getSlot W x i = 0 := by
  rw [getSlot_eq]
  have hle : 2 ^ (S * W) ≤ 2 ^ (i * W) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right W hi)
  have hlt : x < 2 ^ (i * W) := Nat.lt_of_lt_of_le hx hle
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

def packOf (W : Nat) : (S : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | S + 1, f => packOf W S f + f S * 2 ^ (S * W)

theorem packOf_lt (W : Nat) : ∀ (S : Nat) (f : Nat → Nat),
    (∀ i, i < S → f i < 2 ^ W) → packOf W S f < 2 ^ (S * W)
  | 0, _, _ => by simp [packOf]
  | S + 1, f, hf => by
    unfold packOf
    have hprev := packOf_lt W S f (fun i hi => hf i (by omega))
    have hcur := hf S (by omega)
    have hpow : 2 ^ ((S + 1) * W) = 2 ^ W * 2 ^ (S * W) := by
      rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
    rw [hpow]
    have h1 : packOf W S f + f S * 2 ^ (S * W) < (f S + 1) * 2 ^ (S * W) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact Nat.add_lt_add_left hprev _
    have h2 : (f S + 1) * 2 ^ (S * W) ≤ 2 ^ W * 2 ^ (S * W) :=
      Nat.mul_le_mul_right _ hcur
    exact Nat.lt_of_lt_of_le h1 h2

theorem getSlot_packOf (W : Nat) : ∀ (S : Nat) (f : Nat → Nat),
    (∀ i, i < S → f i < 2 ^ W) → ∀ i, getSlot W (packOf W S f) i = if i < S then f i else 0
  | 0, f, _, i => by
    simp [packOf, getSlot_zero]
  | S + 1, f, hf, i => by
    have hprev_lt : packOf W S f < 2 ^ (S * W) := packOf_lt W S f (fun j hj => hf j (by omega))
    by_cases hi : i < S
    · have hlt : i < S + 1 := by omega
      simp only [hlt, ↓reduceIte]
      have hdiff : S * W = (S - i) * W + i * W := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hi)]
      have hdiv : packOf W (S + 1) f / 2 ^ (i * W) =
          packOf W S f / 2 ^ (i * W) + f S * 2 ^ ((S - i) * W) := by
        change (packOf W S f + f S * 2 ^ (S * W)) / 2 ^ (i * W) = _
        rw [hdiff, Nat.pow_add, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      rw [getSlot_eq, hdiv]
      have hpowW : 2 ^ W ∣ 2 ^ ((S - i) * W) := by
        cases hsi : S - i with
        | zero => omega
        | succ k =>
          rw [Nat.succ_mul, Nat.pow_add]
          exact Nat.dvd_mul_left _ _
      obtain ⟨q, hq⟩ := hpowW
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm (f S) (2 ^ W), Nat.mul_assoc, Nat.add_mul_mod_self_left]
      have hih := getSlot_packOf W S f (fun j hj => hf j (by omega)) i
      rw [getSlot_eq] at hih
      simpa [hi] using hih
    · by_cases heq : i = S
      · subst heq
        simp only [Nat.lt_succ_self, ↓reduceIte]
        rw [getSlot_eq]
        change (packOf W i f + f i * 2 ^ (i * W)) / 2 ^ (i * W) % 2 ^ W = f i
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hprev_lt, Nat.zero_add]
        exact Nat.mod_eq_of_lt (hf i (Nat.lt_succ_self i))
      · have hge : S + 1 ≤ i := by omega
        have hnot : ¬ i < S + 1 := by omega
        simp only [hnot, ↓reduceIte]
        exact getSlot_eq_zero_of_lt (packOf_lt W (S + 1) f hf) hge

theorem packOf_getSlot (W : Nat) : ∀ (S x : Nat),
    x < 2 ^ (S * W) → packOf W S (getSlot W x) = x
  | 0, x, hx => by
    simp only [Nat.zero_mul, Nat.pow_zero] at hx
    simp only [packOf]; omega
  | S + 1, x, hx => by
    change packOf W S (getSlot W x) + getSlot W x S * 2 ^ (S * W) = x
    have hpow : 2 ^ ((S + 1) * W) = 2 ^ W * 2 ^ (S * W) := by
      rw [Nat.succ_mul, Nat.pow_add, Nat.mul_comm]
    have hdiv_lt : x / 2 ^ (S * W) < 2 ^ W := by
      rw [hpow, Nat.mul_comm] at hx
      exact Nat.div_lt_of_lt_mul hx
    have hmod_lt : x % 2 ^ (S * W) < 2 ^ (S * W) := Nat.mod_lt x (Nat.two_pow_pos _)
    have hgs_eq : ∀ i, i < S → getSlot W x i = getSlot W (x % 2 ^ (S * W)) i := by
      intro i hi
      rw [getSlot_eq, getSlot_eq]
      have hdiff : S * W = (S - i) * W + i * W := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hi)]
      have hdecomp : x = x % 2 ^ (S * W) + (x / 2 ^ (S * W)) * 2 ^ (S * W) := by
        have h := (Nat.mod_add_div x (2 ^ (S * W))).symm
        rwa [Nat.mul_comm (2 ^ (S * W)) (x / 2 ^ (S * W))] at h
      conv => lhs; rw [hdecomp]
      rw [hdiff, Nat.pow_add, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      have hpowW : 2 ^ W ∣ 2 ^ ((S - i) * W) := by
        cases hsi : S - i with
        | zero => omega
        | succ k =>
          rw [Nat.succ_mul, Nat.pow_add]
          exact Nat.dvd_mul_left _ _
      obtain ⟨q, hq⟩ := hpowW
      have hmul : x / (2 ^ ((S - i) * W) * 2 ^ (i * W)) * 2 ^ ((S - i) * W) = 2 ^ W * (x / (2 ^ ((S - i) * W) * 2 ^ (i * W)) * q) := by
        rw [hq]; ac_rfl
      rw [hmul, Nat.add_mul_mod_self_left]
    have hpack_eq : packOf W S (getSlot W x) = packOf W S (getSlot W (x % 2 ^ (S * W))) := by
      have haux : ∀ k, k ≤ S → packOf W k (getSlot W x) = packOf W k (getSlot W (x % 2 ^ (S * W))) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ m ih =>
          unfold packOf
          rw [ih (by omega), hgs_eq m (by omega)]
      exact haux S (Nat.le_refl S)
    rw [hpack_eq, packOf_getSlot W S (x % 2 ^ (S * W)) hmod_lt, getSlot_eq, Nat.mod_eq_of_lt hdiv_lt]
    rw [Nat.mul_comm (x / 2 ^ (S * W)) (2 ^ (S * W)), Nat.mod_add_div]

theorem packOf_add (W : Nat) : ∀ (S : Nat) (f g : Nat → Nat),
    packOf W S f + packOf W S g = packOf W S (fun i => f i + g i)
  | 0, _, _ => rfl
  | S + 1, f, g => by
    unfold packOf
    rw [← packOf_add W S f g, Nat.add_mul]
    omega

theorem packOf_mul_left (W k : Nat) : ∀ (S : Nat) (f : Nat → Nat),
    k * packOf W S f = packOf W S (fun i => k * f i)
  | 0, _ => by simp [packOf]
  | S + 1, f => by
    unfold packOf
    rw [Nat.mul_add, packOf_mul_left W k S f, Nat.mul_assoc]

theorem packOf_mul_right (W k : Nat) (S : Nat) (f : Nat → Nat) :
    packOf W S f * k = packOf W S (fun i => f i * k) := by
  rw [Nat.mul_comm, packOf_mul_left]
  have haux : ∀ m, packOf W m (fun i => k * f i) = packOf W m (fun i => f i * k) := by
    intro m; induction m with
    | zero => rfl
    | succ r ih => unfold packOf; dsimp only; rw [ih, Nat.mul_comm k (f r)]
  exact haux S

theorem slots_add {W S x y : Nat} (hx : x < 2 ^ (S * W)) (hy : y < 2 ^ (S * W))
    (hsum : ∀ i, i < S → getSlot W x i + getSlot W y i < 2 ^ W) :
    (x + y < 2 ^ (S * W)) ∧ ∀ i, i < S → getSlot W (x + y) i = getSlot W x i + getSlot W y i := by
  have heq : x + y = packOf W S (fun i => getSlot W x i + getSlot W y i) := by
    conv => lhs; rw [← packOf_getSlot W S x hx, ← packOf_getSlot W S y hy]
    exact packOf_add W S _ _
  refine ⟨by rw [heq]; exact packOf_lt W S _ hsum, fun i hi => ?_⟩
  rw [heq, getSlot_packOf W S _ hsum i, ite_eq_left_iff.2 (fun h => absurd hi h)]

theorem slots_mul_left {W S k x : Nat} (hx : x < 2 ^ (S * W))
    (hmul : ∀ i, i < S → k * getSlot W x i < 2 ^ W) :
    (k * x < 2 ^ (S * W)) ∧ ∀ i, i < S → getSlot W (k * x) i = k * getSlot W x i := by
  have heq : k * x = packOf W S (fun i => k * getSlot W x i) := by
    conv => lhs; rw [← packOf_getSlot W S x hx]
    exact packOf_mul_left W k S _
  refine ⟨by rw [heq]; exact packOf_lt W S _ hmul, fun i hi => ?_⟩
  rw [heq, getSlot_packOf W S _ hmul i, ite_eq_left_iff.2 (fun h => absurd hi h)]

theorem slots_mul_right {W S k x : Nat} (hx : x < 2 ^ (S * W))
    (hmul : ∀ i, i < S → getSlot W x i * k < 2 ^ W) :
    (x * k < 2 ^ (S * W)) ∧ ∀ i, i < S → getSlot W (x * k) i = getSlot W x i * k := by
  have hmul' : ∀ i, i < S → k * getSlot W x i < 2 ^ W := fun i hi => by
    rw [Nat.mul_comm]; exact hmul i hi
  obtain ⟨hlt, hgs⟩ := slots_mul_left hx hmul'
  exact ⟨by rwa [Nat.mul_comm], fun i hi => by rw [Nat.mul_comm, hgs i hi, Nat.mul_comm]⟩

/-- Specification mask selecting all slots `i < S` where `p i = true`. -/
def specMask (W S : Nat) (p : Nat → Bool) : Nat :=
  packOf W S (fun i => if p i then 2 ^ W - 1 else 0)

theorem testBit_packOf_slot {W S : Nat} {f : Nat → Nat} (hf : ∀ i, i < S → f i < 2 ^ W)
    (hW : 0 < W) (b : Nat) :
    (packOf W S f).testBit b = (if b / W < S then (f (b / W)).testBit (b % W) else false) := by
  have hgs := getSlot_packOf W S f hf (b / W)
  rw [getSlot_eq] at hgs
  have hb : b = b % W + (b / W) * W := by
    have := Nat.div_add_mod b W
    rw [Nat.mul_comm] at this
    omega
  have h1 : (packOf W S f).testBit b = ((packOf W S f / 2 ^ ((b / W) * W)) % 2 ^ W).testBit (b % W) := by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    have hlt : b % W < W := Nat.mod_lt b hW
    simp [hlt, ← hb]
  rw [h1, hgs]
  split
  · rfl
  · simp

theorem slots_and_specMask {W S x : Nat} (hW : 0 < W) (p : Nat → Bool) :
    (x &&& specMask W S p < 2 ^ (S * W)) ∧
    ∀ i, getSlot W (x &&& specMask W S p) i = if i < S ∧ p i = true then getSlot W x i else 0 := by
  have hmf : ∀ i, i < S → (if p i then 2 ^ W - 1 else 0) < 2 ^ W := by
    intro i _; split
    · have := Nat.two_pow_pos W; omega
    · exact Nat.two_pow_pos W
  have hxf : ∀ i, i < S → (if p i then getSlot W x i else 0) < 2 ^ W := by
    intro i _; split
    · exact getSlot_lt W x i
    · exact Nat.two_pow_pos W
  have heq : x &&& specMask W S p = packOf W S (fun i => if p i then getSlot W x i else 0) := by
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_and, specMask, testBit_packOf_slot hmf hW b, testBit_packOf_slot hxf hW b]
    by_cases hlt : b / W < S
    · simp only [hlt, ↓reduceIte]
      cases hp : p (b / W)
      · simp
      · simp only [↓reduceIte, Nat.testBit_two_pow_sub_one]
        have hmod : b % W < W := Nat.mod_lt b hW
        simp only [hmod, decide_true, Bool.and_true]
        rw [getSlot_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
        simp only [hmod, decide_true, Bool.true_and]
        have hb : b % W + (b / W) * W = b := by
          have := Nat.div_add_mod b W; rw [Nat.mul_comm] at this; omega
        rw [hb]
    · simp [hlt]
  refine ⟨by rw [heq]; exact packOf_lt W S _ hxf, fun i => ?_⟩
  rw [heq, getSlot_packOf W S _ hxf i]
  by_cases hi : i < S
  · cases hp : p i <;> simp [hi]
  · simp [hi]

theorem getSlot_shl {W x d j : Nat} :
    getSlot W (x <<< (d * W)) j = if d ≤ j then getSlot W x (j - d) else 0 := by
  rw [getSlot_eq, Nat.shiftLeft_eq]
  by_cases hle : d ≤ j
  · simp only [hle, ↓reduceIte, getSlot_eq]
    have hpow : j * W = d * W + (j - d) * W := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hle]
    rw [hpow, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  · simp only [hle, ↓reduceIte]
    have hlt : j < d := by omega
    have hpow : d * W = j * W + (d - j) * W := by
      rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
    rw [hpow, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm x (2 ^ (j * W)), Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    have hpowW : 2 ^ W ∣ 2 ^ ((d - j) * W) := by
      cases hdj : d - j with
      | zero => omega
      | succ k => rw [Nat.succ_mul, Nat.pow_add]; exact Nat.dvd_mul_left _ _
    obtain ⟨q, hq⟩ := hpowW
    rw [hq, ← Nat.mul_assoc, Nat.mul_comm x (2 ^ W), Nat.mul_assoc, Nat.mul_mod_right]

theorem getSlot_shr {W x d j : Nat} :
    getSlot W (x >>> (d * W)) j = getSlot W x (j + d) := by
  rw [getSlot_eq, getSlot_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, ← Nat.add_mul, Nat.add_comm d j]

theorem shl_and_specMask_lt {W S x d : Nat} (hW : 0 < W) (p : Nat → Bool)
    (hp : ∀ i, i < S → p i = true → i + d < S) :
    ((x &&& specMask W S p) <<< (d * W)) < 2 ^ (S * W) := by
  have h1 := (slots_and_specMask (S := S) (x := x) hW p).1
  have h2 := (slots_and_specMask (S := S) (x := x) hW p).2
  have hlt_sub : x &&& specMask W S p < 2 ^ ((S - d) * W) := by
    by_cases hd : d ≤ S
    · have heq : x &&& specMask W S p = packOf W (S - d) (getSlot W (x &&& specMask W S p)) := by
        have hfull := (packOf_getSlot W S (x &&& specMask W S p) h1).symm
        rw [hfull]
        have hzero : ∀ k, S - d ≤ k → k ≤ S → packOf W k (getSlot W (x &&& specMask W S p)) =
            packOf W (S - d) (getSlot W (x &&& specMask W S p)) := by
          intro k hlo hhi
          induction k with
          | zero =>
            have : S - d = 0 := by omega
            rw [this]
          | succ m ih =>
            by_cases hm : S - d ≤ m
            · change packOf W m (getSlot W (x &&& specMask W S p)) + getSlot W (x &&& specMask W S p) m * 2 ^ (m * W) = _
              have hpm : p m = false := by
                cases hpm' : p m
                · rfl
                · exfalso; have := hp m (by omega) hpm'; omega
              rw [h2 m, hpm]; simp [ih hm (by omega)]
            · have : m + 1 = S - d := by omega
              rw [this]
        rw [← hfull]; exact hfull.trans (hzero S (Nat.sub_le S d) (Nat.le_refl S))
      rw [heq]
      exact packOf_lt W (S - d) _ (fun i _ => getSlot_lt W _ i)
    · have hzero : x &&& specMask W S p = 0 := by
        rw [← packOf_getSlot W S (x &&& specMask W S p) h1]
        have haux : ∀ k, k ≤ S → packOf W k (getSlot W (x &&& specMask W S p)) = 0 := by
          intro k hk
          induction k with
          | zero => rfl
          | succ m ih =>
            unfold packOf
            have hpm : p m = false := by
              cases hpm' : p m
              · rfl
              · exfalso; have := hp m (by omega) hpm'; omega
            rw [h2 m, hpm]; simp [ih (by omega)]
        exact haux S (Nat.le_refl S)
      rw [hzero]; exact Nat.two_pow_pos _
  rw [Nat.shiftLeft_eq]
  by_cases hd : d ≤ S
  · have hpow : 2 ^ (S * W) = 2 ^ ((S - d) * W) * 2 ^ (d * W) := by
      rw [← Nat.pow_add, ← Nat.add_mul, Nat.sub_add_cancel hd]
    rw [hpow]
    exact Nat.mul_lt_mul_of_pos_right hlt_sub (Nat.two_pow_pos _)
  · have hzero : x &&& specMask W S p = 0 := by
      rw [← packOf_getSlot W S (x &&& specMask W S p) h1]
      have haux : ∀ k, k ≤ S → packOf W k (getSlot W (x &&& specMask W S p)) = 0 := by
        intro k hk; induction k with
        | zero => rfl
        | succ m ih =>
          unfold packOf
          have hpm : p m = false := by
            cases hpm' : p m
            · rfl
            · exfalso; have := hp m (by omega) hpm'; omega
          rw [h2 m, hpm]; simp [ih (by omega)]
      exact haux S (Nat.le_refl S)
    rw [hzero, Nat.zero_mul]; exact Nat.two_pow_pos _

theorem shr_lt {W S x d : Nat} (hx : x < 2 ^ (S * W)) :
    (x >>> (d * W)) < 2 ^ (S * W) := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

/-! ### 2. Generic Quotient-DP and Canonical-Word Ranking -/

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.val, by omega⟩) + f ⟨n, by omega⟩

theorem sumFin_ext {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumFin
    rw [ih (fun i => h _), h]

def sumFinPrefix : (n : Nat) → (f : Fin n → Nat) → (k : Fin n) → Nat
  | 0, _, k => Fin.elim0 k
  | n + 1, f, k =>
    if h : k.val < n then
      sumFinPrefix n (fun i => f ⟨i.val, by omega⟩) ⟨k.val, h⟩
    else
      sumFin n (fun i => f ⟨i.val, by omega⟩)

theorem sumFinPrefix_add_lt : ∀ {n : Nat} (f : Fin n → Nat) (k : Fin n) (x : Nat),
    x < f k → sumFinPrefix n f k + x < sumFin n f
  | 0, _, k, _, _ => Fin.elim0 k
  | n + 1, f, k, x, hx => by
    unfold sumFin sumFinPrefix
    by_cases h : k.val < n
    · simp only [h, ↓reduceDIte]
      have hx' : x < (fun i : Fin n => f ⟨i.val, by omega⟩) ⟨k.val, h⟩ := hx
      have h1 := sumFinPrefix_add_lt (fun i : Fin n => f ⟨i.val, by omega⟩) ⟨k.val, h⟩ x hx'
      omega
    · simp only [h, ↓reduceDIte]
      have hkval : k.val = n := by omega
      have hkeq : k = ⟨n, by omega⟩ := Fin.ext hkval
      rw [hkeq] at hx
      exact Nat.add_lt_add_left hx _

theorem sumFinPrefix_le_sumFin : ∀ {m : Nat} (g : Fin m → Nat) (j : Fin m),
    sumFinPrefix m g j ≤ sumFin m g
  | 0, _, j => Fin.elim0 j
  | r + 1, g, j => by
    by_cases hj : j.val < r
    · simp only [sumFinPrefix, sumFin, hj, ↓reduceDIte]
      have := sumFinPrefix_le_sumFin (fun i : Fin r => g ⟨i.val, by omega⟩) ⟨j.val, hj⟩
      exact Nat.le_trans this (Nat.le_add_right _ _)
    · simp only [sumFinPrefix, sumFin, hj, ↓reduceDIte]
      exact Nat.le_add_right _ _

theorem sumFinPrefix_le_of_lt : ∀ {n : Nat} (f : Fin n → Nat) (k1 k2 : Fin n),
    k1.val < k2.val → sumFinPrefix n f k1 + f k1 ≤ sumFinPrefix n f k2
  | 0, _, k1, _, _ => Fin.elim0 k1
  | n + 1, f, k1, k2, hlt => by
    unfold sumFinPrefix
    have h1 : k1.val < n := by omega
    simp only [h1, ↓reduceDIte]
    by_cases h2 : k2.val < n
    · simp only [h2, ↓reduceDIte]
      exact sumFinPrefix_le_of_lt (fun i : Fin n => f ⟨i.val, by omega⟩) ⟨k1.val, h1⟩ ⟨k2.val, h2⟩ hlt
    · simp only [h2, ↓reduceDIte]
      by_cases hpos : 0 < f k1
      · have hlt1 : f k1 - 1 < (fun i : Fin n => f ⟨i.val, by omega⟩) ⟨k1.val, h1⟩ := by
          change f k1 - 1 < f k1; omega
        have h3 := sumFinPrefix_add_lt (fun i : Fin n => f ⟨i.val, by omega⟩) ⟨k1.val, h1⟩ (f k1 - 1) hlt1
        omega
      · have hf0 : f k1 = 0 := by omega
        rw [hf0, Nat.add_zero]
        exact sumFinPrefix_le_sumFin (fun i : Fin n => f ⟨i.val, by omega⟩) ⟨k1.val, h1⟩

theorem sumFin_rank_inj {n : Nat} (f : Fin n → Nat)
    {k1 k2 : Fin n} {x1 x2 : Nat} (hx1 : x1 < f k1) (hx2 : x2 < f k2)
    (heq : sumFinPrefix n f k1 + x1 = sumFinPrefix n f k2 + x2) :
    k1 = k2 ∧ x1 = x2 := by
  by_cases hlt : k1.val < k2.val
  · have := sumFinPrefix_le_of_lt f k1 k2 hlt; omega
  · by_cases hgt : k2.val < k1.val
    · have := sumFinPrefix_le_of_lt f k2 k1 hgt; omega
    · have hk : k1 = k2 := Fin.ext (by omega)
      subst hk; exact ⟨rfl, by omega⟩

/-! ### Exact Block Counts and Canonical-Word Decomposition -/

def blocksOf (M : Metric) (c k : Nat) : List AxisBlock :=
  (List.finRange 64).filter fun u => u.val != 0 && blockDist M u == c && blockU3 u == k

def blockCount (M : Metric) (c k : Nat) : Nat := (blocksOf M c k).length

def indexOfBlock (M : Metric) (c k : Nat) (u : AxisBlock) : Nat :=
  let rec go : List AxisBlock → Nat
    | [] => 0
    | x :: xs => if x == u then 0 else 1 + go xs
  go (blocksOf M c k)

theorem mem_blocksOf (M : Metric) (u : AxisBlock) (hu : u.val ≠ 0) :
    u ∈ blocksOf M (blockDist M u) (blockU3 u) := by
  unfold blocksOf
  rw [List.mem_filter]
  exact ⟨List.mem_finRange u, by simp [hu]⟩

theorem indexOfBlock_lt_and_inj (M : Metric) (c k : Nat) :
    (∀ u ∈ blocksOf M c k, indexOfBlock M c k u < blockCount M c k) ∧
    (∀ u1 u2, u1 ∈ blocksOf M c k → u2 ∈ blocksOf M c k →
      indexOfBlock M c k u1 = indexOfBlock M c k u2 → u1 = u2) := by
  have hgo : ∀ (l : List AxisBlock),
      (∀ u ∈ l, indexOfBlock.go u l < l.length) ∧
      (∀ u1 u2, u1 ∈ l → u2 ∈ l → indexOfBlock.go u1 l = indexOfBlock.go u2 l → u1 = u2) := by
    intro l
    induction l with
    | nil => exact ⟨(fun _ h => nomatch h), (fun _ _ h _ _ => nomatch h)⟩
    | cons x xs ih =>
      refine ⟨?_, ?_⟩
      · intro u hu
        simp only [indexOfBlock.go, List.length_cons]
        by_cases hxu : x = u
        · simp [hxu]
        · have hne : (x == u) = false := beq_false_of_ne hxu
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          have hmem : u ∈ xs := by
            simp only [List.mem_cons] at hu
            rcases hu with rfl | hm
            · exact absurd rfl hxu
            · exact hm
          have := ih.1 u hmem; omega
      · intro u1 u2 h1 h2 heq
        simp only [indexOfBlock.go] at heq
        by_cases hx1 : x = u1
        · by_cases hx2 : x = u2
          · exact hx1.symm.trans hx2
          · have hne2 : (x == u2) = false := beq_false_of_ne hx2
            rw [beq_iff_eq.2 hx1, hne2] at heq
            simp only [↓reduceIte, Bool.false_eq_true] at heq; omega
        · by_cases hx2 : x = u2
          · have hne1 : (x == u1) = false := beq_false_of_ne hx1
            rw [hne1, beq_iff_eq.2 hx2] at heq
            simp at heq
          · have hne1 : (x == u1) = false := beq_false_of_ne hx1
            have hne2 : (x == u2) = false := beq_false_of_ne hx2
            rw [hne1, hne2] at heq
            simp only [Bool.false_eq_true, ↓reduceIte] at heq
            have hm1 : u1 ∈ xs := by
              simp only [List.mem_cons] at h1
              rcases h1 with rfl | hm; exact absurd rfl hx1; exact hm
            have hm2 : u2 ∈ xs := by
              simp only [List.mem_cons] at h2
              rcases h2 with rfl | hm; exact absurd rfl hx2; exact hm
            exact ih.2 u1 u2 hm1 hm2 (by omega)
  exact hgo (blocksOf M c k)

theorem blockDist_range (M : Metric) :
    ∀ u : AxisBlock, u.val ≠ 0 → 1 ≤ blockDist M u ∧ blockDist M u ≤ 4 := by
  cases M <;> decide +kernel

theorem blockU3_lt4 (u : AxisBlock) : blockU3 u < 4 := by
  unfold blockU3; omega

/-! ### Helper Lemmas on Right-Splitting Canonical Words -/

theorem isCanonical_append_iff (w : CanWord) (a : Fin 3) (u : AxisBlock) :
    IsCanonical (w ++ [(a, u)]) = true ↔
      IsCanonical w = true ∧ u.val ≠ 0 ∧ (∀ a0 u0, w.getLast? = some (a0, u0) → a0 ≠ a) := by
  constructor
  · intro h
    induction w with
    | nil =>
      simp only [List.nil_append, IsCanonical, bne_iff_ne] at h
      exact ⟨rfl, h, fun _ _ hgl => by cases hgl⟩
    | cons hd tl ih =>
      cases tl with
      | nil =>
        simp only [List.cons_append, List.nil_append, IsCanonical, Bool.and_eq_true, bne_iff_ne] at h
        refine ⟨by simp [IsCanonical, h.1.1], h.2, fun a0 u0 hgl => ?_⟩
        simp only [List.getLast?_singleton, Option.some.injEq] at hgl
        have ha : hd.1 = a0 := congrArg Prod.fst hgl
        rw [← ha]; exact h.1.2
      | cons hd2 tl2 =>
        simp only [List.cons_append, IsCanonical, Bool.and_eq_true, bne_iff_ne] at h
        obtain ⟨hcan, hu, hlast⟩ := ih h.2
        refine ⟨by simp only [IsCanonical, Bool.and_eq_true, bne_iff_ne]; exact ⟨h.1, hcan⟩, hu, ?_⟩
        intro a0 u0 hgl
        apply hlast a0 u0
        simpa [List.getLast?_cons_cons] using hgl
  · rintro ⟨hcan, hu, hlast⟩
    exact isCanonical_append_singleton hcan hu hlast

theorem wordCost_eq_zero_iff (M : Metric) {cw : CanWord} (hcan : IsCanonical cw = true) :
    wordCost M cw = 0 ↔ cw = [] := by
  cases cw with
  | nil => simp [wordCost]
  | cons hd tl =>
    constructor
    · intro h
      have hu : hd.2.val ≠ 0 := by
        cases tl with
        | nil => simpa [IsCanonical] using hcan
        | cons _ _ =>
          simp only [IsCanonical, Bool.and_eq_true, bne_iff_ne] at hcan
          exact hcan.1.1
      have hpos := (blockDist_range M hd.2 hu).1
      simp only [wordCost] at h; omega
    · intro h; cases h

theorem list_eq_append_last {α : Type} : ∀ (l : List α), l ≠ [] →
    ∃ (init : List α) (x : α), l = init ++ [x]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ =>
    let ⟨init, z, hz⟩ := list_eq_append_last (y :: rest) (by simp)
    ⟨x :: init, z, by simp [hz]⟩

/-! ### Generic Quotient DP Recurrence and Injective Ranking -/

def iterateN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterateN f n (f x)

theorem iterateN_inv {α : Type} {f g : α → α} (hfg : ∀ x, g (f x) = x) :
    ∀ n x, iterateN g n (iterateN f n x) = x
  | 0, _ => rfl
  | n + 1, x => by
    have hcomm : ∀ m y, iterateN g m (g y) = g (iterateN g m y) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ r ih => intro y; exact ih (g y)
    change iterateN g n (g (iterateN f n (f x))) = x
    rw [hcomm, iterateN_inv hfg n (f x), hfg x]

section QuotientDP

variable {Q : Type} [DecidableEq Q]
variable (M : Metric) (q0 : Q) (stepQ invStepQ : Fin 3 → Q → Q)

/- Exact mathematical DP:
   - `dpAvail m a q`: canonical words of cost `m` that may be followed by axis `a`, landing in `q`.
   - `dpEnd m a q`: non-empty canonical words of cost `m` ending in axis `a`, landing in `q`. -/
mutual
def dpEnd : Nat → Fin 3 → Q → Nat
  | 0, _, _ => 0
  | m + 1, a, q =>
    sumFin 4 fun k : Fin 4 =>
      sumFin 4 fun c0 : Fin 4 =>
        let c := c0.val + 1
        if c ≤ m + 1 then
          blockCount M c k.val * dpAvail (m + 1 - c) a (iterateN (invStepQ a) k.val q)
        else 0

def dpAvail : Nat → Fin 3 → Q → Nat
  | 0, _, q => if q == q0 then 1 else 0
  | m + 1, a, q =>
    match a with
    | ⟨0, _⟩ => dpEnd (m + 1) 1 q + dpEnd (m + 1) 2 q
    | ⟨1, _⟩ => dpEnd (m + 1) 0 q + dpEnd (m + 1) 2 q
    | ⟨2, _⟩ => dpEnd (m + 1) 0 q + dpEnd (m + 1) 1 q
end

def dpTotal (d : Nat) (q : Q) : Nat :=
  (if q == q0 then 1 else 0) +
  sumFin d fun m : Fin d =>
    dpEnd M q0 invStepQ (m.val + 1) 0 q +
    dpEnd M q0 invStepQ (m.val + 1) 1 q +
    dpEnd M q0 invStepQ (m.val + 1) 2 q

def dpEvenTotal (d : Nat) (q : Q) : Nat :=
  (if q == q0 then 1 else 0) +
  sumFin d fun m : Fin d =>
    if (m.val + 1) % 2 == 0 then
      dpEnd M q0 invStepQ (m.val + 1) 0 q +
      dpEnd M q0 invStepQ (m.val + 1) 1 q +
      dpEnd M q0 invStepQ (m.val + 1) 2 q
    else 0

/-- Other two axes in canonical order for `dpAvail`. -/
def otherAxis1 (a : Fin 3) : Fin 3 := match a with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 0
def otherAxis2 (a : Fin 3) : Fin 3 := match a with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1

theorem otherAxis_spec (a a' : Fin 3) (hne : a' ≠ a) :
    (a' = otherAxis1 a ∨ a' = otherAxis2 a) ∧ otherAxis1 a ≠ otherAxis2 a := by
  match a, a' with
  | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hne
  | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨Or.inl rfl, fun h => by cases h⟩
  | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨Or.inr rfl, fun h => by cases h⟩
  | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨Or.inl rfl, fun h => by cases h⟩
  | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne
  | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨Or.inr rfl, fun h => by cases h⟩
  | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨Or.inl rfl, fun h => by cases h⟩
  | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨Or.inr rfl, fun h => by cases h⟩
  | ⟨2, _⟩, ⟨2, _⟩ => exact absurd rfl hne

theorem dpAvail_succ_eq (m : Nat) (a : Fin 3) (q : Q) :
    dpAvail M q0 invStepQ (m + 1) a q =
      dpEnd M q0 invStepQ (m + 1) (otherAxis1 a) q +
      dpEnd M q0 invStepQ (m + 1) (otherAxis2 a) q := by
  match a with
  | ⟨0, _⟩ => unfold dpAvail; rfl
  | ⟨1, _⟩ => unfold dpAvail; rfl
  | ⟨2, _⟩ => unfold dpAvail; rfl

/-- Helper: combine 3 disjoint axis-indexed rankings into `Fin (n0 + n1 + n2)`. -/
theorem combine_three_axes {n0 n1 n2 : Nat} {P : CanWord → Prop}
    (r0 : ∀ cw, P cw → cw.getLast?.map Prod.fst = some (0 : Fin 3) → Fin n0)
    (r1 : ∀ cw, P cw → cw.getLast?.map Prod.fst = some (1 : Fin 3) → Fin n1)
    (r2 : ∀ cw, P cw → cw.getLast?.map Prod.fst = some (2 : Fin 3) → Fin n2)
    (h0 : ∀ cw1 h1 l1 cw2 h2 l2, r0 cw1 h1 l1 = r0 cw2 h2 l2 → cw1 = cw2)
    (h1 : ∀ cw1 h1 l1 cw2 h2 l2, r1 cw1 h1 l1 = r1 cw2 h2 l2 → cw1 = cw2)
    (h2 : ∀ cw1 h1 l1 cw2 h2 l2, r2 cw1 h1 l1 = r2 cw2 h2 l2 → cw1 = cw2)
    (hne : ∀ cw, P cw → cw ≠ []) :
    ∃ r : (cw : CanWord) → P cw → Fin (n0 + n1 + n2),
      ∀ cw1 h1 cw2 h2, r cw1 h1 = r cw2 h2 → cw1 = cw2 := by
  have hcases : ∀ cw, P cw →
      cw.getLast?.map Prod.fst = some (0 : Fin 3) ∨
      cw.getLast?.map Prod.fst = some (1 : Fin 3) ∨
      cw.getLast?.map Prod.fst = some (2 : Fin 3) := by
    intro cw hP
    obtain ⟨init, ⟨a, u⟩, heq⟩ := list_eq_append_last cw (hne cw hP)
    match a with
    | ⟨0, _⟩ => exact Or.inl (by rw [heq]; simp)
    | ⟨1, _⟩ => exact Or.inr (Or.inl (by rw [heq]; simp))
    | ⟨2, _⟩ => exact Or.inr (Or.inr (by rw [heq]; simp))
  let r : (cw : CanWord) → P cw → Fin (n0 + n1 + n2) := fun cw hP =>
    if ha : cw.getLast?.map Prod.fst = some (0 : Fin 3) then
      let v := r0 cw hP ha
      ⟨v.val, by omega⟩
    else if hb : cw.getLast?.map Prod.fst = some (1 : Fin 3) then
      let v := r1 cw hP hb
      ⟨n0 + v.val, by omega⟩
    else
      have hc : cw.getLast?.map Prod.fst = some (2 : Fin 3) :=
        ((hcases cw hP).resolve_left ha).resolve_left hb
      let v := r2 cw hP hc
      ⟨n0 + n1 + v.val, by omega⟩
  refine ⟨r, fun cw1 hP1 cw2 hP2 heq => ?_⟩
  have hval := congrArg Fin.val heq
  dsimp only [r] at hval
  have hr0 : ∀ cw hP (ha : cw.getLast?.map Prod.fst = some (0 : Fin 3)), (r cw hP).val = (r0 cw hP ha).val := by
    intro cw hP ha; simp only [r, ha, ↓reduceDIte]
  have hr1 : ∀ cw hP (ha : cw.getLast?.map Prod.fst ≠ some (0 : Fin 3)) (hb : cw.getLast?.map Prod.fst = some (1 : Fin 3)), (r cw hP).val = n0 + (r1 cw hP hb).val := by
    intro cw hP ha hb; dsimp only [r]; rw [dif_neg ha, dif_pos hb]
  have hr2 : ∀ cw hP (ha : cw.getLast?.map Prod.fst ≠ some (0 : Fin 3)) (hb : cw.getLast?.map Prod.fst ≠ some (1 : Fin 3)), (r cw hP).val = n0 + n1 + (r2 cw hP (((hcases cw hP).resolve_left ha).resolve_left hb)).val := by
    intro cw hP ha hb; simp only [r, ha, hb, ↓reduceDIte]
  have hval' : (r cw1 hP1).val = (r cw2 hP2).val := congrArg Fin.val heq
  by_cases ha1 : cw1.getLast?.map Prod.fst = some (0 : Fin 3)
  · by_cases ha2 : cw2.getLast?.map Prod.fst = some (0 : Fin 3)
    · rw [hr0 cw1 hP1 ha1, hr0 cw2 hP2 ha2] at hval'
      exact h0 _ _ _ _ _ _ (Fin.ext hval')
    · have hlt := (r0 cw1 hP1 ha1).isLt
      by_cases hb2 : cw2.getLast?.map Prod.fst = some (1 : Fin 3)
      · rw [hr0 cw1 hP1 ha1, hr1 cw2 hP2 ha2 hb2] at hval'; omega
      · rw [hr0 cw1 hP1 ha1, hr2 cw2 hP2 ha2 hb2] at hval'; omega
  · by_cases hb1 : cw1.getLast?.map Prod.fst = some (1 : Fin 3)
    · by_cases ha2 : cw2.getLast?.map Prod.fst = some (0 : Fin 3)
      · rw [hr1 cw1 hP1 ha1 hb1, hr0 cw2 hP2 ha2] at hval'
        have hlt := (r0 cw2 hP2 ha2).isLt; omega
      · by_cases hb2 : cw2.getLast?.map Prod.fst = some (1 : Fin 3)
        · rw [hr1 cw1 hP1 ha1 hb1, hr1 cw2 hP2 ha2 hb2] at hval'
          exact h1 _ _ _ _ _ _ (Fin.ext (by omega))
        · rw [hr1 cw1 hP1 ha1 hb1, hr2 cw2 hP2 ha2 hb2] at hval'
          have hlt := (r1 cw1 hP1 hb1).isLt; omega
    · by_cases ha2 : cw2.getLast?.map Prod.fst = some (0 : Fin 3)
      · rw [hr2 cw1 hP1 ha1 hb1, hr0 cw2 hP2 ha2] at hval'
        have hlt := (r0 cw2 hP2 ha2).isLt; omega
      · by_cases hb2 : cw2.getLast?.map Prod.fst = some (1 : Fin 3)
        · rw [hr2 cw1 hP1 ha1 hb1, hr1 cw2 hP2 ha2 hb2] at hval'
          have hlt := (r1 cw2 hP2 hb2).isLt; omega
        · rw [hr2 cw1 hP1 ha1 hb1, hr2 cw2 hP2 ha2 hb2] at hval'
          exact h2 _ _ _ _ _ _ (Fin.ext (by omega))

/-- Existence of injective rankings into `Fin (dpEnd m a q)` and `Fin (dpAvail m a q)`. -/
theorem exists_rank_dp_mutual
    (proj : Perm → Q)
    (h_inv : ∀ a q, invStepQ a (stepQ a q) = q)
    (h_id : proj Perm.id = q0)
    (h_step : ∀ p a u, InAnchored p → proj (p.comp (blockPerm a u)) = iterateN (stepQ a) (blockU3 u) (proj p)) :
    ∀ (m : Nat),
      (∀ (a : Fin 3) (q : Q),
        ∃ rEnd : (cw : CanWord) → IsCanonical cw = true → cw ≠ [] →
          (cw.getLast?.map Prod.fst = some a) → wordCost M cw = m → proj (evalCanWord cw) = q →
          Fin (dpEnd M q0 invStepQ m a q),
          ∀ cw1 h1 hn1 hl1 hc1 hq1 cw2 h2 hn2 hl2 hc2 hq2,
            rEnd cw1 h1 hn1 hl1 hc1 hq1 = rEnd cw2 h2 hn2 hl2 hc2 hq2 → cw1 = cw2) ∧
      (∀ (a : Fin 3) (q : Q),
        ∃ rAv : (cw : CanWord) → IsCanonical cw = true →
          (∀ a0 u0, cw.getLast? = some (a0, u0) → a0 ≠ a) → wordCost M cw = m → proj (evalCanWord cw) = q →
          Fin (dpAvail M q0 invStepQ m a q),
          ∀ cw1 h1 hl1 hc1 hq1 cw2 h2 hl2 hc2 hq2,
            rAv cw1 h1 hl1 hc1 hq1 = rAv cw2 h2 hl2 hc2 hq2 → cw1 = cw2) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      refine ⟨fun a q => ?_, fun a q => ?_⟩
      · refine ⟨fun cw hcan hne _ hcost _ =>
          False.elim (hne ((wordCost_eq_zero_iff M hcan).1 hcost)), ?_⟩
        intro cw1 h1 hn1 _ hc1; exact False.elim (hn1 ((wordCost_eq_zero_iff M h1).1 hc1))
      · refine ⟨fun cw hcan _ hcost hq => ?_, ?_⟩
        · have hnil : cw = [] := (wordCost_eq_zero_iff M hcan).1 hcost
          subst hnil
          have hqq0 : q = q0 := by rw [← hq, evalCanWord, h_id]
          subst hqq0
          exact ⟨0, by simp [dpAvail]⟩
        · intro cw1 h1 _ hc1 _ cw2 h2 _ hc2 _ _
          rw [(wordCost_eq_zero_iff M h1).1 hc1, (wordCost_eq_zero_iff M h2).1 hc2]
    | succ m =>
      -- Step 1: build rEnd (m + 1) from ih on strictly smaller costs m + 1 - c ≤ m
      have hEnd : ∀ (a : Fin 3) (q : Q),
          ∃ rEnd : (cw : CanWord) → IsCanonical cw = true → cw ≠ [] →
            (cw.getLast?.map Prod.fst = some a) → wordCost M cw = m + 1 → proj (evalCanWord cw) = q →
            Fin (dpEnd M q0 invStepQ (m + 1) a q),
            ∀ cw1 h1 hn1 hl1 hc1 hq1 cw2 h2 hn2 hl2 hc2 hq2,
              rEnd cw1 h1 hn1 hl1 hc1 hq1 = rEnd cw2 h2 hn2 hl2 hc2 hq2 → cw1 = cw2 := by
        intro a q
        let fInner (k : Fin 4) : Fin 4 → Nat := fun c0 =>
          let c := c0.val + 1
          if c ≤ m + 1 then
            blockCount M c k.val * dpAvail M q0 invStepQ (m + 1 - c) a (iterateN (invStepQ a) k.val q)
          else 0
        let fOuter : Fin 4 → Nat := fun k => sumFin 4 (fInner k)
        have hdpEq : dpEnd M q0 invStepQ (m + 1) a q = sumFin 4 fOuter := by
          unfold dpEnd; rfl
        -- For each (k, c0), build an injective rank into Fin (fInner k c0)
        have hPairRank : ∀ (k c0 : Fin 4),
            ∃ rKC : (cw : CanWord) → IsCanonical cw = true → cw ≠ [] →
              cw.getLast?.map Prod.fst = some a → wordCost M cw = m + 1 → proj (evalCanWord cw) = q →
              (∃ init u, cw = init ++ [(a, u)] ∧ blockU3 u = k.val ∧ blockDist M u = c0.val + 1) →
              Fin (fInner k c0),
              ∀ cw1 h1 hn1 hl1 hc1 hq1 hex1 cw2 h2 hn2 hl2 hc2 hq2 hex2,
                rKC cw1 h1 hn1 hl1 hc1 hq1 hex1 = rKC cw2 h2 hn2 hl2 hc2 hq2 hex2 → cw1 = cw2 := by
          intro k c0
          by_cases hcle : c0.val + 1 ≤ m + 1
          · obtain ⟨rAv, hrAv_inj⟩ :=
              (ih (m + 1 - (c0.val + 1)) (by omega)).2 a (iterateN (invStepQ a) k.val q)
            have hextract : ∀ (cw : CanWord), IsCanonical cw = true → cw ≠ [] →
                cw.getLast?.map Prod.fst = some a → wordCost M cw = m + 1 → proj (evalCanWord cw) = q →
                (∃ init u, cw = init ++ [(a, u)] ∧ blockU3 u = k.val ∧ blockDist M u = c0.val + 1) →
                ∃ (init : CanWord) (u : AxisBlock),
                  cw = init ++ [(a, u)] ∧ IsCanonical init = true ∧ u.val ≠ 0 ∧
                  (∀ a0 u0, init.getLast? = some (a0, u0) → a0 ≠ a) ∧
                  blockU3 u = k.val ∧ blockDist M u = c0.val + 1 ∧
                  wordCost M init = m + 1 - (c0.val + 1) ∧
                  proj (evalCanWord init) = iterateN (invStepQ a) k.val q := by
              intro cw hcan _ _ hcost hq hex
              obtain ⟨init, u, heq, hk, hc⟩ := hex
              rw [heq, isCanonical_append_iff] at hcan
              obtain ⟨hcan_i, hu, hlast_i⟩ := hcan
              have hcost_i : wordCost M init + blockDist M u = m + 1 := by
                rw [heq, wordCost_append] at hcost; simpa [wordCost] using hcost
              have hproj_i : proj (evalCanWord init) = iterateN (invStepQ a) k.val q := by
                rw [heq, evalCanWord_append] at hq
                have h1 : evalCanWord [(a, u)] = blockPerm a u := by
                  simp [evalCanWord, Perm.comp_id (inAnchored_isCanon (blockPerm_inAnchored a u))]
                rw [h1, h_step _ a u (evalCanWord_inAnchored init), hk] at hq
                rw [← hq, iterateN_inv (h_inv a)]
              exact ⟨init, u, heq, hcan_i, hu, hlast_i, hk, hc, by omega, hproj_i⟩
            let dVal := dpAvail M q0 invStepQ (m + 1 - (c0.val + 1)) a (iterateN (invStepQ a) k.val q)
            let rKC : (cw : CanWord) → IsCanonical cw = true → cw ≠ [] →
                cw.getLast?.map Prod.fst = some a → wordCost M cw = m + 1 → proj (evalCanWord cw) = q →
                (∃ init u, cw = init ++ [(a, u)] ∧ blockU3 u = k.val ∧ blockDist M u = c0.val + 1) →
                Fin (fInner k c0) := fun cw hcan hne hlast hcost hq hex =>
              let h := hextract cw hcan hne hlast hcost hq hex
              let init := Classical.choose h
              let u := Classical.choose (Classical.choose_spec h)
              let hs := Classical.choose_spec (Classical.choose_spec h)
              let idx := indexOfBlock M (c0.val + 1) k.val u
              let rI := rAv init hs.2.1 hs.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2
              have hmem_u : u ∈ blocksOf M (c0.val + 1) k.val := by
                have hm := mem_blocksOf M u hs.2.2.1
                rw [hs.2.2.2.2.1, hs.2.2.2.2.2.1] at hm; exact hm
              have hidx_lt : idx < blockCount M (c0.val + 1) k.val :=
                (indexOfBlock_lt_and_inj M (c0.val + 1) k.val).1 u hmem_u
              have hlt : idx * dVal + rI.val < fInner k c0 := by
                dsimp [fInner]; rw [ite_eq_left_iff.2 (fun hn => absurd hcle hn)]
                have h1 : idx * dVal + rI.val < (idx + 1) * dVal := by
                  rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left rI.isLt _
                exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right dVal hidx_lt)
              ⟨idx * dVal + rI.val, hlt⟩
            refine ⟨rKC, fun cw1 h1 hn1 hl1 hc1 hq1 hex1 cw2 h2 hn2 hl2 hc2 hq2 hex2 heq => ?_⟩
            have hval := congrArg Fin.val heq
            dsimp only [rKC] at hval
            let ha1 := hextract cw1 h1 hn1 hl1 hc1 hq1 hex1
            let init1 := Classical.choose ha1; let u1 := Classical.choose (Classical.choose_spec ha1)
            let hs1 := Classical.choose_spec (Classical.choose_spec ha1)
            let ha2 := hextract cw2 h2 hn2 hl2 hc2 hq2 hex2
            let init2 := Classical.choose ha2; let u2 := Classical.choose (Classical.choose_spec ha2)
            let hs2 := Classical.choose_spec (Classical.choose_spec ha2)
            let rI1 := rAv init1 hs1.2.1 hs1.2.2.2.1 hs1.2.2.2.2.2.2.1 hs1.2.2.2.2.2.2.2
            let rI2 := rAv init2 hs2.2.1 hs2.2.2.2.1 hs2.2.2.2.2.2.2.1 hs2.2.2.2.2.2.2.2
            have hdpos : 0 < dVal := Nat.lt_of_le_of_lt (Nat.zero_le _) rI1.isLt
            have hq1_eq : (indexOfBlock M (c0.val + 1) k.val u1 * dVal + rI1.val) / dVal =
                indexOfBlock M (c0.val + 1) k.val u1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hdpos, Nat.div_eq_of_lt rI1.isLt, Nat.add_zero]
            have hq2_eq : (indexOfBlock M (c0.val + 1) k.val u2 * dVal + rI2.val) / dVal =
                indexOfBlock M (c0.val + 1) k.val u2 := by
              rw [Nat.mul_comm, Nat.mul_add_div hdpos, Nat.div_eq_of_lt rI2.isLt, Nat.add_zero]
            have hidx_eq : indexOfBlock M (c0.val + 1) k.val u1 = indexOfBlock M (c0.val + 1) k.val u2 := by
              rw [← hq1_eq, ← hq2_eq, hval]
            have hmem1 : u1 ∈ blocksOf M (c0.val + 1) k.val := by
              have hm := mem_blocksOf M u1 hs1.2.2.1; rw [hs1.2.2.2.2.1, hs1.2.2.2.2.2.1] at hm; exact hm
            have hmem2 : u2 ∈ blocksOf M (c0.val + 1) k.val := by
              have hm := mem_blocksOf M u2 hs2.2.2.1; rw [hs2.2.2.2.2.1, hs2.2.2.2.2.2.1] at hm; exact hm
            have hu_eq : u1 = u2 := (indexOfBlock_lt_and_inj M (c0.val + 1) k.val).2 u1 u2 hmem1 hmem2 hidx_eq
            have hval' : indexOfBlock M (c0.val + 1) k.val u1 * dVal + rI1.val = indexOfBlock M (c0.val + 1) k.val u2 * dVal + rI2.val := hval
            have hr_eq : rI1 = rI2 := Fin.ext (by rw [hidx_eq] at hval'; omega)
            have hinit_eq : init1 = init2 := hrAv_inj _ _ _ _ _ _ _ _ _ _ hr_eq
            calc cw1 = init1 ++ [(a, u1)] := hs1.1
              _ = init2 ++ [(a, u2)] := by rw [hinit_eq, hu_eq]
              _ = cw2 := hs2.1.symm
          · refine ⟨fun cw _ _ _ hcost _ hex => False.elim (by
              obtain ⟨init, u, heq, _, hc⟩ := hex
              rw [heq, wordCost_append] at hcost; simp only [wordCost] at hcost; omega),
              fun cw1 _ _ _ hc1 _ hex1 => False.elim (by
              obtain ⟨init, u, heq, _, hc⟩ := hex1
              rw [heq, wordCost_append] at hc1; simp only [wordCost] at hc1; omega)⟩
        let rKC := fun k c0 => Classical.choose (hPairRank k c0)
        let hrKC_inj := fun k c0 => Classical.choose_spec (hPairRank k c0)
        have hdecomp : ∀ (cw : CanWord), IsCanonical cw = true → cw ≠ [] →
            cw.getLast?.map Prod.fst = some a → wordCost M cw = m + 1 →
            ∃ (k c0 : Fin 4) (init : CanWord) (u : AxisBlock),
              cw = init ++ [(a, u)] ∧ blockU3 u = k.val ∧ blockDist M u = c0.val + 1 := by
          intro cw hcan hne hlast _
          obtain ⟨init, ⟨a', u⟩, heq⟩ := list_eq_append_last cw hne
          have ha' : a' = a := by rw [heq] at hlast; simpa using hlast
          rw [ha'] at heq
          have hu : u.val ≠ 0 := ((isCanonical_append_iff init a u).1 (heq ▸ hcan)).2.1
          have hrange := blockDist_range M u hu
          exact ⟨⟨blockU3 u, blockU3_lt4 u⟩, ⟨blockDist M u - 1, by omega⟩, init, u, heq, rfl, by dsimp; omega⟩
        let rEnd : (cw : CanWord) → IsCanonical cw = true → cw ≠ [] →
            cw.getLast?.map Prod.fst = some a → wordCost M cw = m + 1 → proj (evalCanWord cw) = q →
            Fin (dpEnd M q0 invStepQ (m + 1) a q) := fun cw hcan hne hlast hcost hq =>
          let hd := hdecomp cw hcan hne hlast hcost
          let k := Classical.choose hd
          let c0 := Classical.choose (Classical.choose_spec hd)
          let hex := Classical.choose_spec (Classical.choose_spec hd)
          let v := rKC k c0 cw hcan hne hlast hcost hq hex
          let mid := sumFinPrefix 4 (fInner k) c0 + v.val
          have hmid : mid < fOuter k := sumFinPrefix_add_lt (fInner k) c0 v.val v.isLt
          ⟨sumFinPrefix 4 fOuter k + mid, by rw [hdpEq]; exact sumFinPrefix_add_lt fOuter k mid hmid⟩
        refine ⟨rEnd, fun cw1 h1 hn1 hl1 hc1 hq1 cw2 h2 hn2 hl2 hc2 hq2 heq => ?_⟩
        have hval := congrArg Fin.val heq
        dsimp only [rEnd] at hval
        let hd1 := hdecomp cw1 h1 hn1 hl1 hc1
        let k1 := Classical.choose hd1; let c01 := Classical.choose (Classical.choose_spec hd1)
        let hex1 := Classical.choose_spec (Classical.choose_spec hd1)
        let hd2 := hdecomp cw2 h2 hn2 hl2 hc2
        let k2 := Classical.choose hd2; let c02 := Classical.choose (Classical.choose_spec hd2)
        let hex2 := Classical.choose_spec (Classical.choose_spec hd2)
        let v1 := rKC k1 c01 cw1 h1 hn1 hl1 hc1 hq1 hex1
        let v2 := rKC k2 c02 cw2 h2 hn2 hl2 hc2 hq2 hex2
        obtain ⟨hk_eq, hmid_eq⟩ := sumFin_rank_inj fOuter
          (sumFinPrefix_add_lt (fInner k1) c01 v1.val v1.isLt)
          (sumFinPrefix_add_lt (fInner k2) c02 v2.val v2.isLt) hval
        have hmid_eq' : sumFinPrefix 4 (fInner k1) c01 + v1.val =
            sumFinPrefix 4 (fInner k1) c02 + v2.val := by
          have : sumFinPrefix 4 (fInner k1) c02 = sumFinPrefix 4 (fInner k2) c02 := by rw [hk_eq]
          rw [this]; exact hmid_eq
        obtain ⟨hc0_eq, hv_eq⟩ := sumFin_rank_inj (fInner k1) v1.isLt (by rw [hk_eq]; exact v2.isLt) hmid_eq'
        -- Now k1 = k2 and c01 = c02!
        have hfin : rKC k1 c01 cw1 h1 hn1 hl1 hc1 hq1 hex1 =
            rKC k1 c01 cw2 h2 hn2 hl2 hc2 hq2 (by rw [hk_eq, hc0_eq]; exact hex2) := by
          apply Fin.ext
          have hsub : ∀ (k' c0' : Fin 4) (heq1 : k1 = k') (heq2 : c01 = c0') (hx : ∃ init u, cw2 = init ++ [(a, u)] ∧ blockU3 u = k'.val ∧ blockDist M u = c0'.val + 1),
              (rKC k' c0' cw2 h2 hn2 hl2 hc2 hq2 hx).val = (rKC k1 c01 cw2 h2 hn2 hl2 hc2 hq2 (by rw [heq1, heq2]; exact hx)).val := by
            rintro _ _ rfl rfl _; rfl
          change v1.val = (rKC k1 c01 cw2 h2 hn2 hl2 hc2 hq2 _).val
          rw [hv_eq, hsub k2 c02 hk_eq hc0_eq hex2]
        exact hrKC_inj k1 c01 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfin
      -- Step 2: build rAv (m + 1) from hEnd (m + 1)
      refine ⟨hEnd, fun a q => ?_⟩
      obtain ⟨r1, hr1_inj⟩ := hEnd (otherAxis1 a) q
      obtain ⟨r2, hr2_inj⟩ := hEnd (otherAxis2 a) q
      have hne_of_pos : ∀ cw, IsCanonical cw = true → wordCost M cw = m + 1 → cw ≠ [] := by
        intro cw _ hcost hnil; subst hnil; simp [wordCost] at hcost
      have hlast_ax : ∀ cw, IsCanonical cw = true → (∀ a0 u0, cw.getLast? = some (a0, u0) → a0 ≠ a) →
          wordCost M cw = m + 1 →
          (cw.getLast?.map Prod.fst = some (otherAxis1 a)) ∨ (cw.getLast?.map Prod.fst = some (otherAxis2 a)) := by
        intro cw hcan hlast hcost
        obtain ⟨init, ⟨a0, u0⟩, heq⟩ := list_eq_append_last cw (hne_of_pos cw hcan hcost)
        have hgl : cw.getLast? = some (a0, u0) := by rw [heq]; simp
        have hne : a0 ≠ a := hlast a0 u0 hgl
        rcases (otherAxis_spec a a0 hne).1 with h1 | h2
        · exact Or.inl (by rw [hgl, h1]; rfl)
        · exact Or.inr (by rw [hgl, h2]; rfl)
      let rAv : (cw : CanWord) → IsCanonical cw = true →
          (∀ a0 u0, cw.getLast? = some (a0, u0) → a0 ≠ a) → wordCost M cw = m + 1 → proj (evalCanWord cw) = q →
          Fin (dpAvail M q0 invStepQ (m + 1) a q) := fun cw hcan hlast hcost hq =>
        if h1 : cw.getLast?.map Prod.fst = some (otherAxis1 a) then
          let v := r1 cw hcan (hne_of_pos cw hcan hcost) h1 hcost hq
          ⟨v.val, by rw [dpAvail_succ_eq]; exact Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right _ _)⟩
        else
          have h2 : cw.getLast?.map Prod.fst = some (otherAxis2 a) :=
            (hlast_ax cw hcan hlast hcost).resolve_left h1
          let v := r2 cw hcan (hne_of_pos cw hcan hcost) h2 hcost hq
          ⟨dpEnd M q0 invStepQ (m + 1) (otherAxis1 a) q + v.val,
            by rw [dpAvail_succ_eq]; exact Nat.add_lt_add_left v.isLt _⟩
      refine ⟨rAv, fun cw1 h1 hl1 hc1 hq1 cw2 h2 hl2 hc2 hq2 heq => ?_⟩
      have hval := congrArg Fin.val heq
      dsimp only [rAv] at hval
      by_cases ha1 : cw1.getLast?.map Prod.fst = some (otherAxis1 a)
      · by_cases ha2 : cw2.getLast?.map Prod.fst = some (otherAxis1 a)
        · simp only [ha1, ha2, ↓reduceDIte] at hval
          exact hr1_inj _ _ _ _ _ _ _ _ _ _ _ _ (Fin.ext hval)
        · simp only [ha1, ha2, ↓reduceDIte] at hval
          have hlt := (r1 cw1 h1 (hne_of_pos cw1 h1 hc1) ha1 hc1 hq1).isLt
          omega
      · by_cases ha2 : cw2.getLast?.map Prod.fst = some (otherAxis1 a)
        · simp only [ha1, ha2, ↓reduceDIte] at hval
          have hlt := (r1 cw2 h2 (hne_of_pos cw2 h2 hc2) ha2 hc2 hq2).isLt
          omega
        · simp only [ha1, ha2, ↓reduceDIte] at hval
          exact hr2_inj _ _ _ _ _ _ _ _ _ _ _ _ (Fin.ext (by omega))

/-- Master canonical-word ranking into `Fin (dpTotal M q0 invStepQ d q)`. -/
theorem exists_rank_dpTotal
    (proj : Perm → Q)
    (h_inv : ∀ a q, invStepQ a (stepQ a q) = q)
    (h_id : proj Perm.id = q0)
    (h_step : ∀ p a u, InAnchored p → proj (p.comp (blockPerm a u)) = iterateN (stepQ a) (blockU3 u) (proj p))
    (d : Nat) (q : Q) :
    ∃ rank : (cw : CanWord) → IsCanonical cw = true → wordCost M cw ≤ d → proj (evalCanWord cw) = q →
      Fin (dpTotal M q0 invStepQ d q),
      ∀ cw1 h1 hc1 hq1 cw2 h2 hc2 hq2,
        rank cw1 h1 hc1 hq1 = rank cw2 h2 hc2 hq2 → cw1 = cw2 := by
  let fM : Fin d → Nat := fun m =>
    dpEnd M q0 invStepQ (m.val + 1) 0 q +
    dpEnd M q0 invStepQ (m.val + 1) 1 q +
    dpEnd M q0 invStepQ (m.val + 1) 2 q
  have hStep : ∀ (m : Fin d),
      ∃ rM : (cw : CanWord) → (IsCanonical cw = true ∧ wordCost M cw = m.val + 1 ∧ proj (evalCanWord cw) = q) →
        Fin (fM m),
        ∀ cw1 h1 cw2 h2, rM cw1 h1 = rM cw2 h2 → cw1 = cw2 := by
    intro m
    obtain ⟨r0, h0⟩ := (exists_rank_dp_mutual M q0 stepQ invStepQ proj h_inv h_id h_step (m.val + 1)).1 0 q
    obtain ⟨r1, h1⟩ := (exists_rank_dp_mutual M q0 stepQ invStepQ proj h_inv h_id h_step (m.val + 1)).1 1 q
    obtain ⟨r2, h2⟩ := (exists_rank_dp_mutual M q0 stepQ invStepQ proj h_inv h_id h_step (m.val + 1)).1 2 q
    have hne : ∀ cw, (IsCanonical cw = true ∧ wordCost M cw = m.val + 1 ∧ proj (evalCanWord cw) = q) → cw ≠ [] := by
      intro cw ⟨_, hc, _⟩ hnil; subst hnil; simp [wordCost] at hc
    exact combine_three_axes
      (fun cw hP hl => r0 cw hP.1 (hne cw hP) hl hP.2.1 hP.2.2)
      (fun cw hP hl => r1 cw hP.1 (hne cw hP) hl hP.2.1 hP.2.2)
      (fun cw hP hl => r2 cw hP.1 (hne cw hP) hl hP.2.1 hP.2.2)
      (fun _ _ _ _ _ _ e => h0 _ _ _ _ _ _ _ _ _ _ _ _ e)
      (fun _ _ _ _ _ _ e => h1 _ _ _ _ _ _ _ _ _ _ _ _ e)
      (fun _ _ _ _ _ _ e => h2 _ _ _ _ _ _ _ _ _ _ _ _ e)
      hne
  let rM := fun m => Classical.choose (hStep m)
  let hrM_inj := fun m => Classical.choose_spec (hStep m)
  let rNonEmpty : (cw : CanWord) → IsCanonical cw = true → cw ≠ [] → wordCost M cw ≤ d → proj (evalCanWord cw) = q →
      Fin (sumFin d fM) := fun cw hcan hne hcost hq =>
    have hcpos : 1 ≤ wordCost M cw := by
      apply Classical.byContradiction; intro h0
      exact hne ((wordCost_eq_zero_iff M hcan).1 (by omega))
    let m : Fin d := ⟨wordCost M cw - 1, by omega⟩
    let v := rM m cw ⟨hcan, by dsimp [m]; omega, hq⟩
    ⟨sumFinPrefix d fM m + v.val, sumFinPrefix_add_lt fM m v.val v.isLt⟩
  have hrNE_inj : ∀ cw1 h1 hn1 hc1 hq1 cw2 h2 hn2 hc2 hq2,
      rNonEmpty cw1 h1 hn1 hc1 hq1 = rNonEmpty cw2 h2 hn2 hc2 hq2 → cw1 = cw2 := by
    intro cw1 h1 hn1 hc1 hq1 cw2 h2 hn2 hc2 hq2 heq
    have hval := congrArg Fin.val heq
    dsimp only [rNonEmpty] at hval
    have hcpos1 : 1 ≤ wordCost M cw1 := by
      apply Classical.byContradiction; intro h0; exact hn1 ((wordCost_eq_zero_iff M h1).1 (by omega))
    have hcpos2 : 1 ≤ wordCost M cw2 := by
      apply Classical.byContradiction; intro h0; exact hn2 ((wordCost_eq_zero_iff M h2).1 (by omega))
    let m1 : Fin d := ⟨wordCost M cw1 - 1, by omega⟩
    let m2 : Fin d := ⟨wordCost M cw2 - 1, by omega⟩
    let v1 := rM m1 cw1 ⟨h1, by dsimp [m1]; omega, hq1⟩
    let v2 := rM m2 cw2 ⟨h2, by dsimp [m2]; omega, hq2⟩
    obtain ⟨hm_eq, hv_eq⟩ := sumFin_rank_inj fM v1.isLt v2.isLt hval
    have hfin : rM m1 cw1 ⟨h1, by dsimp [m1]; omega, hq1⟩ =
        rM m1 cw2 ⟨h2, by rw [hm_eq]; dsimp [m2]; omega, hq2⟩ := by
      apply Fin.ext
      have hsub : ∀ (m' : Fin d) (heq : m1 = m') (hp : IsCanonical cw2 = true ∧ wordCost M cw2 = m'.val + 1 ∧ proj (evalCanWord cw2) = q),
          (rM m' cw2 hp).val = (rM m1 cw2 (by rw [heq]; exact hp)).val := by
        rintro _ rfl _; rfl
      change v1.val = (rM m1 cw2 _).val
      rw [hv_eq, hsub m2 hm_eq ⟨h2, by dsimp [m2]; omega, hq2⟩]
    exact hrM_inj m1 _ _ _ _ hfin
  let rank : (cw : CanWord) → IsCanonical cw = true → wordCost M cw ≤ d → proj (evalCanWord cw) = q →
      Fin (dpTotal M q0 invStepQ d q) := fun cw hcan hcost hq =>
    if hnil : cw = [] then
      have hqq0 : q = q0 := by rw [← hq, hnil, evalCanWord, h_id]
      ⟨0, by unfold dpTotal; rw [hqq0]; simp only [beq_self_eq_true, ↓reduceIte]; omega⟩
    else
      let v := rNonEmpty cw hcan hnil hcost hq
      ⟨(if q == q0 then 1 else 0) + v.val, by unfold dpTotal; exact Nat.add_lt_add_left v.isLt _⟩
  refine ⟨rank, fun cw1 h1 hc1 hq1 cw2 h2 hc2 hq2 heq => ?_⟩
  have hval := congrArg Fin.val heq
  dsimp only [rank] at hval
  by_cases hn1 : cw1 = []
  · by_cases hn2 : cw2 = []
    · exact hn1.trans hn2.symm
    · simp only [hn1, hn2, ↓reduceDIte] at hval
      have hqq0 : q = q0 := by rw [← hq1, hn1, evalCanWord, h_id]
      rw [hqq0] at hval; simp only [beq_self_eq_true, ↓reduceIte] at hval; omega
  · by_cases hn2 : cw2 = []
    · simp only [hn1, hn2, ↓reduceDIte] at hval
      have hqq0 : q = q0 := by rw [← hq2, hn2, evalCanWord, h_id]
      rw [hqq0] at hval; simp only [beq_self_eq_true, ↓reduceIte] at hval; omega
    · simp only [hn1, hn2, ↓reduceDIte] at hval
      exact hrNE_inj cw1 h1 hn1 hc1 hq1 cw2 h2 hn2 hc2 hq2 (Fin.ext (by omega))

/-- Master even-cost canonical-word ranking into `Fin (dpEvenTotal M q0 invStepQ d q)` for SSQTM. -/
theorem exists_rank_dpEvenTotal
    (proj : Perm → Q)
    (h_inv : ∀ a q, invStepQ a (stepQ a q) = q)
    (h_id : proj Perm.id = q0)
    (h_step : ∀ p a u, InAnchored p → proj (p.comp (blockPerm a u)) = iterateN (stepQ a) (blockU3 u) (proj p))
    (d : Nat) (q : Q) :
    ∃ rank : (cw : CanWord) → IsCanonical cw = true → wordCost M cw ≤ d → wordCost M cw % 2 = 0 →
      proj (evalCanWord cw) = q → Fin (dpEvenTotal M q0 invStepQ d q),
      ∀ cw1 h1 hc1 hp1 hq1 cw2 h2 hc2 hp2 hq2,
        rank cw1 h1 hc1 hp1 hq1 = rank cw2 h2 hc2 hp2 hq2 → cw1 = cw2 := by
  let fM : Fin d → Nat := fun m =>
    if (m.val + 1) % 2 == 0 then
      dpEnd M q0 invStepQ (m.val + 1) 0 q +
      dpEnd M q0 invStepQ (m.val + 1) 1 q +
      dpEnd M q0 invStepQ (m.val + 1) 2 q
    else 0
  have hStep : ∀ (m : Fin d),
      ∃ rM : (cw : CanWord) →
        (IsCanonical cw = true ∧ wordCost M cw = m.val + 1 ∧ wordCost M cw % 2 = 0 ∧ proj (evalCanWord cw) = q) →
        Fin (fM m),
        ∀ cw1 h1 cw2 h2, rM cw1 h1 = rM cw2 h2 → cw1 = cw2 := by
    intro m
    by_cases heven : (m.val + 1) % 2 = 0
    · obtain ⟨r0, h0⟩ := (exists_rank_dp_mutual M q0 stepQ invStepQ proj h_inv h_id h_step (m.val + 1)).1 0 q
      obtain ⟨r1, h1⟩ := (exists_rank_dp_mutual M q0 stepQ invStepQ proj h_inv h_id h_step (m.val + 1)).1 1 q
      obtain ⟨r2, h2⟩ := (exists_rank_dp_mutual M q0 stepQ invStepQ proj h_inv h_id h_step (m.val + 1)).1 2 q
      have hne : ∀ cw, (IsCanonical cw = true ∧ wordCost M cw = m.val + 1 ∧ wordCost M cw % 2 = 0 ∧ proj (evalCanWord cw) = q) → cw ≠ [] := by
        intro cw ⟨_, hc, _, _⟩ hnil; subst hnil; simp [wordCost] at hc
      have hfm : fM m = dpEnd M q0 invStepQ (m.val + 1) 0 q + dpEnd M q0 invStepQ (m.val + 1) 1 q + dpEnd M q0 invStepQ (m.val + 1) 2 q := by
        dsimp [fM]; simp [heven]
      rw [hfm]
      exact combine_three_axes
        (fun cw hP hl => r0 cw hP.1 (hne cw hP) hl hP.2.1 hP.2.2.2)
        (fun cw hP hl => r1 cw hP.1 (hne cw hP) hl hP.2.1 hP.2.2.2)
        (fun cw hP hl => r2 cw hP.1 (hne cw hP) hl hP.2.1 hP.2.2.2)
        (fun _ _ _ _ _ _ e => h0 _ _ _ _ _ _ _ _ _ _ _ _ e)
        (fun _ _ _ _ _ _ e => h1 _ _ _ _ _ _ _ _ _ _ _ _ e)
        (fun _ _ _ _ _ _ e => h2 _ _ _ _ _ _ _ _ _ _ _ _ e)
        hne
    · refine ⟨fun _ ⟨_, hc, hp, _⟩ => False.elim (heven (by rw [← hc]; exact hp)),
              fun _ ⟨_, hc, hp, _⟩ => False.elim (heven (by rw [← hc]; exact hp))⟩
  let rM := fun m => Classical.choose (hStep m)
  let hrM_inj := fun m => Classical.choose_spec (hStep m)
  let rNonEmpty : (cw : CanWord) → IsCanonical cw = true → cw ≠ [] → wordCost M cw ≤ d →
      wordCost M cw % 2 = 0 → proj (evalCanWord cw) = q → Fin (sumFin d fM) := fun cw hcan hne hcost hpar hq =>
    have hcpos : 1 ≤ wordCost M cw := by
      apply Classical.byContradiction; intro h0
      exact hne ((wordCost_eq_zero_iff M hcan).1 (by omega))
    let m : Fin d := ⟨wordCost M cw - 1, by omega⟩
    let v := rM m cw ⟨hcan, by dsimp [m]; omega, hpar, hq⟩
    ⟨sumFinPrefix d fM m + v.val, sumFinPrefix_add_lt fM m v.val v.isLt⟩
  have hrNE_inj : ∀ cw1 h1 hn1 hc1 hp1 hq1 cw2 h2 hn2 hc2 hp2 hq2,
      rNonEmpty cw1 h1 hn1 hc1 hp1 hq1 = rNonEmpty cw2 h2 hn2 hc2 hp2 hq2 → cw1 = cw2 := by
    intro cw1 h1 hn1 hc1 hp1 hq1 cw2 h2 hn2 hc2 hp2 hq2 heq
    have hval := congrArg Fin.val heq
    dsimp only [rNonEmpty] at hval
    have hcpos1 : 1 ≤ wordCost M cw1 := by
      apply Classical.byContradiction; intro h0; exact hn1 ((wordCost_eq_zero_iff M h1).1 (by omega))
    have hcpos2 : 1 ≤ wordCost M cw2 := by
      apply Classical.byContradiction; intro h0; exact hn2 ((wordCost_eq_zero_iff M h2).1 (by omega))
    let m1 : Fin d := ⟨wordCost M cw1 - 1, by omega⟩
    let m2 : Fin d := ⟨wordCost M cw2 - 1, by omega⟩
    let v1 := rM m1 cw1 ⟨h1, by dsimp [m1]; omega, hp1, hq1⟩
    let v2 := rM m2 cw2 ⟨h2, by dsimp [m2]; omega, hp2, hq2⟩
    obtain ⟨hm_eq, hv_eq⟩ := sumFin_rank_inj fM v1.isLt v2.isLt hval
    have hfin : rM m1 cw1 ⟨h1, by dsimp [m1]; omega, hp1, hq1⟩ =
        rM m1 cw2 ⟨h2, by rw [hm_eq]; dsimp [m2]; omega, hp2, hq2⟩ := by
      apply Fin.ext
      have hsub : ∀ (m' : Fin d) (heq : m1 = m') (hp : IsCanonical cw2 = true ∧ wordCost M cw2 = m'.val + 1 ∧ wordCost M cw2 % 2 = 0 ∧ proj (evalCanWord cw2) = q),
          (rM m' cw2 hp).val = (rM m1 cw2 (by rw [heq]; exact hp)).val := by
        rintro _ rfl _; rfl
      change v1.val = (rM m1 cw2 _).val
      rw [hv_eq, hsub m2 hm_eq ⟨h2, by dsimp [m2]; omega, hp2, hq2⟩]
    exact hrM_inj m1 _ _ _ _ hfin
  let rank : (cw : CanWord) → IsCanonical cw = true → wordCost M cw ≤ d → wordCost M cw % 2 = 0 →
      proj (evalCanWord cw) = q → Fin (dpEvenTotal M q0 invStepQ d q) := fun cw hcan hcost hpar hq =>
    if hnil : cw = [] then
      have hqq0 : q = q0 := by rw [← hq, hnil, evalCanWord, h_id]
      ⟨0, by unfold dpEvenTotal; rw [hqq0]; simp only [beq_self_eq_true, ↓reduceIte]; omega⟩
    else
      let v := rNonEmpty cw hcan hnil hcost hpar hq
      ⟨(if q == q0 then 1 else 0) + v.val, by unfold dpEvenTotal; exact Nat.add_lt_add_left v.isLt _⟩
  refine ⟨rank, fun cw1 h1 hc1 hp1 hq1 cw2 h2 hc2 hp2 hq2 heq => ?_⟩
  have hval := congrArg Fin.val heq
  dsimp only [rank] at hval
  by_cases hn1 : cw1 = []
  · by_cases hn2 : cw2 = []
    · exact hn1.trans hn2.symm
    · simp only [hn1, hn2, ↓reduceDIte] at hval
      have hqq0 : q = q0 := by rw [← hq1, hn1, evalCanWord, h_id]
      rw [hqq0] at hval; simp only [beq_self_eq_true, ↓reduceIte] at hval; omega
  · by_cases hn2 : cw2 = []
    · simp only [hn1, hn2, ↓reduceDIte] at hval
      have hqq0 : q = q0 := by rw [← hq2, hn2, evalCanWord, h_id]
      rw [hqq0] at hval; simp only [beq_self_eq_true, ↓reduceIte] at hval; omega
    · simp only [hn1, hn2, ↓reduceDIte] at hval
      exact hrNE_inj cw1 h1 hn1 hc1 hp1 hq1 cw2 h2 hn2 hc2 hp2 hq2 (Fin.ext (by omega))

end QuotientDP

end Rubik4x4
