/-
  Rubik4x4/FiberCard.lean
  Clean-room, zero-Mathlib fiber-size lower bound and finite pigeonhole theorem
  for the 4x4x4 Rubik's Cube.
-/

import Rubik4x4.CubeModel
import Rubik4x4.Metrics
import Rubik4x4.StabilizerData

namespace Rubik4x4

/-! ### Part 1: Elementary Finite Pigeonhole Principle -/

def skipFin {a : Nat} (x0 : Fin (a + 1)) (i : Fin a) : Fin (a + 1) :=
  if h : i.val < x0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem skipFin_ne {a : Nat} (x0 : Fin (a + 1)) (i : Fin a) : skipFin x0 i ≠ x0 := by
  unfold skipFin
  split
  · next h => intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  · next h => intro heq; have := congrArg Fin.val heq; dsimp at this; omega

theorem skipFin_inj {a : Nat} (x0 : Fin (a + 1)) {i j : Fin a}
    (h : skipFin x0 i = skipFin x0 j) : i = j := by
  unfold skipFin at h
  split at h <;> split at h
  · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  · have := congrArg Fin.val h; dsimp at this; omega
  · have := congrArg Fin.val h; dsimp at this; omega
  · exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

theorem fin_inj_le : ∀ {A B : Nat} (f : Fin A → Fin B),
    (∀ x y, f x = f y → x = y) → A ≤ B := by
  intro A B
  induction B generalizing A with
  | zero =>
    intro f _
    cases A with
    | zero => exact Nat.le_refl 0
    | succ a => exact Fin.elim0 (f ⟨0, by omega⟩)
  | succ b ih =>
    intro f hf
    cases A with
    | zero => exact Nat.zero_le _
    | succ a =>
      by_cases hex : ∃ x0 : Fin (a + 1), (f x0).val = b
      · obtain ⟨x0, hx0⟩ := hex
        let f' : Fin a → Fin b := fun i =>
          let y := f (skipFin x0 i)
          ⟨y.val, by
            have hne : y ≠ f x0 := fun heq => skipFin_ne x0 i (hf _ _ heq)
            have hlt : y.val < b + 1 := y.isLt
            have hval : y.val ≠ b := fun hv => hne (Fin.ext (by omega))
            omega⟩
        have hf' : ∀ i j, f' i = f' j → i = j := by
          intro i j hij
          have hval : (f (skipFin x0 i)).val = (f (skipFin x0 j)).val := by simpa [f'] using congrArg Fin.val hij
          exact skipFin_inj x0 (hf _ _ (Fin.ext hval))
        have hle := ih f' hf'
        omega
      · let f' : Fin (a + 1) → Fin b := fun i =>
          ⟨(f i).val, by
            have hlt : (f i).val < b + 1 := (f i).isLt
            have hne : (f i).val ≠ b := fun hv => hex ⟨i, hv⟩
            omega⟩
        have hf' : ∀ i j, f' i = f' j → i = j := by
          intro i j hij
          have hval : (f i).val = (f j).val := by simpa [f'] using congrArg Fin.val hij
          exact hf i j (Fin.ext hval)
        have hle := ih f' hf'
        omega

/-- Bounded-fiber pigeonhole: if `f : Fin N → Fin M` has every fiber injecting into `Fin K`,
    then `N ≤ M * K`. -/
theorem pigeonhole_bounded_fiber {N M K : Nat} (f : Fin N → Fin M)
    (hfib : ∀ y : Fin M, ∃ g : Fin N → Fin K, ∀ x1 x2, f x1 = y → f x2 = y → g x1 = g x2 → x1 = x2) :
    N ≤ M * K := by
  by_cases hK : K = 0
  · subst hK
    cases N with
    | zero => exact Nat.zero_le _
    | succ n =>
      obtain ⟨g, _⟩ := hfib (f ⟨0, by omega⟩)
      exact Fin.elim0 (g ⟨0, by omega⟩)
  · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
    let g : Fin M → Fin N → Fin K := fun y => Classical.choose (hfib y)
    have hg : ∀ y x1 x2, f x1 = y → f x2 = y → g y x1 = g y x2 → x1 = x2 :=
      fun y => Classical.choose_spec (hfib y)
    let pair : Fin N → Fin (M * K) := fun x =>
      ⟨(f x).val * K + (g (f x) x).val, by
        have h1 := (f x).isLt
        have h2 := (g (f x) x).isLt
        have hmul : ((f x).val + 1) * K ≤ M * K := Nat.mul_le_mul_right K h1
        rw [Nat.succ_mul] at hmul
        omega⟩
    apply fin_inj_le pair
    intro x1 x2 hp
    have hval : (f x1).val * K + (g (f x1) x1).val = (f x2).val * K + (g (f x2) x2).val :=
      congrArg Fin.val hp
    have h1 := (g (f x1) x1).isLt
    have h2 := (g (f x2) x2).isLt
    have hf_val : (f x1).val = (f x2).val := by
      have hd1 : ((f x1).val * K + (g (f x1) x1).val) / K = (f x1).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt h1, Nat.add_zero]
      have hd2 : ((f x2).val * K + (g (f x2) x2).val) / K = (f x2).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hKpos, Nat.div_eq_of_lt h2, Nat.add_zero]
      rw [← hd1, ← hd2, hval]
    have hfeq : f x1 = f x2 := Fin.ext hf_val
    have hgeq : g (f x1) x1 = g (f x1) x2 := by
      apply Fin.ext
      rw [hfeq] at hval ⊢
      omega
    exact hg (f x1) x1 x2 rfl hfeq.symm hgeq

/-! ### Part 2: Piece Orbits & Exact Colour Rigidity -/

def isCornerPlace (i : Place) : Bool :=
  let c := placeCoord i
  let o0 := coordLayer c 0 == 0 || coordLayer c 0 == 3
  let o1 := coordLayer c 1 == 0 || coordLayer c 1 == 3
  let o2 := coordLayer c 2 == 0 || coordLayer c 2 == 3
  o0 && o1 && o2

def isWingPlace (i : Place) : Bool :=
  let c := placeCoord i
  let cnt := (if coordLayer c 0 == 0 || coordLayer c 0 == 3 then 1 else 0) +
             (if coordLayer c 1 == 0 || coordLayer c 1 == 3 then 1 else 0) +
             (if coordLayer c 2 == 0 || coordLayer c 2 == 3 then 1 else 0)
  cnt == 2

theorem centrePlaces_size : centrePlaces.size = 24 := by decide +kernel
theorem wingRepPlaces_size : wingRepPlaces.size = 24 := by decide +kernel

def centrePlace (k : Fin 24) : Place :=
  centrePlaces[k.val]'(by rw [centrePlaces_size]; exact k.isLt)

def wingRep (k : Fin 24) : Place :=
  wingRepPlaces[k.val]'(by rw [wingRepPlaces_size]; exact k.isLt)

def isWingRep (i : Place) : Bool :=
  (List.finRange 24).any fun k => wingRep k == i

theorem centrePlace_homeColor : ∀ k : Fin 24, (homeColor (centrePlace k)).val = k.val / 4 := by
  decide +kernel

theorem centrePlace_inj : ∀ i j : Fin 24, centrePlace i = centrePlace j → i = j := by
  decide +kernel

theorem wingRep_inj : ∀ i j : Fin 24, wingRep i = wingRep j → i = j := by
  decide +kernel

theorem wingRep_isWingRep : ∀ k : Fin 24, isWingRep (wingRep k) = true := by
  decide +kernel

def sameCubieList (i : Place) : List Place :=
  let ci := placeCoord i
  (List.finRange 96).filter fun j =>
    let cj := placeCoord j
    coordLayer ci 0 == coordLayer cj 0 &&
    coordLayer ci 1 == coordLayer cj 1 &&
    coordLayer ci 2 == coordLayer cj 2

def cubieNextAux (i : Place) : Place :=
  let c := placeCoord i
  let l0 := coordLayer c 0
  let l1 := coordLayer c 1
  let l2 := coordLayer c 2
  let peers := sameCubieList i
  if isCornerPlace i then
    let par := ((if l0 == 3 then 1 else 0) + (if l1 == 3 then 1 else 0) + (if l2 == 3 then 1 else 0)) % 2
    let ax := if c.x0.val == 0 || c.x0.val == 5 then 0
              else if c.x1.val == 0 || c.x1.val == 5 then 1 else 2
    let nextAx := if par == 1 then (ax + 1) % 3 else (ax + 2) % 3
    match peers.find? fun j =>
      let cj := placeCoord j
      let jax := if cj.x0.val == 0 || cj.x0.val == 5 then 0
                 else if cj.x1.val == 0 || cj.x1.val == 5 then 1 else 2
      jax == nextAx with
    | some j => j
    | none => i
  else if isWingPlace i then
    match peers.find? (· != i) with
    | some j => j
    | none => i
  else i

def cubieNextPerm : Perm := Perm.ofFn cubieNextAux

def cubieNext (i : Place) : Place := cubieNextPerm.apply i

theorem layerTurn_comm_cubieNext :
    ∀ (a : Fin 3) (l : Fin 3) (i : Place),
      (layerTurn a ⟨l.val + 1, by omega⟩).apply (cubieNext i) =
      cubieNext ((layerTurn a ⟨l.val + 1, by omega⟩).apply i) := by
  decide +kernel

theorem anchored_comm_cubieNext {p : Perm} (hp : InAnchored p) (i : Place) :
    p.apply (cubieNext i) = cubieNext (p.apply i) := by
  induction hp generalizing i with
  | id => simp [Perm.apply_id]
  | step a l _ ih =>
    rw [Perm.apply_comp, Perm.apply_comp, layerTurn_comm_cubieNext, ih]

/-- Every corner place AND every wing-rep place (orbit 0) is uniquely identified by
    the colour triple `(i, cubieNext i, cubieNext (cubieNext i))`! -/
theorem color_triple_inj :
    ∀ u v : Place, (isCornerPlace u = true ∨ isWingRep u = true) →
      (isCornerPlace v = true ∨ isWingRep v = true) →
      homeColor u = homeColor v →
      homeColor (cubieNext u) = homeColor (cubieNext v) →
      homeColor (cubieNext (cubieNext u)) = homeColor (cubieNext (cubieNext v)) →
      u = v := by
  decide +kernel

theorem layerTurn_preserves_corner :
    ∀ (a : Fin 3) (l : Fin 3) (j : Place),
      isCornerPlace j = true → isCornerPlace ((layerTurn a ⟨l.val + 1, by omega⟩).apply j) = true := by
  decide +kernel

theorem layerTurn_preserves_wingRep :
    ∀ (a : Fin 3) (l : Fin 3) (j : Place),
      isWingRep j = true → isWingRep ((layerTurn a ⟨l.val + 1, by omega⟩).apply j) = true := by
  decide +kernel

theorem anchored_preserves_corner {p : Perm} (hp : InAnchored p) {i : Place} (hi : isCornerPlace i = true) :
    isCornerPlace (p.apply i) = true := by
  induction hp generalizing i with
  | id => simpa [Perm.apply_id] using hi
  | step a l _ ih => rw [Perm.apply_comp]; exact ih (layerTurn_preserves_corner a l i hi)

theorem anchored_preserves_wingRep {p : Perm} (hp : InAnchored p) {i : Place} (hi : isWingRep i = true) :
    isWingRep (p.apply i) = true := by
  induction hp generalizing i with
  | id => simpa [Perm.apply_id] using hi
  | step a l _ ih => rw [Perm.apply_comp]; exact ih (layerTurn_preserves_wingRep a l i hi)

theorem anchored_color_eq_corners_wings {p q : Perm} (hp : InAnchored p) (hq : InAnchored q)
    (heq : act p solved = act q solved) :
    (∀ i : Place, (isCornerPlace i = true ∨ isWingRep i = true) → p.apply i = q.apply i) := by
  intro i hi
  have hc0 : homeColor (p.apply i) = homeColor (q.apply i) := congrFun heq i
  have hc1 : homeColor (cubieNext (p.apply i)) = homeColor (cubieNext (q.apply i)) := by
    rw [← anchored_comm_cubieNext hp, ← anchored_comm_cubieNext hq]
    exact congrFun heq (cubieNext i)
  have hc2 : homeColor (cubieNext (cubieNext (p.apply i))) = homeColor (cubieNext (cubieNext (q.apply i))) := by
    rw [← anchored_comm_cubieNext hp, ← anchored_comm_cubieNext hp,
        ← anchored_comm_cubieNext hq, ← anchored_comm_cubieNext hq]
    exact congrFun heq (cubieNext (cubieNext i))
  have hpu : isCornerPlace (p.apply i) = true ∨ isWingRep (p.apply i) = true := by
    rcases hi with h | h
    · exact Or.inl (anchored_preserves_corner hp h)
    · exact Or.inr (anchored_preserves_wingRep hp h)
  have hqu : isCornerPlace (q.apply i) = true ∨ isWingRep (q.apply i) = true := by
    rcases hi with h | h
    · exact Or.inl (anchored_preserves_corner hq h)
    · exact Or.inr (anchored_preserves_wingRep hq h)
  exact color_triple_inj (p.apply i) (q.apply i) hpu hqu hc0 hc1 hc2

/-! ### Part 3: Fisher-Yates Enumeration of `A_24` and 3-Cycle Generation -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def swap24 (i j x : Fin 24) : Fin 24 :=
  if x == i then j else if x == j then i else x

theorem swap24_self (i x : Fin 24) : swap24 i i x = x := by
  unfold swap24; by_cases h : x = i <;> simp [h]

theorem swap24_comm (i j x : Fin 24) : swap24 i j x = swap24 j i x := by
  unfold swap24
  by_cases h1 : x = i
  · subst h1; by_cases h2 : x = j <;> simp [h2]
  · by_cases h2 : x = j
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem swap24_invol (i j x : Fin 24) : swap24 i j (swap24 i j x) = x := by
  unfold swap24
  by_cases h1 : x = i
  · subst h1; by_cases h2 : x = j <;> simp [h2]
  · by_cases h2 : x = j
    · subst h2; simp [h1]
    · simp [h1, h2]

def evenFyAux : (n : Nat) → n + 1 < 24 → Nat → Bool → (Fin 24 → Fin 24)
  | 0, _, _, par => if par then swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ else id
  | n + 1, hn, code, par =>
    let k := n + 2
    let m := n + 3
    let d := code % m
    let npar := if d == k then par else !par
    let rest := evenFyAux n (by omega) (code / m) npar
    fun x => rest (swap24 ⟨k, hn⟩ ⟨d, by have := Nat.mod_lt code (show 0 < m by omega); omega⟩ x)

def evenFyPerm (code : Nat) : Fin 24 → Fin 24 :=
  evenFyAux 22 (by omega) code false

theorem evenFyAux_fixes_gt : ∀ (n : Nat) (hn : n + 1 < 24) (code : Nat) (par : Bool) (x : Fin 24),
    n + 1 < x.val → evenFyAux n hn code par x = x := by
  intro n
  induction n with
  | zero =>
    intro hn code par x hx
    unfold evenFyAux
    split
    · simp only [swap24, beq_iff_eq]
      split
      · rename_i h; have := congrArg Fin.val h; dsimp at this; omega
      · split
        · rename_i h; have := congrArg Fin.val h; dsimp at this; omega
        · rfl
    · rfl
  | succ k ih =>
    intro hn code par x hx
    unfold evenFyAux
    dsimp only
    have hd : code % (k + 3) < k + 3 := Nat.mod_lt code (by omega)
    have hsw : swap24 ⟨k + 2, hn⟩ ⟨code % (k + 3), by omega⟩ x = x := by
      unfold swap24
      have h1 : x ≠ ⟨k + 2, hn⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have h2 : x ≠ ⟨code % (k + 3), by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      simp [h1, h2]
    rw [hsw]
    exact ih (by omega) _ _ x (by omega)

theorem evenFyAux_le : ∀ (n : Nat) (hn : n + 1 < 24) (c : Nat) (p : Bool) (x : Fin 24),
    x.val ≤ n + 1 → (evenFyAux n hn c p x).val ≤ n + 1 := by
  intro n
  induction n with
  | zero =>
    intro _ _ p x hx
    unfold evenFyAux; split
    · unfold swap24; split <;> (try split) <;> dsimp <;> omega
    · exact hx
  | succ j ihj =>
    intro hn' c p x hx
    unfold evenFyAux; dsimp only
    let d := c % (j + 3)
    have hd : d ≤ j + 2 := by have := Nat.mod_lt c (show 0 < j + 3 by omega); omega
    let y := swap24 ⟨j + 2, hn'⟩ ⟨d, by omega⟩ x
    by_cases hy : y.val ≤ j + 1
    · have hle := ihj (by omega) (c / (j + 3)) (if d == j + 2 then p else !p) y hy
      change (evenFyAux j (by omega) (c / (j + 3)) (if d == j + 2 then p else !p) y).val ≤ j + 2
      omega
    · have hyeq : y.val = j + 2 := by
        have hy_le : y.val ≤ j + 2 := by
          unfold y swap24
          split <;> (try split) <;> (try dsimp) <;> omega
        omega
      rw [evenFyAux_fixes_gt j (by omega) _ _ y (by omega)]; omega

theorem fact_even (k : Nat) : 2 ∣ fact (k + 2) := by
  induction k with
  | zero => exact ⟨1, rfl⟩
  | succ j ihj =>
    obtain ⟨q, hq⟩ := ihj
    exact ⟨(j + 3) * q, by unfold fact; rw [hq]; rw [Nat.mul_left_comm]⟩

theorem evenFyAux_inj : ∀ (n : Nat) (hn : n + 1 < 24) (c1 c2 : Nat) (p1 p2 : Bool),
    c1 < fact (n + 2) / 2 → c2 < fact (n + 2) / 2 →
    evenFyAux n hn c1 p1 = evenFyAux n hn c2 p2 → c1 = c2 ∧ p1 = p2 := by
  intro n
  induction n with
  | zero =>
    intro hn c1 c2 p1 p2 hc1 hc2 heq
    have hf1 : fact (0 + 2) / 2 = 1 := rfl
    rw [hf1] at hc1 hc2
    refine ⟨by omega, ?_⟩
    have h0 := congrFun heq ⟨0, by omega⟩
    unfold evenFyAux at h0
    cases p1 <;> cases p2 <;> simp [swap24] at h0 ⊢
  | succ k ih =>
    intro hn c1 c2 p1 p2 hc1 hc2 heq
    let m := k + 3
    have hm : 0 < m := by omega
    have hfact_eq : fact (k + 3) / 2 = m * (fact (k + 2) / 2) := by
      obtain ⟨q, hq⟩ := fact_even k
      change (m * fact (k + 2)) / 2 = m * (fact (k + 2) / 2)
      rw [hq, Nat.mul_left_comm, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
    let d1 : Fin 24 := ⟨c1 % m, by have := Nat.mod_lt c1 hm; omega⟩
    let d2 : Fin 24 := ⟨c2 % m, by have := Nat.mod_lt c2 hm; omega⟩
    let kf : Fin 24 := ⟨k + 2, hn⟩
    have hval1 : evenFyAux (k + 1) hn c1 p1 d1 = kf := by
      unfold evenFyAux; dsimp only
      have hsw : swap24 kf d1 d1 = kf := by
        unfold swap24; by_cases h : d1 = kf <;> simp [h]
      change evenFyAux k (by omega) (c1 / m) _ (swap24 kf d1 d1) = kf
      rw [hsw]
      exact evenFyAux_fixes_gt k (by omega) _ _ kf (by dsimp [kf]; omega)
    have hval2 : evenFyAux (k + 1) hn c2 p2 d1 = kf := by rw [← heq]; exact hval1
    have hmod_eq : c1 % m = c2 % m := by
      let y := swap24 kf d2 d1
      have hy_le : y.val ≤ k + 2 := by
        unfold y swap24
        split <;> (try split) <;> dsimp [d1, d2, kf] <;>
          (try have := Nat.mod_lt c1 hm) <;> (try have := Nat.mod_lt c2 hm) <;> omega
      by_cases hy : y.val ≤ k + 1
      · have hle := evenFyAux_le k (by omega) (c2 / m) (if c2 % m == k + 2 then p2 else !p2) y hy
        change evenFyAux k (by omega) (c2 / m) (if c2 % m == k + 2 then p2 else !p2) y = kf at hval2
        rw [hval2] at hle; dsimp [kf] at hle; omega
      · have hyeq : y = kf := Fin.ext (by dsimp [kf]; omega)
        have hd : d1 = d2 := by
          have := congrArg (swap24 kf d2) hyeq
          rw [swap24_invol] at this
          rw [this]; unfold swap24; simp
        exact congrArg Fin.val hd
    have hrest_eq : evenFyAux k (by omega) (c1 / m) (if c1 % m == k + 2 then p1 else !p1) =
        evenFyAux k (by omega) (c2 / m) (if c2 % m == k + 2 then p2 else !p2) := by
      funext x
      have h := congrFun heq (swap24 kf d1 x)
      change evenFyAux k (by omega) (c1 / m) _ (swap24 kf d1 (swap24 kf d1 x)) =
             evenFyAux k (by omega) (c2 / m) _ (swap24 kf d2 (swap24 kf d1 x)) at h
      have hd_eq : d2 = d1 := Fin.ext hmod_eq.symm
      rw [hd_eq, swap24_invol] at h
      exact h
    have hc1d : c1 / m < fact (k + 2) / 2 := by
      rw [hfact_eq] at hc1; exact Nat.div_lt_of_lt_mul hc1
    have hc2d : c2 / m < fact (k + 2) / 2 := by
      rw [hfact_eq] at hc2; exact Nat.div_lt_of_lt_mul hc2
    obtain ⟨hdiv_eq, hnp_eq⟩ := ih (by omega) (c1 / m) (c2 / m) _ _ hc1d hc2d hrest_eq
    refine ⟨?_, ?_⟩
    · have h1 := Nat.div_add_mod c1 m
      have h2 := Nat.div_add_mod c2 m
      rw [hdiv_eq, hmod_eq] at h1
      omega
    · rw [hmod_eq] at hnp_eq
      split at hnp_eq
      · exact hnp_eq
      · cases p1 <;> cases p2 <;> simp at hnp_eq ⊢

theorem evenFyPerm_inj {c1 c2 : Nat} (h1 : c1 < fact 24 / 2) (h2 : c2 < fact 24 / 2)
    (heq : evenFyPerm c1 = evenFyPerm c2) : c1 = c2 :=
  (evenFyAux_inj 22 (by omega) c1 c2 false false h1 h2 heq).1

/-! ### Part 4: 3-Cycle Subgroup Realization on Wings and Centres -/

def cyc3 (k : Fin 22) (x : Fin 24) : Fin 24 :=
  if x.val == 0 then ⟨1, by omega⟩
  else if x.val == 1 then ⟨k.val + 2, by omega⟩
  else if x.val == k.val + 2 then ⟨0, by omega⟩
  else x

def cyc3Inv (k : Fin 22) (x : Fin 24) : Fin 24 := cyc3 k (cyc3 k x)

inductive InA24Gen : (Fin 24 → Fin 24) → Prop
  | id : InA24Gen id
  | step (k : Fin 22) {f : Fin 24 → Fin 24} : InA24Gen f → InA24Gen (fun x => f (cyc3 k x))

theorem inA24Gen_comp {f g : Fin 24 → Fin 24} (hf : InA24Gen f) (hg : InA24Gen g) :
    InA24Gen (fun x => f (g x)) := by
  induction hg with
  | id => exact hf
  | step k _ ih => exact InA24Gen.step k ih

theorem inA24Gen_cyc3 (k : Fin 22) : InA24Gen (cyc3 k) :=
  InA24Gen.step k InA24Gen.id

theorem inA24Gen_cyc3Inv (k : Fin 22) : InA24Gen (cyc3Inv k) := by
  unfold cyc3Inv
  exact inA24Gen_comp (inA24Gen_cyc3 k) (inA24Gen_cyc3 k)

theorem evenStep_0b : ∀ (b' : Fin 24), b'.val ≥ 2 → ∀ x : Fin 24,
    swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 ⟨0, by omega⟩ b' x) = cyc3Inv ⟨b'.val - 2, by omega⟩ x := by
  decide +kernel

theorem evenStep_1b : ∀ (b' : Fin 24), b'.val ≥ 2 → ∀ x : Fin 24,
    swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 ⟨1, by omega⟩ b' x) = cyc3 ⟨b'.val - 2, by omega⟩ x := by
  decide +kernel

theorem evenStep_a0 : ∀ (a' : Fin 24), a'.val ≥ 2 → ∀ x : Fin 24,
    swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a' ⟨0, by omega⟩ x) = cyc3Inv ⟨a'.val - 2, by omega⟩ x := by
  decide +kernel

theorem evenStep_a1 : ∀ (a' : Fin 24), a'.val ≥ 2 → ∀ x : Fin 24,
    swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a' ⟨1, by omega⟩ x) = cyc3 ⟨a'.val - 2, by omega⟩ x := by
  decide +kernel

theorem evenStep_ab : ∀ (a' b' : Fin 24), a'.val ≥ 2 → b'.val ≥ 2 → a' ≠ b' → ∀ x : Fin 24,
    swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a' b' x) =
    cyc3 ⟨a'.val - 2, by omega⟩ (cyc3Inv ⟨b'.val - 2, by omega⟩ (cyc3 ⟨a'.val - 2, by omega⟩ x)) := by
  decide +kernel

theorem evenStep_inA24Gen (a b : Fin 24) (hab : a ≠ b) :
    InA24Gen (fun x => swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a b x)) := by
  by_cases ha0 : a.val = 0
  · by_cases hb1 : b.val = 1
    · have heq : (fun x => swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a b x)) = id := by
        funext x; rw [show a = ⟨0, by omega⟩ from Fin.ext ha0, show b = ⟨1, by omega⟩ from Fin.ext hb1, swap24_invol]; rfl
      rw [heq]; exact InA24Gen.id
    · have hb2 : b.val ≥ 2 := by omega
      have heq : (fun x => swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a b x)) = cyc3Inv ⟨b.val - 2, by omega⟩ := by
        funext x; rw [show a = ⟨0, by omega⟩ from Fin.ext ha0]; exact evenStep_0b b hb2 x
      rw [heq]; exact inA24Gen_cyc3Inv _
  · by_cases ha1 : a.val = 1
    · by_cases hb0 : b.val = 0
      · have heq : (fun x => swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a b x)) = id := by
          funext x; rw [show a = ⟨1, by omega⟩ from Fin.ext ha1, show b = ⟨0, by omega⟩ from Fin.ext hb0, swap24_comm, swap24_invol]; rfl
        rw [heq]; exact InA24Gen.id
      · have hb2 : b.val ≥ 2 := by omega
        have heq : (fun x => swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a b x)) = cyc3 ⟨b.val - 2, by omega⟩ := by
          funext x; rw [show a = ⟨1, by omega⟩ from Fin.ext ha1]; exact evenStep_1b b hb2 x
        rw [heq]; exact inA24Gen_cyc3 _
    · by_cases hb0 : b.val = 0
      · have ha2 : a.val ≥ 2 := by omega
        have heq : (fun x => swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a b x)) = cyc3Inv ⟨a.val - 2, by omega⟩ := by
          funext x; rw [show b = ⟨0, by omega⟩ from Fin.ext hb0]; exact evenStep_a0 a ha2 x
        rw [heq]; exact inA24Gen_cyc3Inv _
      · by_cases hb1 : b.val = 1
        · have ha2 : a.val ≥ 2 := by omega
          have heq : (fun x => swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a b x)) = cyc3 ⟨a.val - 2, by omega⟩ := by
            funext x; rw [show b = ⟨1, by omega⟩ from Fin.ext hb1]; exact evenStep_a1 a ha2 x
          rw [heq]; exact inA24Gen_cyc3 _
        · have ha2 : a.val ≥ 2 := by omega
          have hb2 : b.val ≥ 2 := by omega
          have heq : (fun x => swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 a b x)) =
              (fun x => cyc3 ⟨a.val - 2, by omega⟩ (cyc3Inv ⟨b.val - 2, by omega⟩ (cyc3 ⟨a.val - 2, by omega⟩ x))) := by
            funext x; exact evenStep_ab a b ha2 hb2 hab x
          rw [heq]
          exact inA24Gen_comp (inA24Gen_cyc3 _) (inA24Gen_comp (inA24Gen_cyc3Inv _) (inA24Gen_cyc3 _))

theorem inA24Gen_inv {f : Fin 24 → Fin 24} (hf : InA24Gen f) :
    ∃ g : Fin 24 → Fin 24, InA24Gen g ∧ (∀ x, g (f x) = x) ∧ (∀ x, f (g x) = x) := by
  induction hf with
  | id => exact ⟨id, InA24Gen.id, fun _ => rfl, fun _ => rfl⟩
  | step k _ ih =>
    obtain ⟨g, hg, hgf, hfg⟩ := ih
    have hc_l : ∀ k' : Fin 22, ∀ x : Fin 24, cyc3Inv k' (cyc3 k' x) = x := by decide +kernel
    have hc_r : ∀ k' : Fin 22, ∀ x : Fin 24, cyc3 k' (cyc3Inv k' x) = x := by decide +kernel
    refine ⟨fun x => cyc3Inv k (g x), inA24Gen_comp (inA24Gen_cyc3Inv k) hg, ?_, ?_⟩
    · intro x; dsimp only; rw [hgf, hc_l]
    · intro x; dsimp only; rw [hc_r, hfg]

theorem evenStepRev_inA24Gen (a b : Fin 24) (hab : a ≠ b) :
    InA24Gen (fun x => swap24 a b (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x)) := by
  obtain ⟨g, hg, hgf, _⟩ := inA24Gen_inv (evenStep_inA24Gen a b hab)
  have heq : (fun x => swap24 a b (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x)) = g := by
    funext x
    have h := hgf (swap24 a b (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x))
    rw [swap24_invol, swap24_invol] at h
    exact h.symm
  rw [heq]; exact hg

theorem evenFyAux_succ (k : Nat) (hn : k + 1 + 1 < 24) (code : Nat) (par : Bool) (x : Fin 24) :
    evenFyAux (k + 1) hn code par x =
      evenFyAux k (by omega) (code / (k + 3)) (if code % (k + 3) == k + 2 then par else !par)
        (swap24 ⟨k + 2, hn⟩ ⟨code % (k + 3), by have := Nat.mod_lt code (show 0 < k + 3 by omega); omega⟩ x) := rfl

theorem evenFyAux_inA24Gen : ∀ (n : Nat) (hn : n + 1 < 24) (code : Nat) (par : Bool),
    InA24Gen (if par then fun x => evenFyAux n hn code par (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x)
              else evenFyAux n hn code par) := by
  intro n
  induction n with
  | zero =>
    intro hn code par
    cases par
    · exact InA24Gen.id
    · have heq : (fun x => evenFyAux 0 hn code true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x)) = id := by
        funext x; unfold evenFyAux; exact swap24_invol _ _ x
      change InA24Gen (fun x => evenFyAux 0 hn code true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x))
      rw [heq]; exact InA24Gen.id
  | succ k ih =>
    intro hn code par
    let m := k + 3
    let d : Fin 24 := ⟨code % m, by have := Nat.mod_lt code (show 0 < m by omega); omega⟩
    let kf : Fin 24 := ⟨k + 2, hn⟩
    by_cases hdk : code % m = k + 2
    · have hdeq : d = kf := Fin.ext hdk
      have hbeq : (code % m == k + 2) = true := by simp [hdk]
      have h1 := ih (by omega) (code / m) par
      cases par
      · change InA24Gen (evenFyAux k (by omega) (code / m) false) at h1
        change InA24Gen (evenFyAux (k + 1) hn code false)
        have heq : evenFyAux (k + 1) hn code false = evenFyAux k (by omega) (code / m) false := by
          funext x; rw [evenFyAux_succ]; rw [hbeq]
          change evenFyAux k _ (code / m) false (swap24 kf d x) = _
          rw [hdeq, swap24_self]
        rw [heq]; exact h1
      · change InA24Gen (fun x => evenFyAux k (by omega) (code / m) true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x)) at h1
        change InA24Gen (fun x => evenFyAux (k + 1) hn code true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x))
        have heq : (fun x => evenFyAux (k + 1) hn code true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x)) =
            (fun x => evenFyAux k (by omega) (code / m) true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x)) := by
          funext x; rw [evenFyAux_succ]; rw [hbeq]
          change evenFyAux k _ (code / m) true (swap24 kf d _) = _
          rw [hdeq, swap24_self]
        rw [heq]; exact h1
    · have hne : kf ≠ d := fun h => hdk (congrArg Fin.val h).symm
      have hbeq : (code % m == k + 2) = false := beq_false_of_ne hdk
      cases par
      · have h1 := ih (by omega) (code / m) true
        change InA24Gen (fun x => evenFyAux k (by omega) (code / m) true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x)) at h1
        change InA24Gen (evenFyAux (k + 1) hn code false)
        have heq : evenFyAux (k + 1) hn code false =
            fun x => (fun y => evenFyAux k (by omega) (code / m) true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ y))
              (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ (swap24 kf d x)) := by
          funext x; rw [evenFyAux_succ, hbeq]; dsimp only; rw [swap24_invol]; rfl
        rw [heq]
        exact inA24Gen_comp (f := fun y => evenFyAux k (by omega) (code / m) true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ y)) h1 (evenStep_inA24Gen kf d hne)
      · have h1 := ih (by omega) (code / m) false
        change InA24Gen (evenFyAux k (by omega) (code / m) false) at h1
        change InA24Gen (fun x => evenFyAux (k + 1) hn code true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x))
        have heq : (fun x => evenFyAux (k + 1) hn code true (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x)) =
            fun x => (evenFyAux k (by omega) (code / m) false)
              (swap24 kf d (swap24 ⟨0, by omega⟩ ⟨1, by omega⟩ x)) := by
          funext x; rw [evenFyAux_succ]; rw [hbeq]; rfl
        rw [heq]
        exact inA24Gen_comp h1 (evenStepRev_inA24Gen kf d hne)

theorem evenFyPerm_inA24Gen (code : Nat) : InA24Gen (evenFyPerm code) := by
  simpa [evenFyPerm] using evenFyAux_inA24Gen 22 (by omega) code false

/-! ### Part 5: Realizing `InA24Gen` Inside `InAnchored` via Explicit 44 Conjugated 3-Cycles -/

theorem evalAncL_inAnchored (w : List AncStep) : InAnchored (evalAncL w) := by
  have hgen : ∀ (acc : Perm), InAnchored acc → ∀ (l : List AncStep),
      InAnchored (l.foldl (fun a (m, k) => a.comp ((ancGen m).pow (k.val + 1))) acc) := by
    intro acc hacc l
    induction l generalizing acc with
    | nil => exact hacc
    | cons hd tl ih =>
      simp only [List.foldl]
      apply ih
      apply inAnchored_comp hacc
      apply inAnchored_pow
      unfold ancGen
      have h := InAnchored.step ⟨hd.1.val / 3, by omega⟩ ⟨hd.1.val % 3, by omega⟩ InAnchored.id
      change InAnchored (Perm.id.comp (layerTurn ⟨hd.1.val / 3, by omega⟩ ⟨hd.1.val % 3 + 1, by omega⟩)) at h
      rwa [Perm.id_comp (layerTurn_isCanon _ _)] at h
  exact hgen Perm.id InAnchored.id w

theorem centConjWords_size : centConjWords.size = 22 := by decide +kernel
theorem wingConjWords_size : wingConjWords.size = 22 := by decide +kernel

def cent3Perm (k : Fin 22) : Perm :=
  let u := centConjWords[k.val]'(by rw [centConjWords_size]; exact k.isLt)
  ((evalAncL u).comp (evalAncL pureCent3Word)).comp (evalAncL (invAncL u))

def wing3Perm (k : Fin 22) : Perm :=
  let u := wingConjWords[k.val]'(by rw [wingConjWords_size]; exact k.isLt)
  ((evalAncL u).comp (evalAncL pureWing3Word)).comp (evalAncL (invAncL u))

theorem cent3Perm_inAnchored (k : Fin 22) : InAnchored (cent3Perm k) :=
  inAnchored_comp (inAnchored_comp (evalAncL_inAnchored _) (evalAncL_inAnchored _)) (evalAncL_inAnchored _)

theorem wing3Perm_inAnchored (k : Fin 22) : InAnchored (wing3Perm k) :=
  inAnchored_comp (inAnchored_comp (evalAncL_inAnchored _) (evalAncL_inAnchored _)) (evalAncL_inAnchored _)

theorem cent3Perm_spec :
    ∀ k : Fin 22,
      (∀ i : Place, isCornerPlace i = true → (cent3Perm k).apply i = i) ∧
      (∀ w : Fin 24, (cent3Perm k).apply (wingRep w) = wingRep w) ∧
      (∀ c : Fin 24, (cent3Perm k).apply (centrePlace c) = centrePlace (cyc3 k c)) := by
  decide +kernel

theorem wing3Perm_spec :
    ∀ k : Fin 22,
      (∀ i : Place, isCornerPlace i = true → (wing3Perm k).apply i = i) ∧
      (∀ c : Fin 24, (wing3Perm k).apply (centrePlace c) = centrePlace c) ∧
      (∀ w : Fin 24, (wing3Perm k).apply (wingRep w) = wingRep (cyc3 k w)) := by
  decide +kernel

theorem realize_cent_A24 {f : Fin 24 → Fin 24} (hf : InA24Gen f) :
    ∃ p : Perm, InAnchored p ∧
      (∀ i : Place, isCornerPlace i = true → p.apply i = i) ∧
      (∀ w : Fin 24, p.apply (wingRep w) = wingRep w) ∧
      (∀ c : Fin 24, p.apply (centrePlace c) = centrePlace (f c)) := by
  induction hf with
  | id => exact ⟨Perm.id, InAnchored.id, fun i _ => Perm.apply_id i, fun w => Perm.apply_id _, fun c => Perm.apply_id _⟩
  | step k _ ih =>
    obtain ⟨p, hp, hcor, hwing, hcent⟩ := ih
    obtain ⟨hc3, hw3, hcc3⟩ := cent3Perm_spec k
    refine ⟨p.comp (cent3Perm k), inAnchored_comp hp (cent3Perm_inAnchored k), ?_, ?_, ?_⟩
    · intro i hi; rw [Perm.apply_comp, hc3 i hi, hcor i hi]
    · intro w; rw [Perm.apply_comp, hw3 w, hwing w]
    · intro c; rw [Perm.apply_comp, hcc3 c, hcent (cyc3 k c)]

theorem realize_wing_A24 {f : Fin 24 → Fin 24} (hf : InA24Gen f) :
    ∃ p : Perm, InAnchored p ∧
      (∀ i : Place, isCornerPlace i = true → p.apply i = i) ∧
      (∀ c : Fin 24, p.apply (centrePlace c) = centrePlace c) ∧
      (∀ w : Fin 24, p.apply (wingRep w) = wingRep (f w)) := by
  induction hf with
  | id => exact ⟨Perm.id, InAnchored.id, fun i _ => Perm.apply_id i, fun c => Perm.apply_id _, fun w => Perm.apply_id _⟩
  | step k _ ih =>
    obtain ⟨p, hp, hcor, hcent, hwing⟩ := ih
    obtain ⟨hc3, hcc3, hw3⟩ := wing3Perm_spec k
    refine ⟨p.comp (wing3Perm k), inAnchored_comp hp (wing3Perm_inAnchored k), ?_, ?_, ?_⟩
    · intro i hi; rw [Perm.apply_comp, hc3 i hi, hcor i hi]
    · intro c; rw [Perm.apply_comp, hcc3 c, hcent c]
    · intro w; rw [Perm.apply_comp, hw3 w, hwing (cyc3 k w)]

def oddWingPerm : Perm := layerTurn 0 1

theorem oddWingPerm_inAnchored : InAnchored oddWingPerm := by
  have h := InAnchored.step 0 ⟨0, by omega⟩ InAnchored.id
  change InAnchored (Perm.id.comp (layerTurn 0 1)) at h
  rw [Perm.id_comp (layerTurn_isCanon 0 1)] at h
  exact h

theorem oddWingPerm_fixes_corners :
    ∀ i : Place, isCornerPlace i = true → oddWingPerm.apply i = i := by
  decide +kernel

end Rubik4x4
