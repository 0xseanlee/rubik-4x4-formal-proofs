/-
  Rubik4x4/CubeModel.lean
  Clean-room, zero-Mathlib physical 3D model of the 4x4x4 Rubik's Cube
  for Lean 4.37.1 kernel-only verification.
  Permutations of the 96 surface places are stored as 672-bit packed `Nat`s (7 bits/entry)
  for instantaneous GMP kernel reduction, and verified against the exact 3D geometry.
-/

namespace Rubik4x4

abbrev Place := Fin 96
abbrev Color := Fin 6
abbrev CubeState := Place → Color

structure Coord where
  x0 : Fin 6
  x1 : Fin 6
  x2 : Fin 6
  deriving DecidableEq, Repr

/-- Packed 3D surface coordinates of all 96 places (8 bits per place: x0*36 + x1*6 + x2). -/
def coordsPacked : Nat :=
  0xd0cfcecdcac9c8c7c4c3c2c1bebdbcbbb2b1b0afada8a7a2a19c9b96949392918e8d8c8b8984837e7d787772706f6e6d6a69686765605f5a5954534e4c4b4a4946454443413c3b3635302f2a282726251c1b1a1916151413100f0e0d0a090807

def placeCoord (i : Place) : Coord :=
  let code := (coordsPacked >>> (i.val * 8)) &&& 255
  ⟨⟨code / 36 % 6, by omega⟩, ⟨code / 6 % 6, by omega⟩, ⟨code % 6, by omega⟩⟩

def isExt (v : Nat) : Nat := if v == 0 || v == 5 then 1 else 0

/-- Verify all 96 coordinates are distinct valid surface points of the 4x4x4 cube. -/
theorem placeCoord_valid :
    ∀ i : Place,
      let c := placeCoord i
      isExt c.x0.val + isExt c.x1.val + isExt c.x2.val = 1 := by
  decide +kernel

theorem placeCoord_inj :
    ∀ i j : Place, placeCoord i = placeCoord j → i = j := by
  decide +kernel

def coordLayer (c : Coord) (a : Fin 3) : Fin 4 :=
  let v := match a with
    | ⟨0, _⟩ => c.x0.val
    | ⟨1, _⟩ => c.x1.val
    | ⟨2, _⟩ => c.x2.val
  if v < 1 then ⟨0, by omega⟩ else if h : v > 4 then ⟨3, by omega⟩ else ⟨v - 1, by omega⟩

def homeColor (i : Place) : Color :=
  let c := placeCoord i
  if c.x0.val == 0 then ⟨0, by omega⟩
  else if c.x0.val == 5 then ⟨1, by omega⟩
  else if c.x1.val == 0 then ⟨2, by omega⟩
  else if c.x1.val == 5 then ⟨3, by omega⟩
  else if c.x2.val == 0 then ⟨4, by omega⟩
  else ⟨5, by omega⟩

def solved : CubeState := homeColor

/-- Exact 90-degree 3D rotation around axis `a`. -/
def rotateCoord (a : Fin 3) (c : Coord) : Coord :=
  match a with
  | ⟨0, _⟩ => ⟨c.x0, ⟨5 - c.x2.val, by omega⟩, c.x1⟩
  | ⟨1, _⟩ => ⟨c.x2, c.x1, ⟨5 - c.x0.val, by omega⟩⟩
  | ⟨2, _⟩ => ⟨⟨5 - c.x1.val, by omega⟩, c.x0, c.x2⟩

/-- A map `Fin 96 → Fin 96` packed into a single 672-bit `Nat` (7 bits per entry). -/
structure Perm where
  val : Nat
  deriving DecidableEq

namespace Perm

def apply (p : Perm) (i : Place) : Place :=
  let v := (p.val >>> (i.val * 7)) &&& 127
  if h : v < 96 then ⟨v, h⟩ else ⟨0, by omega⟩

def packAux (f : Place → Place) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let v := if h : n < 96 then (f ⟨n, h⟩).val else 0
    packAux f n ((acc <<< 7) ||| v)

def ofFn (f : Place → Place) : Perm :=
  ⟨packAux f 96 0⟩

def id : Perm := ⟨0xbf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080⟩

def comp (p q : Perm) : Perm :=
  ofFn fun i => p.apply (q.apply i)

def pow (p : Perm) : Nat → Perm
  | 0 => Perm.id
  | n + 1 => comp p (pow p n)

/-- Canonicality predicate: every 7-bit slot is `< 96` and no bits exist at `≥ 672`. -/
abbrev IsCanon (p : Perm) : Prop :=
  ofFn p.apply = p

theorem apply_packAux (f : Place → Place) (k : Nat) (hk : k ≤ 96) (acc : Nat) (i : Place) :
    ((packAux f k acc >>> (i.val * 7)) &&& 127) =
      if i.val < k then (f i).val else ((acc >>> ((i.val - k) * 7)) &&& 127) := by
  induction k generalizing acc with
  | zero =>
    simp [packAux]
  | succ n ih =>
    unfold packAux
    have hn : n < 96 := by omega
    simp only [hn, ↓reduceDIte]
    rw [ih (by omega)]
    by_cases hi : i.val < n
    · have hi' : i.val < n + 1 := by omega
      simp [hi, hi']
    · by_cases heq : i.val = n
      · have hi' : i.val < n + 1 := by omega
        simp only [hi, ↓reduceIte, hi']
        have hsub : i.val - n = 0 := by omega
        rw [hsub, Nat.zero_mul, Nat.shiftRight_zero]
        have hf : (f ⟨n, hn⟩).val < 128 := by have := (f ⟨n, hn⟩).isLt; omega
        have heqi : (⟨n, hn⟩ : Place) = i := Fin.ext heq.symm
        rw [heqi]
        -- ((acc <<< 7) ||| v) &&& 127 = v when v < 128
        have h1 : (((acc <<< 7) ||| (f i).val) &&& 127) = (f i).val := by
          apply Nat.eq_of_testBit_eq
          intro b
          simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          by_cases hb : b < 7
          · have hge : ¬ (b ≥ 7) := by omega
            have h127 : (127 : Nat).testBit b = true := by
              have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
            simp [hge, h127]
          · have h127 : (127 : Nat).testBit b = false := by
              rw [show (127 : Nat) = 2^7 - 1 by rfl, Nat.testBit_two_pow_sub_one]
              exact decide_eq_false (by omega)
            have hfv : (f i).val.testBit b = false := by
              apply Nat.testBit_lt_two_pow
              have hlt : (f i).val < 2^7 := by have := (f i).isLt; omega
              have hpow : 2^7 ≤ 2^b := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            simp [h127, hfv]
        exact h1
      · have hni : ¬ (i.val < n + 1) := by omega
        simp only [hi, hni, ↓reduceIte]
        have hsub : (i.val - n) * 7 = (i.val - (n + 1)) * 7 + 7 := by omega
        rw [hsub]
        have hfv : (f ⟨n, hn⟩).val < 128 := by have := (f ⟨n, hn⟩).isLt; omega
        apply Nat.eq_of_testBit_eq
        intro b
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hge : (i.val - (n + 1)) * 7 + 7 + b ≥ 7 := by omega
        have hsub2 : (i.val - (n + 1)) * 7 + 7 + b - 7 = (i.val - (n + 1)) * 7 + b := by omega
        have hfb : (f ⟨n, hn⟩).val.testBit ((i.val - (n + 1)) * 7 + 7 + b) = false := by
          apply Nat.testBit_lt_two_pow
          have hpow : 2^7 ≤ 2^((i.val - (n + 1)) * 7 + 7 + b) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hge, hsub2, hfb]

theorem apply_ofFn (f : Place → Place) (i : Place) : (ofFn f).apply i = f i := by
  unfold apply ofFn
  rw [apply_packAux f 96 (Nat.le_refl 96) 0 i]
  have hi : i.val < 96 := i.isLt
  simp [hi, Fin.eta]

theorem id_eq_ofFn : Perm.id = ofFn (fun j => j) := by decide +kernel

theorem apply_id (i : Place) : Perm.id.apply i = i := by
  rw [id_eq_ofFn]; exact apply_ofFn _ i

theorem apply_comp (p q : Perm) (i : Place) : (p.comp q).apply i = p.apply (q.apply i) :=
  apply_ofFn _ i

theorem ofFn_ext {f g : Place → Place} (h : ∀ i, f i = g i) : ofFn f = ofFn g := by
  have : f = g := funext h
  rw [this]

theorem isCanon_ofFn (f : Place → Place) : IsCanon (ofFn f) := by
  unfold IsCanon
  apply ofFn_ext
  intro i
  exact apply_ofFn f i

theorem isCanon_id : IsCanon Perm.id := by rw [id_eq_ofFn]; exact isCanon_ofFn _
theorem isCanon_comp (p q : Perm) : IsCanon (p.comp q) := isCanon_ofFn _

theorem eq_of_apply_eq {p q : Perm} (hp : IsCanon p) (hq : IsCanon q)
    (h : ∀ i : Place, p.apply i = q.apply i) : p = q := by
  rw [← hp, ← hq]
  exact ofFn_ext h

theorem comp_assoc (p q r : Perm) : (p.comp q).comp r = p.comp (q.comp r) := by
  apply eq_of_apply_eq (isCanon_comp _ _) (isCanon_comp _ _)
  intro i; simp [apply_comp]

theorem id_comp {p : Perm} (hp : IsCanon p) : Perm.id.comp p = p := by
  apply eq_of_apply_eq (isCanon_comp _ _) hp
  intro i; simp [apply_comp, apply_id]

theorem comp_id {p : Perm} (hp : IsCanon p) : p.comp Perm.id = p := by
  apply eq_of_apply_eq (isCanon_comp _ _) hp
  intro i; simp [apply_comp, apply_id]

theorem isCanon_pow {p : Perm} (hp : IsCanon p) (n : Nat) : IsCanon (p.pow n) := by
  cases n with
  | zero => exact isCanon_id
  | succ k => exact isCanon_comp _ _

theorem pow_add {p : Perm} (hp : IsCanon p) (m n : Nat) : p.pow (m + n) = (p.pow m).comp (p.pow n) := by
  induction m with
  | zero => simp [pow, id_comp (isCanon_pow hp n)]
  | succ k ih =>
    rw [Nat.succ_add, pow, pow, ih, comp_assoc]

end Perm

/-- Action of a permutation on a cube sticker state: `(act p s) i = s (p.apply i)`. -/
def act (p : Perm) (s : CubeState) : CubeState :=
  fun i => s (p.apply i)

theorem act_id (s : CubeState) : act Perm.id s = s := by
  funext i; simp [act, Perm.apply_id]

theorem act_comp (p q : Perm) (s : CubeState) : act (p.comp q) s = act q (act p s) := by
  funext i; simp [act, Perm.apply_comp]

/-- The 12 basic layer quarter-turns as 672-bit packed `Perm`s. -/
def layerTurn (a : Fin 3) (l : Fin 4) : Perm :=
  match a, l with
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨0xbf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a02a5cc9b267c91e227481c2858c1a061c58f041850e021448d001040c⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨0xbf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b04a9d4ab46bd12e42b502c489942a3e78e9c3668c982e58a9426488901e3868c16284880e182840608080⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨0xbf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c06addcbb66fd93e62f583c68d9c3a5eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨0xa75eddfa55ad5ea356cdda152c5c8b1e4cb873e14e833604c891a44a7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0xbf7aedcb76acd8af5aad488d12149f3a6cc972a4c88f1a80080c10107ef9ebc76e9cb86eda88182c50915eb96ac56a94a84e9a90284c91123e78e9c3668c982e5a98386cd1931e3868c16284880e182848ad5295⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨0xbf7aedcb76acd88cd9316a74a8d09f3a6cc972a4c8a8122c4870a0c07ef9ebc76e9cb8aa15ab466c98b05eb96ac56a94a8ac192a446890a03e78e9c3668c98ae1ca9426488901e3868c16284888edd3970608080⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨0xbf7aedc90e1418af5aad4a74a8d09f3a6cc972ac088f1a2c4870a0c07ef9ebc76eac896ed9ab466c98b05eb96ac56aad0a4e992a446890a03e78e9c366ad8b2e58a9426488901e3868c92e54990e182840608080⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨0x94e951ab76acd8af5aad4a74a8d098f161cb8324c88f1a2c4870a0c09af569dba35cb86ed9ab466c98b09cf971ebc394a84e992a446890a09efd79fbe3cc982e58a94264889096ed59b16284880e182840608080⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨0xbf7ae9cb76acacaf5aabca74a8cc9f3a68c966a4aa8eea2ca870a0dc7ef9e887661ca86ee1ac866c98d85eb968456594a64ed92c646890d43e78e803650ca42ed0ac426488d01e3869016284a00e182b006080c0⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨0xbf78edcb7696d8af59ed4a74a6d09f386cc972a4c88f1a2c4870aec07ef84bc76e9cb86ed9ab466cacb05eb82ac56a94a84e992a4468aaa03e7809c3668c982e58a94264a8901e3888c16290880e19884060a080⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨0xbe7aedcb6bacd8aefaad4a73a8d09e3a6cc972a4c88f1a2c4877a0c07e29ebc76e9cb86ed9ab467698b05e196ac56a94a84e992a447590a03e08e9c3668c982e58a9427488901e4868c16884880ec82840708080⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨0x3f7aedc5f6acd87f5aad49f4a8d01f3a6cc37295c8771a5c4bf0a0c016f9ebc32e94b872da4b4b6c98b00eb96ac2ea93a86e9a3a4ae890a00678e9c2a692986a5a294a648890263868c462848866182848608080⟩

/-- Kernel proof that every `layerTurn a l` is canonical and matches exact 3D Euclidean geometry! -/
theorem layerTurn_isCanon : ∀ (a : Fin 3) (l : Fin 4), (layerTurn a l).IsCanon := by
  decide +kernel

theorem layerTurn_geom_spec :
    ∀ (a : Fin 3) (l : Fin 4) (i : Place),
      placeCoord ((layerTurn a l).apply i) =
        if coordLayer (placeCoord i) a == l then rotateCoord a (placeCoord i) else placeCoord i := by
  decide +kernel

theorem layerTurn_pow4 : ∀ (a : Fin 3) (l : Fin 4), (layerTurn a l).pow 4 = Perm.id := by
  decide +kernel

theorem layerTurn_comm_same_axis :
    ∀ (a : Fin 3) (l1 l2 : Fin 4),
      (layerTurn a l1).comp (layerTurn a l2) = (layerTurn a l2).comp (layerTurn a l1) := by
  decide +kernel

/-- Whole-cube 90-degree rotation around axis `a`. -/
def wholeTurn (a : Fin 3) : Perm :=
  match a with
  | ⟨0, _⟩ => ⟨0xa75eddfa55ad5ea356cdda152c5c8b1e4cb873e14e833604c891a44a6addcbb66fd93e62f583c68d9c3a4a9d4ab46bd12e42b502c489942a2a5cc9b267c91e227481c2858c1a061c58f041850e021448d001040c⟩
  | ⟨1, _⟩ => ⟨0x94e951a90e14188cd931688d121498f161cb832c08a81280080c10109af569dba36c89aa1688182c50919cf971ebc3ad0aac1a90284c91129efd79fbe3ed8bae1e98386cd19396ed59b92e54998edd3978ad5295⟩
  | ⟨2, _⟩ => ⟨0x3e78e9c5eb96ac7ef9ebc9f3a6cc1e3868c36695aa76ea5cabf7aedc162848832614a872e24c8b76acd80e182842e593a66eda3c6af5aad406080802a512a46ad22c4a74a8d0264889046890a066c98b0870a0c0⟩

theorem wholeTurn_isCanon : ∀ a : Fin 3, (wholeTurn a).IsCanon := by decide +kernel

theorem wholeTurn_eq_layers :
    ∀ a : Fin 3,
      wholeTurn a = ((layerTurn a 0).comp (layerTurn a 1)).comp ((layerTurn a 2).comp (layerTurn a 3)) := by
  decide +kernel

theorem wholeTurn_pow4 : ∀ a : Fin 3, (wholeTurn a).pow 4 = Perm.id := by decide +kernel

/-- Proper whole-cube rotations `O`: generated inductively by the three 90-degree whole-cube turns. -/
inductive InRot : Perm → Prop
  | id : InRot Perm.id
  | step (a : Fin 3) {r : Perm} : InRot r → InRot (r.comp (wholeTurn a))

theorem inRot_isCanon {r : Perm} (hr : InRot r) : r.IsCanon := by
  cases hr with
  | id => exact Perm.isCanon_id
  | step _ _ => exact Perm.isCanon_comp _ _

theorem inRot_comp {r1 r2 : Perm} (h1 : InRot r1) (h2 : InRot r2) : InRot (r1.comp r2) := by
  induction h2 with
  | id => rw [Perm.comp_id (inRot_isCanon h1)]; exact h1
  | step a _ ih => rw [← Perm.comp_assoc]; exact InRot.step a ih

theorem inRot_wholeTurn (a : Fin 3) : InRot (wholeTurn a) := by
  have := InRot.step a InRot.id
  rwa [Perm.id_comp (wholeTurn_isCanon a)] at this

theorem inRot_inv {r : Perm} (hr : InRot r) :
    ∃ r', InRot r' ∧ r.comp r' = Perm.id ∧ r'.comp r = Perm.id := by
  induction hr with
  | id => exact ⟨Perm.id, InRot.id, Perm.id_comp Perm.isCanon_id, Perm.id_comp Perm.isCanon_id⟩
  | @step a r0 hr0 ih =>
    obtain ⟨r', hr', hrr', hr'r⟩ := ih
    let wa3 := (wholeTurn a).pow 3
    have hwa3 : InRot wa3 := by
      have hwa := inRot_wholeTurn a
      exact inRot_comp hwa (inRot_comp hwa (by simpa [Perm.pow, Perm.comp_id (wholeTurn_isCanon a)] using hwa))
    have hwa_r : (wholeTurn a).comp wa3 = Perm.id := wholeTurn_pow4 a
    have hwa_l : wa3.comp (wholeTurn a) = Perm.id := by
      have h := wholeTurn_pow4 a
      rw [show (4 : Nat) = 3 + 1 by rfl, Perm.pow_add (wholeTurn_isCanon a)] at h
      simpa [wa3, Perm.pow, Perm.comp_id (wholeTurn_isCanon a)] using h
    refine ⟨wa3.comp r', inRot_comp hwa3 hr', ?_, ?_⟩
    · calc (r0.comp (wholeTurn a)).comp (wa3.comp r')
        = r0.comp (((wholeTurn a).comp wa3).comp r') := by simp [Perm.comp_assoc]
        _ = r0.comp r' := by rw [hwa_r, Perm.id_comp (inRot_isCanon hr')]
        _ = Perm.id := hrr'
    · calc (wa3.comp r').comp (r0.comp (wholeTurn a))
        = wa3.comp ((r'.comp r0).comp (wholeTurn a)) := by simp [Perm.comp_assoc]
        _ = wa3.comp (wholeTurn a) := by rw [hr'r, Perm.id_comp (wholeTurn_isCanon a)]
        _ = Perm.id := hwa_l

def rotWords : List (List (Fin 3)) :=
  let bases : List (List (Fin 3)) := [
    [], [1], [1, 1], [1, 1, 1], [2], [2, 2, 2]
  ]
  let spins : List (List (Fin 3)) := [
    [], [0], [0, 0], [0, 0, 0]
  ]
  bases.flatMap fun b => spins.map fun s => b ++ s

def evalWholeWord : List (Fin 3) → Perm
  | [] => Perm.id
  | a :: rest => (evalWholeWord rest).comp (wholeTurn a)

def rotations : List Perm := rotWords.map evalWholeWord

theorem rotations_length : rotations.length = 24 := by decide +kernel
theorem id_mem_rotations : Perm.id ∈ rotations := by decide +kernel
theorem rotations_closed_wholeTurn :
    ∀ r ∈ rotations, ∀ a : Fin 3, r.comp (wholeTurn a) ∈ rotations := by
  decide +kernel

theorem mem_rotations_of_inRot {r : Perm} (hr : InRot r) : r ∈ rotations := by
  induction hr with
  | id => exact id_mem_rotations
  | step a _ ih => exact rotations_closed_wholeTurn _ ih a

/-- A cube state is solved iff it is a proper whole-cube rotation of `solved`. -/
def IsSolved (s : CubeState) : Prop :=
  ∃ r, InRot r ∧ s = act r solved

/-- Physical reachability by arbitrary sequences of basic layer quarter-turns. -/
inductive Reachable : CubeState → Prop
  | solved : Reachable solved
  | step (a : Fin 3) (l : Fin 4) {s : CubeState} : Reachable s → Reachable (act (layerTurn a l) s)

/-- Subgroup of permutations generated by the 12 basic layer quarter-turns. -/
inductive InFullGroup : Perm → Prop
  | id : InFullGroup Perm.id
  | step (a : Fin 3) (l : Fin 4) {p : Perm} : InFullGroup p → InFullGroup (p.comp (layerTurn a l))

theorem reachable_of_inFullGroup {p : Perm} (hp : InFullGroup p) : Reachable (act p solved) := by
  induction hp with
  | id => rw [act_id]; exact Reachable.solved
  | step a l _ ih =>
    rw [act_comp]
    exact Reachable.step a l ih

/-- Anchored subgroup: generated by layers 1, 2, 3 (fixing corner 0). -/
inductive InAnchored : Perm → Prop
  | id : InAnchored Perm.id
  | step (a : Fin 3) (l : Fin 3) {p : Perm} :
      InAnchored p → InAnchored (p.comp (layerTurn a ⟨l.val + 1, by omega⟩))

theorem inAnchored_isCanon {p : Perm} (hp : InAnchored p) : p.IsCanon := by
  cases hp with
  | id => exact Perm.isCanon_id
  | step _ _ _ => exact Perm.isCanon_comp _ _

theorem inFullGroup_of_inAnchored {p : Perm} (hp : InAnchored p) : InFullGroup p := by
  induction hp with
  | id => exact InFullGroup.id
  | step a l _ ih => exact InFullGroup.step a ⟨l.val + 1, by omega⟩ ih

theorem inAnchored_comp {p q : Perm} (hp : InAnchored p) (hq : InAnchored q) :
    InAnchored (p.comp q) := by
  induction hq with
  | id => rw [Perm.comp_id (inAnchored_isCanon hp)]; exact hp
  | step a l _ ih => rw [← Perm.comp_assoc]; exact InAnchored.step a l ih

theorem inAnchored_pow {p : Perm} (hp : InAnchored p) (n : Nat) : InAnchored (p.pow n) := by
  induction n with
  | zero => exact InAnchored.id
  | succ k ih => exact inAnchored_comp hp ih

/-- Every `layerTurn a 0` is a whole-cube rotation times anchored layer turns. -/
def ancLayer0 (a : Fin 3) : Perm :=
  ((layerTurn a 1).pow 3).comp (((layerTurn a 2).pow 3).comp ((layerTurn a 3).pow 3))

theorem layerTurn_zero_eq : ∀ a : Fin 3, layerTurn a 0 = (wholeTurn a).comp (ancLayer0 a) := by
  decide +kernel

theorem ancLayer0_inAnchored (a : Fin 3) : InAnchored (ancLayer0 a) := by
  unfold ancLayer0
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
  exact inAnchored_comp (inAnchored_pow h1 3) (inAnchored_comp (inAnchored_pow h2 3) (inAnchored_pow h3 3))

/-- Corner 0 places: the three stickers of the anchor corner (layer 0, 0, 0). -/
def corner0Places : List Place :=
  (List.finRange 96).filter fun i =>
    let c := placeCoord i
    coordLayer c 0 == 0 && coordLayer c 1 == 0 && coordLayer c 2 == 0

theorem layerTurn_anc_fixes_corner0 :
    ∀ (a : Fin 3) (l : Fin 3) (j : Place), j ∈ corner0Places →
      (layerTurn a ⟨l.val + 1, by omega⟩).apply j = j := by
  decide +kernel

theorem anchored_fixes_corner0 {p : Perm} (hp : InAnchored p) :
    ∀ i ∈ corner0Places, p.apply i = i := by
  induction hp with
  | id => intro i _; exact Perm.apply_id i
  | step a l _ ih =>
    intro i hi
    rw [Perm.apply_comp, layerTurn_anc_fixes_corner0 a l i hi]
    exact ih i hi

theorem rot_fixes_corner0_colors :
    ∀ r ∈ rotations, (∀ i ∈ corner0Places, homeColor (r.apply i) = homeColor i) → r = Perm.id := by
  decide +kernel

/-- Rigidity lemma: if two anchored permutations produce the same physical sticker state
    up to a whole-cube rotation `r ∈ O`, then `r = Perm.id`. -/
theorem anchored_rot_rigidity {p q r : Perm} (hp : InAnchored p) (hq : InAnchored q)
    (hr : InRot r) (heq : act p solved = act (r.comp q) solved) : r = Perm.id := by
  apply rot_fixes_corner0_colors r (mem_rotations_of_inRot hr)
  intro i hi
  have h1 := congrFun heq i
  simp only [act, solved, Perm.apply_comp] at h1
  rw [anchored_fixes_corner0 hp i hi, anchored_fixes_corner0 hq i hi] at h1
  exact h1.symm

end Rubik4x4
