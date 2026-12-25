import Rubik4x4.Q5103Ops0
import Rubik4x4.Q5103Ops1
import Rubik4x4.Q5103Ops2

/-!
# Kernel-Verified Lower Bound `G_SSQTM(4) ≥ 38` (`Q_5103` Corner Quotient)

Zero `sorry`, zero `admit`, zero `native_decide`.
Proves `∃ s : CubeState, Reachable s ∧ ¬ SolvableIn Metric.SSQTM 37 s`
using the 5,103-class corner quotient `Q_5103 = Fin 7 × Fin 729` (fiber `H = 720` via `S_6`
Schreier-Sims tower) and exact packed-`Nat` canonical-word DP at even SSQTM cost `≤ 36`.
-/

namespace Rubik4x4.KernelSSQTM38

open Rubik4x4

def stepA0 (x : Vec7) : Vec7 :=
  ⟨twStep0 x.v0, twStep0 x.v1, twStep0 x.v2,
   twStep0 x.v5, twStep0 x.v3, twStep0 x.v6, twStep0 x.v4⟩

def stepA1 (x : Vec7) : Vec7 :=
  ⟨twStep1 x.v0, twStep1 x.v2, twStep1 x.v6,
   twStep1 x.v3, twStep1 x.v4, twStep1 x.v1, twStep1 x.v5⟩

def stepA2 (x : Vec7) : Vec7 :=
  ⟨twStep2 x.v4, twStep2 x.v1, twStep2 x.v0,
   twStep2 x.v3, twStep2 x.v6, twStep2 x.v5, twStep2 x.v2⟩

def stepA (a : Fin 3) : Vec7 → Vec7 :=
  match a with | ⟨0, _⟩ => stepA0 | ⟨1, _⟩ => stepA1 | ⟨2, _⟩ => stepA2

theorem stepA0_coord (x : Vec7) (p : Fin 7) :
    (stepA0 x).coord p = twStep0 (x.coord (genCPos 0 p)) := by
  rcases p with ⟨v, hv⟩
  match v with
  | 0 => change twStep0 x.v0 = twStep0 (x.coord (genCPos 0 0)); rw [genCPos_vals0.1]; rfl
  | 1 => change twStep0 x.v1 = twStep0 (x.coord (genCPos 0 1)); rw [genCPos_vals0.2.1]; rfl
  | 2 => change twStep0 x.v2 = twStep0 (x.coord (genCPos 0 2)); rw [genCPos_vals0.2.2.1]; rfl
  | 3 => change twStep0 x.v5 = twStep0 (x.coord (genCPos 0 3)); rw [genCPos_vals0.2.2.2.1]; rfl
  | 4 => change twStep0 x.v3 = twStep0 (x.coord (genCPos 0 4)); rw [genCPos_vals0.2.2.2.2.1]; rfl
  | 5 => change twStep0 x.v6 = twStep0 (x.coord (genCPos 0 5)); rw [genCPos_vals0.2.2.2.2.2.1]; rfl
  | 6 => change twStep0 x.v4 = twStep0 (x.coord (genCPos 0 6)); rw [genCPos_vals0.2.2.2.2.2.2]; rfl

theorem stepA1_coord (x : Vec7) (p : Fin 7) :
    (stepA1 x).coord p = twStep1 (x.coord (genCPos 1 p)) := by
  rcases p with ⟨v, hv⟩
  match v with
  | 0 => change twStep1 x.v0 = twStep1 (x.coord (genCPos 1 0)); rw [genCPos_vals1.1]; rfl
  | 1 => change twStep1 x.v2 = twStep1 (x.coord (genCPos 1 1)); rw [genCPos_vals1.2.1]; rfl
  | 2 => change twStep1 x.v6 = twStep1 (x.coord (genCPos 1 2)); rw [genCPos_vals1.2.2.1]; rfl
  | 3 => change twStep1 x.v3 = twStep1 (x.coord (genCPos 1 3)); rw [genCPos_vals1.2.2.2.1]; rfl
  | 4 => change twStep1 x.v4 = twStep1 (x.coord (genCPos 1 4)); rw [genCPos_vals1.2.2.2.2.1]; rfl
  | 5 => change twStep1 x.v1 = twStep1 (x.coord (genCPos 1 5)); rw [genCPos_vals1.2.2.2.2.2.1]; rfl
  | 6 => change twStep1 x.v5 = twStep1 (x.coord (genCPos 1 6)); rw [genCPos_vals1.2.2.2.2.2.2]; rfl

theorem stepA2_coord (x : Vec7) (p : Fin 7) :
    (stepA2 x).coord p = twStep2 (x.coord (genCPos 2 p)) := by
  rcases p with ⟨v, hv⟩
  match v with
  | 0 => change twStep2 x.v4 = twStep2 (x.coord (genCPos 2 0)); rw [genCPos_vals2.1]; rfl
  | 1 => change twStep2 x.v1 = twStep2 (x.coord (genCPos 2 1)); rw [genCPos_vals2.2.1]; rfl
  | 2 => change twStep2 x.v0 = twStep2 (x.coord (genCPos 2 2)); rw [genCPos_vals2.2.2.1]; rfl
  | 3 => change twStep2 x.v3 = twStep2 (x.coord (genCPos 2 3)); rw [genCPos_vals2.2.2.2.1]; rfl
  | 4 => change twStep2 x.v6 = twStep2 (x.coord (genCPos 2 4)); rw [genCPos_vals2.2.2.2.2.1]; rfl
  | 5 => change twStep2 x.v5 = twStep2 (x.coord (genCPos 2 5)); rw [genCPos_vals2.2.2.2.2.2.1]; rfl
  | 6 => change twStep2 x.v2 = twStep2 (x.coord (genCPos 2 6)); rw [genCPos_vals2.2.2.2.2.2.2]; rfl

theorem stepA_rep (a : Fin 3) {x : Vec7} {f : Q5103 → Nat} {B : Nat}
    (hx : x.Represents f B) :
    (stepA a x).Represents (fun q => f (invStepQ5103 a q)) B := by
  match a with
  | ⟨0, _⟩ =>
    refine ⟨fun p => ?_, fun ⟨p, t⟩ => ?_⟩
    · rw [show stepA ⟨0, _⟩ x = stepA0 x from rfl, stepA0_coord]; exact (twStep0_sound _).1
    · change getSlot W5103 ((stepA0 x).coord p) t.val = f (invStepQ5103 0 (p, t)) ∧ _
      rw [stepA0_coord, (twStep0_sound _).2 t]
      exact hx.2 (invStepQ5103 0 (p, t))
  | ⟨1, _⟩ =>
    refine ⟨fun p => ?_, fun ⟨p, t⟩ => ?_⟩
    · rw [show stepA ⟨1, _⟩ x = stepA1 x from rfl, stepA1_coord]; exact (twStep1_sound _).1
    · change getSlot W5103 ((stepA1 x).coord p) t.val = f (invStepQ5103 1 (p, t)) ∧ _
      rw [stepA1_coord, (twStep1_sound _).2 t]
      exact hx.2 (invStepQ5103 1 (p, t))
  | ⟨2, _⟩ =>
    refine ⟨fun p => ?_, fun ⟨p, t⟩ => ?_⟩
    · rw [show stepA ⟨2, _⟩ x = stepA2 x from rfl, stepA2_coord]; exact (twStep2_sound _).1
    · change getSlot W5103 ((stepA2 x).coord p) t.val = f (invStepQ5103 2 (p, t)) ∧ _
      rw [stepA2_coord, (twStep2_sound _).2 t]
      exact hx.2 (invStepQ5103 2 (p, t))

def applyAxis (step : Vec7 → Vec7) (eb1 eb2 eb3 eb4 : Vec7) : Vec7 :=
  let q0 := (eb1.scale 4).add ((eb2.scale 6).add ((eb3.scale 4).add eb4))
  let q1 := (eb1.scale 2).add ((eb2.scale 6).add ((eb3.scale 6).add (eb4.scale 2)))
  let q2 := (eb2.scale 4).add ((eb3.scale 8).add (eb4.scale 4))
  q0.add (step (q1.add (step (q2.add (step q1)))))

theorem ssqtm_blockCount_vals :
    blockCount Metric.SSQTM 1 0 = 4 ∧ blockCount Metric.SSQTM 2 0 = 6 ∧
    blockCount Metric.SSQTM 3 0 = 4 ∧ blockCount Metric.SSQTM 4 0 = 1 ∧
    blockCount Metric.SSQTM 1 1 = 2 ∧ blockCount Metric.SSQTM 2 1 = 6 ∧
    blockCount Metric.SSQTM 3 1 = 6 ∧ blockCount Metric.SSQTM 4 1 = 2 ∧
    blockCount Metric.SSQTM 1 2 = 0 ∧ blockCount Metric.SSQTM 2 2 = 4 ∧
    blockCount Metric.SSQTM 3 2 = 8 ∧ blockCount Metric.SSQTM 4 2 = 4 ∧
    blockCount Metric.SSQTM 1 3 = 2 ∧ blockCount Metric.SSQTM 2 3 = 6 ∧
    blockCount Metric.SSQTM 3 3 = 6 ∧ blockCount Metric.SSQTM 4 3 = 2 := by
  decide +kernel

theorem dpEnd_ssqtm_eq (m : Nat) (a : Fin 3) (q : Q5103) :
    let av := fun k q' => if k ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - k) a q' else 0
    let fq0 := fun q' => 4 * av 0 q' + (6 * av 1 q' + (4 * av 2 q' + av 3 q'))
    let fq1 := fun q' => 2 * av 0 q' + (6 * av 1 q' + (6 * av 2 q' + 2 * av 3 q'))
    let fq2 := fun q' => 4 * av 1 q' + (8 * av 2 q' + 4 * av 3 q')
    dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) a q =
      fq0 q + (fq1 (invStepQ5103 a q) + (fq2 (invStepQ5103 a (invStepQ5103 a q)) +
        fq1 (invStepQ5103 a (invStepQ5103 a (invStepQ5103 a q))))) := by
  intro av fq0 fq1 fq2
  unfold dpEnd
  simp only [sumFin, iterateN]
  have hbc := ssqtm_blockCount_vals
  dsimp only [fq0, fq1, fq2, av]
  rw [hbc.1, hbc.2.1, hbc.2.2.1, hbc.2.2.2.1,
      hbc.2.2.2.2.1, hbc.2.2.2.2.2.1, hbc.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.1,
      hbc.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.2.2.1,
      hbc.2.2.2.2.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have h0 : (1 ≤ m + 1) ↔ (0 ≤ m) := by omega
  have h1 : (2 ≤ m + 1) ↔ (1 ≤ m) := by omega
  have h2 : (3 ≤ m + 1) ↔ (2 ≤ m) := by omega
  have h3 : (4 ≤ m + 1) ↔ (3 ≤ m) := by omega
  have hs0 : m + 1 - 1 = m - 0 := by omega
  have hs1 : m + 1 - 2 = m - 1 := by omega
  have hs2 : m + 1 - 3 = m - 2 := by omega
  have hs3 : m + 1 - 4 = m - 3 := by omega
  by_cases c1 : 1 ≤ m <;> by_cases c2 : 2 ≤ m <;> by_cases c3 : 3 ≤ m <;>
    simp only [h0, h1, h2, h3, hs0, hs1, hs2, hs3, c1, c2, c3, Nat.zero_le, ↓reduceIte] <;> omega

structure State where
  b1_0 : Vec7
  b1_1 : Vec7
  b1_2 : Vec7
  b2_0 : Vec7
  b2_1 : Vec7
  b2_2 : Vec7
  b3_0 : Vec7
  b3_1 : Vec7
  b3_2 : Vec7
  b4_0 : Vec7
  b4_1 : Vec7
  b4_2 : Vec7
  weven : Vec7

def initVec : Vec7 := ⟨0, 1, 0, 0, 0, 0, 0⟩
def initState : State :=
  ⟨initVec, initVec, initVec, Vec7.zero, Vec7.zero, Vec7.zero, Vec7.zero, Vec7.zero, Vec7.zero, Vec7.zero, Vec7.zero, Vec7.zero, initVec⟩

def runLoopGen (s0 s1 s2 : Vec7 → Vec7) : Nat → Nat → State → State
  | 0, _, st => st
  | n + 1, m, st =>
    let e0 := applyAxis s0 st.b1_0 st.b2_0 st.b3_0 st.b4_0
    let e1 := applyAxis s1 st.b1_1 st.b2_1 st.b3_1 st.b4_1
    let e2 := applyAxis s2 st.b1_2 st.b2_2 st.b3_2 st.b4_2
    let nb0 := e1.add e2
    let nb1 := e0.add e2
    let nb2 := e0.add e1
    let nw := if m % 2 == 0 then st.weven.add (e0.add (e1.add e2)) else st.weven
    runLoopGen s0 s1 s2 n (m + 1) ⟨nb0, nb1, nb2, st.b1_0, st.b1_1, st.b1_2, st.b2_0, st.b2_1, st.b2_2, st.b3_0, st.b3_1, st.b3_2, nw⟩

def runLoop (n m : Nat) (st : State) : State := runLoopGen stepA0 stepA1 stepA2 n m st

structure BState where
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  nw : Nat

def bStep (m : Nat) (bs : BState) : BState :=
  let q0 := 4 * bs.b1 + (6 * bs.b2 + (4 * bs.b3 + bs.b4))
  let q1 := 2 * bs.b1 + (6 * bs.b2 + (6 * bs.b3 + 2 * bs.b4))
  let q2 := 4 * bs.b2 + (8 * bs.b3 + 4 * bs.b4)
  let e := q0 + (q1 + (q2 + q1))
  let nb := e + e
  let nw' := if m % 2 == 0 then bs.nw + (e + (e + e)) else bs.nw
  ⟨nb, bs.b1, bs.b2, bs.b3, nw'⟩

def bLoop : Nat → Nat → BState → BState
  | 0, _, bs => bs
  | n + 1, m, bs => bLoop n (m + 1) (bStep m bs)

def bSafe : Nat → Nat → BState → Bool
  | 0, _, _ => true
  | n + 1, m, bs =>
    let bs' := bStep m bs
    (bs'.b1 < 2 ^ W5103) && (bs'.nw < 2 ^ W5103) && bSafe n (m + 1) bs'

theorem bSafe_36 : bSafe 36 1 ⟨1, 0, 0, 0, 1⟩ = true := by decide +kernel

def StateInv (m : Nat) (st : State) (bs : BState) : Prop :=
  let av := fun k a q => if k ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - k) a q else 0
  st.b1_0.Represents (av 0 0) bs.b1 ∧ st.b1_1.Represents (av 0 1) bs.b1 ∧ st.b1_2.Represents (av 0 2) bs.b1 ∧
  st.b2_0.Represents (av 1 0) bs.b2 ∧ st.b2_1.Represents (av 1 1) bs.b2 ∧ st.b2_2.Represents (av 1 2) bs.b2 ∧
  st.b3_0.Represents (av 2 0) bs.b3 ∧ st.b3_1.Represents (av 2 1) bs.b3 ∧ st.b3_2.Represents (av 2 2) bs.b3 ∧
  st.b4_0.Represents (av 3 0) bs.b4 ∧ st.b4_1.Represents (av 3 1) bs.b4 ∧ st.b4_2.Represents (av 3 2) bs.b4 ∧
  st.weven.Represents (dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 m) bs.nw

theorem initVec_rep : initVec.Represents (fun q => if q == q0_5103 then 1 else 0) 1 := by
  have hpow : 1 < 2 ^ (729 * W5103) :=
    Nat.lt_of_lt_of_le (by omega : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by decide))
  refine ⟨fun p => ?_, fun ⟨p, t⟩ => ?_⟩
  · rcases p with ⟨v, hv⟩
    match v with
    | 0 | 2 | 3 | 4 | 5 | 6 => change 0 < 2 ^ (729 * W5103); omega
    | 1 => change 1 < 2 ^ (729 * W5103); omega
  · rcases p with ⟨v, hv⟩
    match v with
    | 1 =>
      have hp1 : (⟨1, hv⟩ : Fin 7) = 1 := rfl
      rw [hp1]
      change getSlot W5103 1 t.val = (if ((1, t) : Q5103) == (1, 0) then 1 else 0) ∧
             (if ((1, t) : Q5103) == (1, 0) then 1 else 0) ≤ 1
      cases ht : t.val with
      | zero =>
        have ht0 : t = 0 := Fin.ext ht
        subst ht0
        exact ⟨by decide +kernel, by decide⟩
      | succ r =>
        have htne : t ≠ 0 := fun h => by rw [h] at ht; simp at ht
        have hshift : 1 >>> ((r + 1) * W5103) = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          apply Nat.div_eq_of_lt
          have h1 : 1 < 2 ^ 1 := by decide
          exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by dsimp [W5103]; omega))
        refine ⟨?_, by split <;> omega⟩
        unfold getSlot; rw [hshift]; simp [htne]
    | 0 | 2 | 3 | 4 | 5 | 6 =>
      have hne : ((⟨_, hv⟩, t) : Q5103) ≠ q0_5103 := fun h => by
        have := congrArg (fun x : Q5103 => x.1.val) h; dsimp [q0_5103] at this; omega
      have hbeq : (((⟨_, hv⟩, t) : Q5103) == q0_5103) = false := beq_false_of_ne hne
      have hc0 : initVec.coord ⟨_, hv⟩ = 0 := rfl
      refine ⟨?_, by dsimp only; rw [hbeq]; simp⟩
      dsimp only; rw [hc0, hbeq]; unfold getSlot; simp

theorem initState_inv : StateInv 0 initState ⟨1, 0, 0, 0, 1⟩ := by
  have hav0 : ∀ a : Fin 3, (fun q => if 0 ≤ 0 then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (0 - 0) a q else 0) =
      (fun q => if q == q0_5103 then 1 else 0) := fun a => by funext q; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; unfold dpAvail; rfl
  have havK : ∀ k, 0 < k → ∀ a : Fin 3,
      (fun q => if k ≤ 0 then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (0 - k) a q else 0) = (fun _ => 0) := by
    intro k hk a; funext q; simp [Nat.not_le.mpr hk]
  have hev0 : dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 0 = (fun q => if q == q0_5103 then 1 else 0) := by
    funext q; unfold dpEvenTotal sumFin; simp
  unfold StateInv initState
  dsimp only
  rw [hav0 0, hav0 1, hav0 2, havK 1 (by omega) 0, havK 1 (by omega) 1, havK 1 (by omega) 2,
      havK 2 (by omega) 0, havK 2 (by omega) 1, havK 2 (by omega) 2,
      havK 3 (by omega) 0, havK 3 (by omega) 1, havK 3 (by omega) 2, hev0]
  exact ⟨initVec_rep, initVec_rep, initVec_rep,
         Vec7.zero_rep, Vec7.zero_rep, Vec7.zero_rep,
         Vec7.zero_rep, Vec7.zero_rep, Vec7.zero_rep,
         Vec7.zero_rep, Vec7.zero_rep, Vec7.zero_rep, initVec_rep⟩

theorem applyAxis_rep (m : Nat) (a : Fin 3) (step : Vec7 → Vec7)
    (hstep : ∀ {x : Vec7} {f : Q5103 → Nat} {B : Nat}, x.Represents f B →
      (step x).Represents (fun q => f (invStepQ5103 a q)) B)
    (eb1 eb2 eb3 eb4 : Vec7) (bs : BState)
    (h1 : eb1.Represents (fun q => if 0 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 0) a q else 0) bs.b1)
    (h2 : eb2.Represents (fun q => if 1 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 1) a q else 0) bs.b2)
    (h3 : eb3.Represents (fun q => if 2 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 2) a q else 0) bs.b3)
    (h4 : eb4.Represents (fun q => if 3 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 3) a q else 0) bs.b4)
    (hE : (4 * bs.b1 + (6 * bs.b2 + (4 * bs.b3 + bs.b4))) +
          ((2 * bs.b1 + (6 * bs.b2 + (6 * bs.b3 + 2 * bs.b4))) +
          ((4 * bs.b2 + (8 * bs.b3 + 4 * bs.b4)) +
           (2 * bs.b1 + (6 * bs.b2 + (6 * bs.b3 + 2 * bs.b4))))) < 2 ^ W5103) :
    (applyAxis step eb1 eb2 eb3 eb4).Represents
      (dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) a)
      ((4 * bs.b1 + (6 * bs.b2 + (4 * bs.b3 + bs.b4))) +
       ((2 * bs.b1 + (6 * bs.b2 + (6 * bs.b3 + 2 * bs.b4))) +
       ((4 * bs.b2 + (8 * bs.b3 + 4 * bs.b4)) +
        (2 * bs.b1 + (6 * bs.b2 + (6 * bs.b3 + 2 * bs.b4)))))) := by
  have hq0 := Vec7.add_rep (Vec7.scale_rep 4 h1 (by omega))
    (Vec7.add_rep (Vec7.scale_rep 6 h2 (by omega))
      (Vec7.add_rep (Vec7.scale_rep 4 h3 (by omega)) h4 (by omega)) (by omega)) (by omega)
  have hq1 := Vec7.add_rep (Vec7.scale_rep 2 h1 (by omega))
    (Vec7.add_rep (Vec7.scale_rep 6 h2 (by omega))
      (Vec7.add_rep (Vec7.scale_rep 6 h3 (by omega)) (Vec7.scale_rep 2 h4 (by omega)) (by omega)) (by omega)) (by omega)
  have hq2 := Vec7.add_rep (Vec7.scale_rep 4 h2 (by omega))
    (Vec7.add_rep (Vec7.scale_rep 8 h3 (by omega)) (Vec7.scale_rep 4 h4 (by omega)) (by omega)) (by omega)
  have hs1 := hstep hq1
  have hs2 := hstep (Vec7.add_rep hq2 hs1 (by omega))
  have hs3 := hstep (Vec7.add_rep hq1 hs2 (by omega))
  have htot := Vec7.add_rep hq0 hs3 hE
  have heq : (fun q =>
      (4 * (if 0 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 0) a q else 0) +
       (6 * (if 1 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 1) a q else 0) +
       (4 * (if 2 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 2) a q else 0) +
            (if 3 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 3) a q else 0)))) +
      ((2 * (if 0 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 0) a (invStepQ5103 a q) else 0) +
       (6 * (if 1 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 1) a (invStepQ5103 a q) else 0) +
       (6 * (if 2 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 2) a (invStepQ5103 a q) else 0) +
        2 * (if 3 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 3) a (invStepQ5103 a q) else 0)))) +
       ((4 * (if 1 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 1) a (invStepQ5103 a (invStepQ5103 a q)) else 0) +
        (8 * (if 2 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 2) a (invStepQ5103 a (invStepQ5103 a q)) else 0) +
         4 * (if 3 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 3) a (invStepQ5103 a (invStepQ5103 a q)) else 0))) +
        (2 * (if 0 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 0) a (invStepQ5103 a (invStepQ5103 a (invStepQ5103 a q))) else 0) +
        (6 * (if 1 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 1) a (invStepQ5103 a (invStepQ5103 a (invStepQ5103 a q))) else 0) +
        (6 * (if 2 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 2) a (invStepQ5103 a (invStepQ5103 a (invStepQ5103 a q))) else 0) +
         2 * (if 3 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - 3) a (invStepQ5103 a (invStepQ5103 a (invStepQ5103 a q))) else 0))))))) =
      dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) a := by
    funext q; exact (dpEnd_ssqtm_eq m a q).symm
  rw [heq] at htot
  exact htot

theorem dpEvenTotal_succ (m : Nat) (q : Q5103) :
    dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 (m + 1) q =
      if (m + 1) % 2 == 0 then
        dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 m q +
          (dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 0 q +
           (dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 1 q +
            dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 2 q))
      else dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 m q := by
  unfold dpEvenTotal
  simp only [sumFin]
  by_cases hpar : ((m + 1) % 2 == 0) = true <;> simp only [hpar, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem runLoopGen_inv (s0 s1 s2 : Vec7 → Vec7)
    (hs0 : ∀ {x : Vec7} {f : Q5103 → Nat} {B : Nat}, x.Represents f B → (s0 x).Represents (fun q => f (invStepQ5103 0 q)) B)
    (hs1 : ∀ {x : Vec7} {f : Q5103 → Nat} {B : Nat}, x.Represents f B → (s1 x).Represents (fun q => f (invStepQ5103 1 q)) B)
    (hs2 : ∀ {x : Vec7} {f : Q5103 → Nat} {B : Nat}, x.Represents f B → (s2 x).Represents (fun q => f (invStepQ5103 2 q)) B) :
    ∀ (n m : Nat) (st : State) (bs : BState),
    StateInv m st bs → bSafe n (m + 1) bs = true →
    StateInv (m + n) (runLoopGen s0 s1 s2 n (m + 1) st) (bLoop n (m + 1) bs) := by
  intro n
  induction n with
  | zero => intro m st bs hinv _; exact hinv
  | succ k ih =>
    intro m st bs hinv hsafe
    unfold bSafe at hsafe
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsafe
    obtain ⟨⟨hb1_lt, hnw_lt⟩, hsafe_next⟩ := hsafe
    obtain ⟨h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41, h42, hwev⟩ := hinv
    let q0 := 4 * bs.b1 + (6 * bs.b2 + (4 * bs.b3 + bs.b4))
    let q1 := 2 * bs.b1 + (6 * bs.b2 + (6 * bs.b3 + 2 * bs.b4))
    let q2 := 4 * bs.b2 + (8 * bs.b3 + 4 * bs.b4)
    let eB := q0 + (q1 + (q2 + q1))
    have hE_lt : eB < 2 ^ W5103 := by dsimp [bStep] at hb1_lt; dsimp [eB, q0, q1, q2]; omega
    have he0 := applyAxis_rep m 0 s0 hs0 st.b1_0 st.b2_0 st.b3_0 st.b4_0 bs h10 h20 h30 h40 hE_lt
    have he1 := applyAxis_rep m 1 s1 hs1 st.b1_1 st.b2_1 st.b3_1 st.b4_1 bs h11 h21 h31 h41 hE_lt
    have he2 := applyAxis_rep m 2 s2 hs2 st.b1_2 st.b2_2 st.b3_2 st.b4_2 bs h12 h22 h32 h42 hE_lt
    have hnb0 := Vec7.add_rep he1 he2 (by dsimp [bStep] at hb1_lt; omega)
    have hnb1 := Vec7.add_rep he0 he2 (by dsimp [bStep] at hb1_lt; omega)
    have hnb2 := Vec7.add_rep he0 he1 (by dsimp [bStep] at hb1_lt; omega)
    have hnw : (if (m + 1) % 2 == 0 then st.weven.add ((applyAxis s0 st.b1_0 st.b2_0 st.b3_0 st.b4_0).add
        ((applyAxis s1 st.b1_1 st.b2_1 st.b3_1 st.b4_1).add (applyAxis s2 st.b1_2 st.b2_2 st.b3_2 st.b4_2)))
        else st.weven).Represents (dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 (m + 1)) (bStep (m + 1) bs).nw := by
      dsimp [bStep] at hnw_lt ⊢
      cases hpar : ((m + 1) % 2 == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 (m + 1) =
            dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 m := by
          funext q; rw [dpEvenTotal_succ, hpar]; rfl
        rw [heq]; exact hwev
      · simp only [hpar, ↓reduceIte] at hnw_lt ⊢
        have hsum3 := Vec7.add_rep he0 (Vec7.add_rep he1 he2 (by omega)) (by omega)
        have hadd := Vec7.add_rep hwev hsum3 hnw_lt
        have heq : (fun q => dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 m q +
            (dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 0 q +
             (dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 1 q +
              dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 2 q))) =
            dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 (m + 1) := by
          funext q; rw [dpEvenTotal_succ, hpar]; rfl
        rw [heq] at hadd; exact hadd
    have hshift : ∀ (k0 : Nat) (a : Fin 3),
        (fun q => if k0 ≤ m then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m - k0) a q else 0) =
        (fun q => if k0 + 1 ≤ m + 1 then dpAvail Metric.SSQTM q0_5103 invStepQ5103 ((m + 1) - (k0 + 1)) a q else 0) := by
      intro k0 a; funext q
      have hiff : (k0 ≤ m) ↔ (k0 + 1 ≤ m + 1) := by omega
      have hsub : m - k0 = (m + 1) - (k0 + 1) := by omega
      simp only [hiff, hsub]
    have hstep_inv : StateInv (m + 1)
        ⟨(applyAxis s1 st.b1_1 st.b2_1 st.b3_1 st.b4_1).add (applyAxis s2 st.b1_2 st.b2_2 st.b3_2 st.b4_2),
         (applyAxis s0 st.b1_0 st.b2_0 st.b3_0 st.b4_0).add (applyAxis s2 st.b1_2 st.b2_2 st.b3_2 st.b4_2),
         (applyAxis s0 st.b1_0 st.b2_0 st.b3_0 st.b4_0).add (applyAxis s1 st.b1_1 st.b2_1 st.b3_1 st.b4_1),
         st.b1_0, st.b1_1, st.b1_2, st.b2_0, st.b2_1, st.b2_2, st.b3_0, st.b3_1, st.b3_2,
         if (m + 1) % 2 == 0 then st.weven.add ((applyAxis s0 st.b1_0 st.b2_0 st.b3_0 st.b4_0).add
           ((applyAxis s1 st.b1_1 st.b2_1 st.b3_1 st.b4_1).add (applyAxis s2 st.b1_2 st.b2_2 st.b3_2 st.b4_2)))
         else st.weven⟩ (bStep (m + 1) bs) := by
      unfold StateInv; dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnw⟩
      · have hfn : (fun q => dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 1 q +
            dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 2 q) =
            (fun q => if 0 ≤ m + 1 then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m + 1 - 0) 0 q else 0) := by
          funext q; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; rw [dpAvail_succ_eq]; rfl
        rw [← hfn]; exact hnb0
      · have hfn : (fun q => dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 0 q +
            dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 2 q) =
            (fun q => if 0 ≤ m + 1 then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m + 1 - 0) 1 q else 0) := by
          funext q; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; rw [dpAvail_succ_eq]; rfl
        rw [← hfn]; exact hnb1
      · have hfn : (fun q => dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 0 q +
            dpEnd Metric.SSQTM q0_5103 invStepQ5103 (m + 1) 1 q) =
            (fun q => if 0 ≤ m + 1 then dpAvail Metric.SSQTM q0_5103 invStepQ5103 (m + 1 - 0) 2 q else 0) := by
          funext q; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; rw [dpAvail_succ_eq]; rfl
        rw [← hfn]; exact hnb2
      · rwa [← hshift 0 0]
      · rwa [← hshift 0 1]
      · rwa [← hshift 0 2]
      · rwa [← hshift 1 0]
      · rwa [← hshift 1 1]
      · rwa [← hshift 1 2]
      · rwa [← hshift 2 0]
      · rwa [← hshift 2 1]
      · rwa [← hshift 2 2]
    have hrec := ih (m + 1) _ _ hstep_inv hsafe_next
    have hadd_eq : m + (k + 1) = (m + 1) + k := by omega
    rw [hadd_eq]
    have hrl : runLoopGen s0 s1 s2 (k + 1) (m + 1) st = runLoopGen s0 s1 s2 k (m + 1 + 1)
        ⟨(applyAxis s1 st.b1_1 st.b2_1 st.b3_1 st.b4_1).add (applyAxis s2 st.b1_2 st.b2_2 st.b3_2 st.b4_2),
         (applyAxis s0 st.b1_0 st.b2_0 st.b3_0 st.b4_0).add (applyAxis s2 st.b1_2 st.b2_2 st.b3_2 st.b4_2),
         (applyAxis s0 st.b1_0 st.b2_0 st.b3_0 st.b4_0).add (applyAxis s1 st.b1_1 st.b2_1 st.b3_1 st.b4_1),
         st.b1_0, st.b1_1, st.b1_2, st.b2_0, st.b2_1, st.b2_2, st.b3_0, st.b3_1, st.b3_2,
         if (m + 1) % 2 == 0 then st.weven.add ((applyAxis s0 st.b1_0 st.b2_0 st.b3_0 st.b4_0).add
           ((applyAxis s1 st.b1_1 st.b2_1 st.b3_1 st.b4_1).add (applyAxis s2 st.b1_2 st.b2_2 st.b3_2 st.b4_2)))
         else st.weven⟩ := rfl
    have hbl : bLoop (k + 1) (m + 1) bs = bLoop k (m + 1 + 1) (bStep (m + 1) bs) := rfl
    rw [hrl, hbl]
    exact hrec


theorem runLoop_inv (n m : Nat) (st : State) (bs : BState)
    (hinv : StateInv m st bs) (hsafe : bSafe n (m + 1) bs = true) :
    StateInv (m + n) (runLoop n (m + 1) st) (bLoop n (m + 1) bs) :=
  runLoopGen_inv stepA0 stepA1 stepA2 (fun h => stepA_rep 0 h) (fun h => stepA_rep 1 h) (fun h => stepA_rep 2 h) n m st bs hinv hsafe

def targetVal5103 : Nat :=
  let st := runLoop 36 1 initState
  (st.weven.v3 >>> (303 * W5103)) &&& slotMask5103

theorem targetVal5103_eq : targetVal5103 = 695226333184532642251446996985524031488000 := by
  decide +kernel

theorem dpEvenTotal_qStar_eq :
    dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 36 qStar_5103 =
      695226333184532642251446996985524031488000 := by
  have hinv := runLoop_inv 36 0 initState ⟨1, 0, 0, 0, 1⟩ initState_inv bSafe_36
  have hwev := hinv.2.2.2.2.2.2.2.2.2.2.2.2
  have hq := (hwev.2 qStar_5103).1
  rw [← hq, ← targetVal5103_eq]
  unfold targetVal5103 getSlot qStar_5103 Vec7.coord
  have hmask : slotMask5103 = 1 <<< W5103 - 1 := by decide +kernel
  generalize runLoop 36 1 initState = st
  rw [hmask]
  rfl

/-! ### 4. 720-Element `S_6` Fiber via Schreier-Sims Tower -/

def cornerStepF (st : (Fin 7 → Fin 7) × (Fin 7 → Fin 3)) (a : Fin 3) :
    (Fin 7 → Fin 7) × (Fin 7 → Fin 3) :=
  (fun c => st.1 (genCPos a c), fun c => addMod3 (st.2 (genCPos a c)) (genCOri a c))

def evalCornerFastAux (st : (Fin 7 → Fin 7) × (Fin 7 → Fin 3)) :
    List (Fin 3 × Nat) → (Fin 7 → Fin 7) × (Fin 7 → Fin 3)
  | [] => st
  | (a, k) :: rest => evalCornerFastAux (iterateN (fun s => cornerStepF s a) k st) rest

def evalCornerFast (w : List (Fin 3 × Nat)) : (Fin 7 → Fin 7) × (Fin 7 → Fin 3) :=
  evalCornerFastAux (id, fun _ => 0) w

theorem cPos_cOri_pow_layerTurn3 {p : Perm} (hp : InAnchored p) (a : Fin 3) :
    ∀ (k : Nat) (st : (Fin 7 → Fin 7) × (Fin 7 → Fin 3)),
      (∀ c, cPos p c = st.1 c) → (∀ c, cOri p c = st.2 c) →
      (∀ c, cPos (p.comp ((layerTurn a 3).pow k)) c = (iterateN (fun s => cornerStepF s a) k st).1 c) ∧
      (∀ c, cOri (p.comp ((layerTurn a 3).pow k)) c = (iterateN (fun s => cornerStepF s a) k st).2 c) := by
  intro k
  induction k generalizing p with
  | zero =>
    intro st h1 h2
    rw [Perm.pow, Perm.comp_id (inAnchored_isCanon hp)]
    exact ⟨h1, h2⟩
  | succ m ih =>
    intro st h1 h2
    have hg := layerTurn3_inAnchored a
    rw [Perm.pow, ← Perm.comp_assoc]
    apply ih (inAnchored_comp hp hg) (cornerStepF st a)
    · intro c; rw [cPos_comp hp hg, cPos_layerTurn3, h1]; rfl
    · intro c; rw [cOri_comp hp hg, cPos_layerTurn3, cOri_layerTurn3, h2]; rfl

theorem evalCornerFast_spec (w : List (Fin 3 × Nat)) :
    (∀ c, cPos (evalCornerWordL w) c = (evalCornerFast w).1 c) ∧
    (∀ c, cOri (evalCornerWordL w) c = (evalCornerFast w).2 c) := by
  have haux : ∀ (l : List (Fin 3 × Nat)) (acc : Perm) (st : (Fin 7 → Fin 7) × (Fin 7 → Fin 3)),
      InAnchored acc → (∀ c, cPos acc c = st.1 c) → (∀ c, cOri acc c = st.2 c) →
      (∀ c, cPos (l.foldl (fun a ak => a.comp ((layerTurn ak.1 3).pow ak.2)) acc) c = (evalCornerFastAux st l).1 c) ∧
      (∀ c, cOri (l.foldl (fun a ak => a.comp ((layerTurn ak.1 3).pow ak.2)) acc) c = (evalCornerFastAux st l).2 c) := by
    intro l
    induction l with
    | nil => intro acc st _ h1 h2; exact ⟨h1, h2⟩
    | cons hd tl ih =>
      intro acc st hacc h1 h2
      have hpow := cPos_cOri_pow_layerTurn3 hacc hd.1 hd.2 st h1 h2
      exact ih _ _ (inAnchored_comp hacc (inAnchored_pow (layerTurn3_inAnchored hd.1) hd.2)) hpow.1 hpow.2
  have hid : (∀ c : Fin 7, cPos Perm.id c = c) ∧ (∀ c : Fin 7, cOri Perm.id c = 0) := by decide +kernel
  exact haux w Perm.id (id, fun _ => 0) InAnchored.id hid.1 hid.2

def base5103w : List (Fin 3 × Nat) := [(1, 2), (0, 2), (1, 1), (2, 2), (1, 2)]
def base5103 : Perm := evalCornerWordL base5103w

def L0w (k : Fin 6) : List (Fin 3 × Nat) :=
  match k.val with
  | 0 => [] | 1 => [(0, 3)] | 2 => [(0, 1)] | 3 => [(0, 2)] | 4 => [(2, 2), (0, 1)] | _ => [(2, 2)]

def L1w (k : Fin 5) : List (Fin 3 × Nat) :=
  match k.val with
  | 0 => [] | 1 => [(0, 1), (2, 2), (0, 3), (2, 2), (0, 1), (2, 2)]
  | 2 => [(2, 2), (0, 3), (2, 2)] | 3 => [(0, 2), (2, 2), (0, 2)] | _ => [(2, 2), (0, 1), (2, 2)]

def L2w (k : Fin 4) : List (Fin 3 × Nat) :=
  match k.val with
  | 0 => [] | 1 => [(0, 3), (2, 2), (0, 1), (2, 2), (0, 1)]
  | 2 => [(0, 3), (2, 2), (0, 3), (2, 2), (0, 1)] | _ => [(0, 1), (2, 2), (0, 3)]

def L3w (k : Fin 3) : List (Fin 3 × Nat) :=
  match k.val with
  | 0 => [] | 1 => [(0, 3), (1, 2), (0, 1), (1, 2), (0, 3), (2, 2), (0, 1), (1, 2)]
  | _ => [(1, 2), (0, 3), (2, 2), (0, 1), (1, 2), (0, 3), (1, 2), (0, 1)]

def L4w (k : Fin 2) : List (Fin 3 × Nat) :=
  match k.val with
  | 0 => [] | _ => [(0, 1), (1, 1), (0, 3), (2, 1), (1, 2), (2, 3), (1, 1), (2, 1), (1, 2), (2, 2)]

def L0 (k : Fin 6) : Perm := evalCornerWordL (L0w k)
def L1 (k : Fin 5) : Perm := evalCornerWordL (L1w k)
def L2 (k : Fin 4) : Perm := evalCornerWordL (L2w k)
def L3 (k : Fin 3) : Perm := evalCornerWordL (L3w k)
def L4 (k : Fin 2) : Perm := evalCornerWordL (L4w k)

theorem base5103_anc : InAnchored base5103 := evalCornerWordL_inAnchored _
theorem L0_anc (k : Fin 6) : InAnchored (L0 k) := evalCornerWordL_inAnchored _
theorem L1_anc (k : Fin 5) : InAnchored (L1 k) := evalCornerWordL_inAnchored _
theorem L2_anc (k : Fin 4) : InAnchored (L2 k) := evalCornerWordL_inAnchored _
theorem L3_anc (k : Fin 3) : InAnchored (L3 k) := evalCornerWordL_inAnchored _
theorem L4_anc (k : Fin 2) : InAnchored (L4 k) := evalCornerWordL_inAnchored _

def elemH (i : Fin 720) : Perm :=
  let i0 : Fin 6 := ⟨i.val % 6, Nat.mod_lt _ (by omega)⟩
  let i1 : Fin 5 := ⟨(i.val / 6) % 5, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin 4 := ⟨(i.val / 30) % 4, Nat.mod_lt _ (by omega)⟩
  let i3 : Fin 3 := ⟨(i.val / 120) % 3, Nat.mod_lt _ (by omega)⟩
  let i4 : Fin 2 := ⟨i.val / 360, by omega⟩
  (L0 i0).comp ((L1 i1).comp ((L2 i2).comp ((L3 i3).comp (L4 i4))))

def corners5103 (i : Fin 720) : Perm := (elemH i).comp base5103

theorem elemH_anc (i : Fin 720) : InAnchored (elemH i) :=
  inAnchored_comp (L0_anc _) (inAnchored_comp (L1_anc _) (inAnchored_comp (L2_anc _) (inAnchored_comp (L3_anc _) (L4_anc _))))

theorem corners5103_anc (i : Fin 720) : InAnchored (corners5103 i) :=
  inAnchored_comp (elemH_anc i) base5103_anc

theorem L_fixes_1_and_ori_fast :
    (∀ k : Fin 6, (evalCornerFast (L0w k)).1 1 = 1 ∧ ∀ c, (evalCornerFast (L0w k)).2 c = 0) ∧
    (∀ k : Fin 5, (evalCornerFast (L1w k)).1 1 = 1 ∧ ∀ c, (evalCornerFast (L1w k)).2 c = 0) ∧
    (∀ k : Fin 4, (evalCornerFast (L2w k)).1 1 = 1 ∧ ∀ c, (evalCornerFast (L2w k)).2 c = 0) ∧
    (∀ k : Fin 3, (evalCornerFast (L3w k)).1 1 = 1 ∧ ∀ c, (evalCornerFast (L3w k)).2 c = 0) ∧
    (∀ k : Fin 2, (evalCornerFast (L4w k)).1 1 = 1 ∧ ∀ c, (evalCornerFast (L4w k)).2 c = 0) := by
  decide +kernel

theorem L_fixes_1_and_ori :
    (∀ k : Fin 6, cPos (L0 k) 1 = 1 ∧ ∀ c, cOri (L0 k) c = 0) ∧
    (∀ k : Fin 5, cPos (L1 k) 1 = 1 ∧ ∀ c, cOri (L1 k) c = 0) ∧
    (∀ k : Fin 4, cPos (L2 k) 1 = 1 ∧ ∀ c, cOri (L2 k) c = 0) ∧
    (∀ k : Fin 3, cPos (L3 k) 1 = 1 ∧ ∀ c, cOri (L3 k) c = 0) ∧
    (∀ k : Fin 2, cPos (L4 k) 1 = 1 ∧ ∀ c, cOri (L4 k) c = 0) := by
  have h := L_fixes_1_and_ori_fast
  refine ⟨fun k => ⟨?_, fun c => ?_⟩, fun k => ⟨?_, fun c => ?_⟩, fun k => ⟨?_, fun c => ?_⟩,
          fun k => ⟨?_, fun c => ?_⟩, fun k => ⟨?_, fun c => ?_⟩⟩
  · rw [L0, (evalCornerFast_spec _).1]; exact (h.1 k).1
  · rw [L0, (evalCornerFast_spec _).2]; exact (h.1 k).2 c
  · rw [L1, (evalCornerFast_spec _).1]; exact (h.2.1 k).1
  · rw [L1, (evalCornerFast_spec _).2]; exact (h.2.1 k).2 c
  · rw [L2, (evalCornerFast_spec _).1]; exact (h.2.2.1 k).1
  · rw [L2, (evalCornerFast_spec _).2]; exact (h.2.2.1 k).2 c
  · rw [L3, (evalCornerFast_spec _).1]; exact (h.2.2.2.1 k).1
  · rw [L3, (evalCornerFast_spec _).2]; exact (h.2.2.2.1 k).2 c
  · rw [L4, (evalCornerFast_spec _).1]; exact (h.2.2.2.2 k).1
  · rw [L4, (evalCornerFast_spec _).2]; exact (h.2.2.2.2 k).2 c

theorem L_tower_stab_fast :
    (∀ k : Fin 5, (evalCornerFast (L1w k)).1 6 = 6) ∧
    (∀ k : Fin 4, (evalCornerFast (L2w k)).1 6 = 6 ∧ (evalCornerFast (L2w k)).1 5 = 5) ∧
    (∀ k : Fin 3, (evalCornerFast (L3w k)).1 6 = 6 ∧ (evalCornerFast (L3w k)).1 5 = 5 ∧ (evalCornerFast (L3w k)).1 4 = 4) ∧
    (∀ k : Fin 2, (evalCornerFast (L4w k)).1 6 = 6 ∧ (evalCornerFast (L4w k)).1 5 = 5 ∧ (evalCornerFast (L4w k)).1 4 = 4 ∧ (evalCornerFast (L4w k)).1 3 = 3) := by
  decide +kernel

theorem L_tower_stab :
    (∀ k : Fin 5, cPos (L1 k) 6 = 6) ∧
    (∀ k : Fin 4, cPos (L2 k) 6 = 6 ∧ cPos (L2 k) 5 = 5) ∧
    (∀ k : Fin 3, cPos (L3 k) 6 = 6 ∧ cPos (L3 k) 5 = 5 ∧ cPos (L3 k) 4 = 4) ∧
    (∀ k : Fin 2, cPos (L4 k) 6 = 6 ∧ cPos (L4 k) 5 = 5 ∧ cPos (L4 k) 4 = 4 ∧ cPos (L4 k) 3 = 3) := by
  have h := L_tower_stab_fast
  refine ⟨fun k => by rw [L1, (evalCornerFast_spec _).1]; exact h.1 k,
          fun k => ⟨by rw [L2, (evalCornerFast_spec _).1]; exact (h.2.1 k).1,
                    by rw [L2, (evalCornerFast_spec _).1]; exact (h.2.1 k).2⟩,
          fun k => ⟨by rw [L3, (evalCornerFast_spec _).1]; exact (h.2.2.1 k).1,
                    by rw [L3, (evalCornerFast_spec _).1]; exact (h.2.2.1 k).2.1,
                    by rw [L3, (evalCornerFast_spec _).1]; exact (h.2.2.1 k).2.2⟩,
          fun k => ⟨by rw [L4, (evalCornerFast_spec _).1]; exact (h.2.2.2 k).1,
                    by rw [L4, (evalCornerFast_spec _).1]; exact (h.2.2.2 k).2.1,
                    by rw [L4, (evalCornerFast_spec _).1]; exact (h.2.2.2 k).2.2.1,
                    by rw [L4, (evalCornerFast_spec _).1]; exact (h.2.2.2 k).2.2.2⟩⟩

theorem L_tower_inj_fast :
    (∀ a b : Fin 6, (evalCornerFast (L0w a)).1 6 = (evalCornerFast (L0w b)).1 6 → a = b) ∧
    (∀ a b : Fin 5, (evalCornerFast (L1w a)).1 5 = (evalCornerFast (L1w b)).1 5 → a = b) ∧
    (∀ a b : Fin 4, (evalCornerFast (L2w a)).1 4 = (evalCornerFast (L2w b)).1 4 → a = b) ∧
    (∀ a b : Fin 3, (evalCornerFast (L3w a)).1 3 = (evalCornerFast (L3w b)).1 3 → a = b) ∧
    (∀ a b : Fin 2, (evalCornerFast (L4w a)).1 2 = (evalCornerFast (L4w b)).1 2 → a = b) := by
  decide +kernel

theorem L_tower_inj :
    (∀ a b : Fin 6, cPos (L0 a) 6 = cPos (L0 b) 6 → a = b) ∧
    (∀ a b : Fin 5, cPos (L1 a) 5 = cPos (L1 b) 5 → a = b) ∧
    (∀ a b : Fin 4, cPos (L2 a) 4 = cPos (L2 b) 4 → a = b) ∧
    (∀ a b : Fin 3, cPos (L3 a) 3 = cPos (L3 b) 3 → a = b) ∧
    (∀ a b : Fin 2, cPos (L4 a) 2 = cPos (L4 b) 2 → a = b) := by
  have h := L_tower_inj_fast
  refine ⟨fun a b heq => h.1 a b (by rwa [L0, L0, (evalCornerFast_spec _).1, (evalCornerFast_spec _).1] at heq),
          fun a b heq => h.2.1 a b (by rwa [L1, L1, (evalCornerFast_spec _).1, (evalCornerFast_spec _).1] at heq),
          fun a b heq => h.2.2.1 a b (by rwa [L2, L2, (evalCornerFast_spec _).1, (evalCornerFast_spec _).1] at heq),
          fun a b heq => h.2.2.2.1 a b (by rwa [L3, L3, (evalCornerFast_spec _).1, (evalCornerFast_spec _).1] at heq),
          fun a b heq => h.2.2.2.2 a b (by rwa [L4, L4, (evalCornerFast_spec _).1, (evalCornerFast_spec _).1] at heq)⟩

theorem base5103_proj : proj5103 base5103 = qStar_5103 := by
  have hfast : ((List.finRange 7).find? (fun c => (evalCornerFast base5103w).1 c == 1)).getD 0 = qStar_5103.1 ∧
      encodeTw (fun c => negMod3 ((evalCornerFast base5103w).2 c)) = qStar_5103.2 := by decide +kernel
  unfold proj5103 invPos1 base5103
  simp only [(evalCornerFast_spec base5103w).1, (evalCornerFast_spec base5103w).2]
  exact Prod.ext hfast.1 hfast.2

theorem elemH_fixes_1_and_ori (i : Fin 720) :
    cPos (elemH i) 1 = 1 ∧ ∀ c : Fin 7, cOri (elemH i) c = 0 := by
  have h1 := L_fixes_1_and_ori
  unfold elemH
  have ha0 := L0_anc ⟨i.val % 6, Nat.mod_lt _ (by omega)⟩
  have ha1 := L1_anc ⟨(i.val / 6) % 5, Nat.mod_lt _ (by omega)⟩
  have ha2 := L2_anc ⟨(i.val / 30) % 4, Nat.mod_lt _ (by omega)⟩
  have ha3 := L3_anc ⟨(i.val / 120) % 3, Nat.mod_lt _ (by omega)⟩
  have ha4 := L4_anc ⟨i.val / 360, by omega⟩
  constructor
  · rw [cPos_comp ha0 (inAnchored_comp ha1 (inAnchored_comp ha2 (inAnchored_comp ha3 ha4))),
        cPos_comp ha1 (inAnchored_comp ha2 (inAnchored_comp ha3 ha4)),
        cPos_comp ha2 (inAnchored_comp ha3 ha4),
        cPos_comp ha3 ha4]
    rw [(h1.2.2.2.2 _).1, (h1.2.2.2.1 _).1, (h1.2.2.1 _).1, (h1.2.1 _).1, (h1.1 _).1]
  · intro c
    rw [cOri_comp ha0 (inAnchored_comp ha1 (inAnchored_comp ha2 (inAnchored_comp ha3 ha4))),
        cOri_comp ha1 (inAnchored_comp ha2 (inAnchored_comp ha3 ha4)),
        cOri_comp ha2 (inAnchored_comp ha3 ha4),
        cOri_comp ha3 ha4]
    rw [(h1.1 _).2, (h1.2.1 _).2, (h1.2.2.1 _).2, (h1.2.2.2.1 _).2, (h1.2.2.2.2 _).2]
    rfl

theorem corners5103_proj (i : Fin 720) : proj5103 (corners5103 i) = qStar_5103 := by
  have hh := elemH_fixes_1_and_ori i
  have hpos : invPos1 (corners5103 i) = invPos1 base5103 := by
    obtain ⟨c0, hc0⟩ := (anchored_corner_cyclic base5103_anc).2.2.1 1
    rw [invPos1_spec base5103_anc c0 hc0]
    apply invPos1_spec (corners5103_anc i) c0
    unfold corners5103
    rw [cPos_comp (elemH_anc i) base5103_anc, hc0, hh.1]
  have hori : ∀ c, cOri (corners5103 i) c = cOri base5103 c := fun c => by
    unfold corners5103
    rw [cOri_comp (elemH_anc i) base5103_anc, hh.2]
    apply Fin.ext; dsimp [addMod3]; have := (cOri base5103 c).isLt; omega
  have htw : encodeTw (fun c => negMod3 (cOri (corners5103 i) c)) =
      encodeTw (fun c => negMod3 (cOri base5103 c)) :=
    encodeTw_ext fun c => congrArg negMod3 (hori c)
  have heq : proj5103 (corners5103 i) = proj5103 base5103 := by
    unfold proj5103
    rw [hpos, htw]
  rw [heq, base5103_proj]

theorem corners5103_dist (i j : Fin 720)
    (heq : ∀ u : Place, isCornerPlace u = true → (corners5103 i).apply u = (corners5103 j).apply u) :
    i = j := by
  have hcpos_cor : ∀ c : Fin 7, cPos (corners5103 i) c = cPos (corners5103 j) c := fun c => by
    unfold cPos cornerPlace0; rw [heq _ (cornerSticker_isCorner c 0)]
  have hcpos_h : ∀ c : Fin 7, cPos (elemH i) c = cPos (elemH j) c := by
    intro c
    obtain ⟨x, hx⟩ := (anchored_corner_cyclic base5103_anc).2.2.1 c
    have h1 := hcpos_cor x
    unfold corners5103 at h1
    rw [cPos_comp (elemH_anc i) base5103_anc, cPos_comp (elemH_anc j) base5103_anc, hx] at h1
    exact h1
  let i0 : Fin 6 := ⟨i.val % 6, Nat.mod_lt _ (by omega)⟩
  let i1 : Fin 5 := ⟨(i.val / 6) % 5, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin 4 := ⟨(i.val / 30) % 4, Nat.mod_lt _ (by omega)⟩
  let i3 : Fin 3 := ⟨(i.val / 120) % 3, Nat.mod_lt _ (by omega)⟩
  let i4 : Fin 2 := ⟨i.val / 360, by omega⟩
  let j0 : Fin 6 := ⟨j.val % 6, Nat.mod_lt _ (by omega)⟩
  let j1 : Fin 5 := ⟨(j.val / 6) % 5, Nat.mod_lt _ (by omega)⟩
  let j2 : Fin 4 := ⟨(j.val / 30) % 4, Nat.mod_lt _ (by omega)⟩
  let j3 : Fin 3 := ⟨(j.val / 120) % 3, Nat.mod_lt _ (by omega)⟩
  let j4 : Fin 2 := ⟨j.val / 360, by omega⟩
  have hst := L_tower_stab
  have hinj := L_tower_inj
  have heval : ∀ (a0 : Fin 6) (a1 : Fin 5) (a2 : Fin 4) (a3 : Fin 3) (a4 : Fin 2) (c : Fin 7),
      cPos ((L0 a0).comp ((L1 a1).comp ((L2 a2).comp ((L3 a3).comp (L4 a4))))) c =
        cPos (L0 a0) (cPos (L1 a1) (cPos (L2 a2) (cPos (L3 a3) (cPos (L4 a4) c)))) := fun a0 a1 a2 a3 a4 c => by
    rw [cPos_comp (L0_anc a0) (inAnchored_comp (L1_anc a1) (inAnchored_comp (L2_anc a2) (inAnchored_comp (L3_anc a3) (L4_anc a4)))),
        cPos_comp (L1_anc a1) (inAnchored_comp (L2_anc a2) (inAnchored_comp (L3_anc a3) (L4_anc a4))),
        cPos_comp (L2_anc a2) (inAnchored_comp (L3_anc a3) (L4_anc a4)),
        cPos_comp (L3_anc a3) (L4_anc a4)]
  have h6 : cPos (L0 i0) 6 = cPos (L0 j0) 6 := by
    have h := hcpos_h 6; unfold elemH at h; rw [heval, heval] at h
    rw [(hst.2.2.2 i4).1, (hst.2.2.1 i3).1, (hst.2.1 i2).1, hst.1 i1,
        (hst.2.2.2 j4).1, (hst.2.2.1 j3).1, (hst.2.1 j2).1, hst.1 j1] at h
    exact h
  have hi0 : i0 = j0 := hinj.1 i0 j0 h6
  have h5 : cPos (L1 i1) 5 = cPos (L1 j1) 5 := by
    have h := hcpos_h 5; unfold elemH at h; rw [heval, heval] at h
    rw [(hst.2.2.2 i4).2.1, (hst.2.2.1 i3).2.1, (hst.2.1 i2).2,
        (hst.2.2.2 j4).2.1, (hst.2.2.1 j3).2.1, (hst.2.1 j2).2] at h
    change cPos (L0 i0) (cPos (L1 i1) 5) = cPos (L0 j0) (cPos (L1 j1) 5) at h
    rw [hi0] at h; exact (anchored_corner_cyclic (L0_anc j0)).2.1 _ _ h
  have hi1 : i1 = j1 := hinj.2.1 i1 j1 h5
  have h4 : cPos (L2 i2) 4 = cPos (L2 j2) 4 := by
    have h := hcpos_h 4; unfold elemH at h; rw [heval, heval] at h
    rw [(hst.2.2.2 i4).2.2.1, (hst.2.2.1 i3).2.2, (hst.2.2.2 j4).2.2.1, (hst.2.2.1 j3).2.2] at h
    change cPos (L0 i0) (cPos (L1 i1) (cPos (L2 i2) 4)) = cPos (L0 j0) (cPos (L1 j1) (cPos (L2 j2) 4)) at h
    rw [hi0, hi1] at h
    exact (anchored_corner_cyclic (L1_anc j1)).2.1 _ _ ((anchored_corner_cyclic (L0_anc j0)).2.1 _ _ h)
  have hi2 : i2 = j2 := hinj.2.2.1 i2 j2 h4
  have h3 : cPos (L3 i3) 3 = cPos (L3 j3) 3 := by
    have h := hcpos_h 3; unfold elemH at h; rw [heval, heval] at h
    rw [(hst.2.2.2 i4).2.2.2, (hst.2.2.2 j4).2.2.2] at h
    change cPos (L0 i0) (cPos (L1 i1) (cPos (L2 i2) (cPos (L3 i3) 3))) =
           cPos (L0 j0) (cPos (L1 j1) (cPos (L2 j2) (cPos (L3 j3) 3))) at h
    rw [hi0, hi1, hi2] at h
    exact (anchored_corner_cyclic (L2_anc j2)).2.1 _ _
      ((anchored_corner_cyclic (L1_anc j1)).2.1 _ _ ((anchored_corner_cyclic (L0_anc j0)).2.1 _ _ h))
  have hi3 : i3 = j3 := hinj.2.2.2.1 i3 j3 h3
  have h2 : cPos (L4 i4) 2 = cPos (L4 j4) 2 := by
    have h := hcpos_h 2; unfold elemH at h; rw [heval, heval] at h
    change cPos (L0 i0) (cPos (L1 i1) (cPos (L2 i2) (cPos (L3 i3) (cPos (L4 i4) 2)))) =
           cPos (L0 j0) (cPos (L1 j1) (cPos (L2 j2) (cPos (L3 j3) (cPos (L4 j4) 2)))) at h
    rw [hi0, hi1, hi2, hi3] at h
    exact (anchored_corner_cyclic (L3_anc j3)).2.1 _ _
      ((anchored_corner_cyclic (L2_anc j2)).2.1 _ _
        ((anchored_corner_cyclic (L1_anc j1)).2.1 _ _ ((anchored_corner_cyclic (L0_anc j0)).2.1 _ _ h)))
  have hi4 : i4 = j4 := hinj.2.2.2.2 i4 j4 h2
  have hv0 := congrArg Fin.val hi0
  have hv1 := congrArg Fin.val hi1
  have hv2 := congrArg Fin.val hi2
  have hv3 := congrArg Fin.val hi3
  have hv4 := congrArg Fin.val hi4
  dsimp [i0, i1, i2, i3, i4, j0, j1, j2, j3, j4] at hv0 hv1 hv2 hv3 hv4
  exact Fin.ext (by omega)

/-! ### 5. Final Kernel-Verified Theorem: `G_SSQTM(4) ≥ 38` -/

theorem ssqtm38_ineq :
    695226333184532642251446996985524031488000 * (12 * 24 ^ 5) <
      720 * ((fact 24 / 2) * (fact 24 / 2)) := by
  decide +kernel

end Rubik4x4.KernelSSQTM38

namespace Rubik4x4

open KernelSSQTM38

/-- **Kernel-Verified Lower Bound `G_SSQTM(4) ≥ 38`**:
    There exists a reachable 4×4×4 Rubik's Cube state not solvable in `≤ 37` SSQTM moves. -/
theorem lower_bound_SSQTM_38 :
    ∃ s : CubeState, Reachable s ∧ ¬ SolvableIn Metric.SSQTM 37 s := by
  obtain ⟨rank0, hrank0_inj⟩ := exists_rank_dpEvenTotal Metric.SSQTM q0_5103 stepQ5103 invStepQ5103
    proj5103 invStepQ5103_left proj5103_id proj5103_step 36 qStar_5103
  let W := 695226333184532642251446996985524031488000
  have hWeq : dpEvenTotal Metric.SSQTM q0_5103 invStepQ5103 36 qStar_5103 = W := dpEvenTotal_qStar_eq
  let rank : ∀ (cw : CanWord), IsCanonical cw = true → wordCost Metric.SSQTM cw ≤ 36 →
      wordCost Metric.SSQTM cw % 2 = 0 →
      (∃ i : Fin 720, ∀ u : Place, isCornerPlace u = true → (evalCanWord cw).apply u = (corners5103 i).apply u) →
      Fin W := fun cw hcan hcost hpar hex =>
    have hq : proj5103 (evalCanWord cw) = qStar_5103 := by
      obtain ⟨i, hi⟩ := hex
      rw [proj5103_eq_of_corner_eq hi, corners5103_proj i]
    let r := rank0 cw hcan hcost hpar hq
    ⟨r.val, hWeq ▸ r.isLt⟩
  refine lower_bound_anchored_ssqtm 36 W 720 corners5103 corners5103_anc corners5103_dist rank ?_ (by decide) ssqtm38_ineq
  intro cw1 h1 hc1 hp1 hi1 cw2 h2 hc2 hp2 hi2 heq
  have hval : (rank cw1 h1 hc1 hp1 hi1).val = (rank cw2 h2 hc2 hp2 hi2).val := congrArg Fin.val heq
  dsimp only [rank] at hval
  exact hrank0_inj _ _ _ _ _ _ _ _ _ _ (Fin.ext hval)

end Rubik4x4
