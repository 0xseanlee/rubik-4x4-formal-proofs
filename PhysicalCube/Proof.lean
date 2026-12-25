import Rubik4x4.KernelSSQTM38
import PhysicalCube.Statement

/-!
# Proof of `PhysicalCube.Statement`

Transfer from `Rubik4x4.lower_bound_SSQTM_38`.  The two models are related sticker by
sticker (`Rel`), turns correspond (`turn_geom`, checked by the kernel on all
3 · 4 · 96 cases), and a cube with one colour on each face is shown to be a rotation of the
solved cube (`isSolved_of_mono`).
-/

namespace PhysicalCube

/-! ### Sanity checks on the statement's definitions -/

/-- A turn moves the sticker that sits on a visible face to a visible face. -/
theorem visible_rot : ∀ (a : Fin 3) (x y z : Fin 4) (b : Fin 3) (e : Bool),
    let p : Pos := ⟨x, y, z⟩
    p.layer b = (if e then 3 else 0) →
      (rotPos a p).layer (rotFace a ⟨b, e⟩).axis = (if (rotFace a ⟨b, e⟩).far then 3 else 0) := by
  decide +kernel

/-- Rotating space about an axis keeps the layers of that axis. -/
theorem layer_rot : ∀ (a : Fin 3) (x y z : Fin 4), (rotPos a ⟨x, y, z⟩).layer a = (⟨x, y, z⟩ : Pos).layer a := by
  decide +kernel

/-- Four quarter rotations are the identity, two are not. -/
theorem rot_order : (∀ (a : Fin 3) (x y z : Fin 4),
      rotPos a (rotPos a (rotPos a (rotPos a ⟨x, y, z⟩))) = ⟨x, y, z⟩) ∧
    ∀ a : Fin 3, rotPos a (rotPos a ⟨0, 0, 0⟩) ≠ ⟨0, 0, 0⟩ := by
  decide +kernel

theorem solved_start : Solved start := fun _ _ _ _ _ => rfl

/-! ### The transfer -/

open Rubik4x4 (Place CubeState Perm act layerTurn homeColor placeCoord coordLayer InRot InAnchored
  InFullGroup)

def posOf (i : Place) : Pos :=
  let c := placeCoord i
  ⟨coordLayer c 0, coordLayer c 1, coordLayer c 2⟩

def colF (c : Fin 6) : Face := ⟨⟨c.val / 2, by omega⟩, c.val % 2 == 1⟩
def faceOf (i : Place) : Face := colF (homeColor i)

theorem colF_inj : ∀ a b : Fin 6, colF a = colF b → a = b := by decide

instance (p : Pos) (f : Face) : Decidable (Visible p f) := by unfold Visible; infer_instance

theorem visible_place : ∀ i : Place, Visible (posOf i) (faceOf i) := by decide +kernel

def Rel (s : State) (t : CubeState) : Prop := ∀ i : Place, s (posOf i) (faceOf i) = colF (t i)

theorem turn_geom : ∀ (a : Fin 3) (k : Fin 4) (i : Place),
    posOf ((layerTurn a k).apply i) = (if (posOf i).layer a = k then rotPos a (posOf i) else posOf i) ∧
    faceOf ((layerTurn a k).apply i) = (if (posOf i).layer a = k then rotFace a (faceOf i) else faceOf i) := by
  decide +kernel

theorem rel_start : Rel start Rubik4x4.solved := fun _ => rfl

theorem rel_turn {s : State} {t : CubeState} (h : Rel s t) (a : Fin 3) (k : Fin 4) :
    Rel (turn a k s) (act (layerTurn a k) t) := by
  intro i
  have h1 := h ((layerTurn a k).apply i)
  rw [(turn_geom a k i).1, (turn_geom a k i).2] at h1
  simp only [turn, act]
  by_cases hk : (posOf i).layer a = k
  · simp only [hk, ite_true] at h1 ⊢; exact h1
  · simp only [hk, ite_false] at h1 ⊢; exact h1

def toMove (m : Move) : Rubik4x4.Move := ⟨m.axis, m.layer, m.layer, if m.back then 2 else 0⟩

theorem toMove_valid (m : Move) : Rubik4x4.Metric.SSQTM.valid (toMove m) = true := by
  cases m with | mk a k b => cases b <;> simp [toMove, Rubik4x4.Metric.valid]

theorem toMove_perm : ∀ (a : Fin 3) (k : Fin 4) (b : Bool),
    (toMove ⟨a, k, b⟩).perm =
      if b then ((layerTurn a k).comp (layerTurn a k)).comp (layerTurn a k) else layerTurn a k := by
  decide +kernel

theorem rel_move {s : State} {t : CubeState} (h : Rel s t) (m : Move) :
    Rel (m.apply s) (act (toMove m).perm t) := by
  cases m with | mk a k b =>
  rw [toMove_perm]
  cases b
  · exact rel_turn h a k
  · simp only [Move.apply, ite_true, Rubik4x4.act_comp]
    exact rel_turn (rel_turn (rel_turn h a k) a k) a k

theorem rel_run (w : List Move) : ∀ {s : State} {t : CubeState}, Rel s t →
    Rel (run w s) (Rubik4x4.applyMoves (w.map toMove) t) := by
  induction w with
  | nil => intro s t h; simpa [run, Rubik4x4.applyMoves, Rubik4x4.evalMoves, Rubik4x4.act_id] using h
  | cons m rest ih =>
    intro s t h
    have h2 := ih (rel_move h m)
    simpa [run, Rubik4x4.applyMoves, Rubik4x4.evalMoves, Rubik4x4.act_comp] using h2

/-- Library-side reachability gives a state of this file with the same stickers. -/
theorem lift_reachable {t : CubeState} (h : Rubik4x4.Reachable t) :
    ∃ s, Reachable s ∧ Rel s t := by
  induction h with
  | solved => exact ⟨start, .start, rel_start⟩
  | step a l _ ih =>
    obtain ⟨s, hs, hr⟩ := ih
    exact ⟨turn a l s, .turn a l hs, rel_turn hr a l⟩

theorem perm_of_reachable {t : CubeState} (h : Rubik4x4.Reachable t) :
    ∃ P, InFullGroup P ∧ t = act P Rubik4x4.solved := by
  induction h with
  | solved => exact ⟨Perm.id, .id, (Rubik4x4.act_id _).symm⟩
  | step a l _ ih =>
    obtain ⟨P, hP, ht⟩ := ih
    exact ⟨P.comp (layerTurn a l), .step a l hP, by rw [Rubik4x4.act_comp, ht]⟩

theorem full_move {P : Perm} (hP : InFullGroup P) (m : Move) :
    InFullGroup (P.comp (toMove m).perm) := by
  cases m with | mk a k b =>
  rw [toMove_perm]
  cases b
  · exact .step a k hP
  · simp only [ite_true, ← Perm.comp_assoc]
    exact .step a k (.step a k (.step a k hP))

theorem full_run (w : List Move) : ∀ {P : Perm}, InFullGroup P →
    ∃ Q, InFullGroup Q ∧ Rubik4x4.applyMoves (w.map toMove) (act P Rubik4x4.solved) =
      act Q Rubik4x4.solved := by
  induction w with
  | nil => intro P hP; exact ⟨P, hP, by simp [Rubik4x4.applyMoves, Rubik4x4.evalMoves, Rubik4x4.act_id]⟩
  | cons m rest ih =>
    intro P hP
    obtain ⟨Q, hQ, h⟩ := ih (full_move hP m)
    refine ⟨Q, hQ, ?_⟩
    rw [← h]
    simp [Rubik4x4.applyMoves, Rubik4x4.evalMoves, Rubik4x4.act_comp]

/-! ### One colour per face forces a rotation of the solved cube -/

theorem quarter_as_move : ∀ (a : Fin 3) (l : Fin 4),
    layerTurn a l = (⟨a, l, l, 0⟩ : Rubik4x4.Move).perm := by decide +kernel

theorem quarter_valid (a : Fin 3) (l : Fin 4) :
    Rubik4x4.Metric.SSQTM.valid ⟨a, l, l, 0⟩ = true := by simp [Rubik4x4.Metric.valid]

theorem btm_of_ssqtm (m : Rubik4x4.Move) (h : Rubik4x4.Metric.SSQTM.valid m = true) :
    Rubik4x4.Metric.BTM.valid m = true := by
  simp [Rubik4x4.Metric.valid] at h ⊢; omega

theorem factor_full {P : Perm} (hP : InFullGroup P) :
    ∃ q r, InAnchored q ∧ InRot r ∧ P = q.comp r := by
  induction hP with
  | id => exact ⟨Perm.id, Perm.id, .id, .id, (Perm.id_comp Perm.isCanon_id).symm⟩
  | step a l _ ih =>
    obtain ⟨q, r, hq, hr, hP⟩ := ih
    obtain ⟨m', hm', hc⟩ := Rubik4x4.inRot_conj_move hr ⟨a, l, l, 0⟩ (quarter_valid a l)
    rw [← quarter_as_move] at hc
    refine ⟨q.comp (Rubik4x4.blockPerm m'.axis (Rubik4x4.moveAncBlock m')),
      (Rubik4x4.moveRot m').comp r,
      Rubik4x4.inAnchored_comp hq (Rubik4x4.blockPerm_inAnchored _ _),
      Rubik4x4.inRot_comp (Rubik4x4.moveRot_inRot m') hr, ?_⟩
    rw [hP, Perm.comp_assoc, hc, Rubik4x4.movePerm_factor m' (btm_of_ssqtm m' hm')]
    simp [Perm.comp_assoc]

def Mono (t : CubeState) : Prop := ∀ i j : Place, homeColor i = homeColor j → t i = t j

theorem mono_of_solved {s : State} {t : CubeState} (h : Rel s t) (hs : Solved s) : Mono t := by
  intro i j hij
  have hf : faceOf i = faceOf j := congrArg colF hij
  have hvj : Visible (posOf j) (faceOf i) := by rw [hf]; exact visible_place j
  have h1 := hs (faceOf i) (posOf i) (posOf j) (visible_place i) hvj
  rw [h i] at h1
  have h2 := h j
  rw [← hf] at h2
  exact colF_inj _ _ (h1.trans h2)

theorem whole_faces : ∀ (a : Fin 3) (i j : Place), homeColor i = homeColor j →
    homeColor ((Rubik4x4.wholeTurn a).apply i) = homeColor ((Rubik4x4.wholeTurn a).apply j) := by
  decide +kernel

theorem rot_faces {r : Perm} (hr : InRot r) : ∀ i j : Place, homeColor i = homeColor j →
    homeColor (r.apply i) = homeColor (r.apply j) := by
  induction hr with
  | id => intro i j h; simpa [Perm.apply_id] using h
  | step a _ ih => intro i j h; rw [Perm.apply_comp, Perm.apply_comp]; exact ih _ _ (whole_faces a i j h)

open Rubik4x4 (isCornerPlace cubieNext corner0Places)

def recolour (c1 c3 c5 : Fin 6) (c : Fin 6) : Fin 6 :=
  match c with
  | 0 => 0 | 1 => c1 | 2 => 2 | 3 => c3 | 4 => 4 | 5 => c5

/-- Corner cubies have a fixed handedness, so with three adjacent faces right all six are. -/
theorem corners_force : ∀ c1 c3 c5 : Fin 6,
    (∀ x : Place, isCornerPlace x = true → ∃ v : Place, isCornerPlace v = true ∧
      homeColor v = recolour c1 c3 c5 (homeColor x) ∧
      homeColor (cubieNext v) = recolour c1 c3 c5 (homeColor (cubieNext x)) ∧
      homeColor (cubieNext (cubieNext v)) = recolour c1 c3 c5 (homeColor (cubieNext (cubieNext x)))) →
    c1 = 1 ∧ c3 = 3 ∧ c5 = 5 := by
  decide +kernel

theorem anchor_faces : ∀ c : Fin 6, c = 0 ∨ c = 2 ∨ c = 4 →
    ∃ i : Place, i ∈ corner0Places ∧ homeColor i = c := by decide +kernel

theorem face_rep : ∀ c : Fin 6, ∃ i : Place, homeColor i = c := by decide +kernel

theorem anchored_mono {q : Perm} (hq : InAnchored q) (hm : Mono (act q Rubik4x4.solved)) :
    act q Rubik4x4.solved = Rubik4x4.solved := by
  have hu : ∀ i, act q Rubik4x4.solved i = homeColor (q.apply i) := fun _ => rfl
  obtain ⟨i1, h1⟩ := face_rep 1
  obtain ⟨i3, h3⟩ := face_rep 3
  obtain ⟨i5, h5⟩ := face_rep 5
  have hfix : ∀ c : Fin 6, c = 0 ∨ c = 2 ∨ c = 4 → ∀ i, homeColor i = c → homeColor (q.apply i) = c := by
    intro c hc i hi
    obtain ⟨j, hj, hjc⟩ := anchor_faces c hc
    have h := hm i j (hi.trans hjc.symm)
    rw [hu, hu, Rubik4x4.anchored_fixes_corner0 hq j hj, hjc] at h
    exact h
  have hF : ∀ i, homeColor (q.apply i) =
      recolour (homeColor (q.apply i1)) (homeColor (q.apply i3)) (homeColor (q.apply i5)) (homeColor i) := by
    intro i
    have hcase : ∀ c : Fin 6, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by decide
    rcases hcase (homeColor i) with h | h | h | h | h | h
    · rw [hfix 0 (by simp) i h, h]; rfl
    · rw [h]; exact hm i i1 (h.trans h1.symm)
    · rw [hfix 2 (by simp) i h, h]; rfl
    · rw [h]; exact hm i i3 (h.trans h3.symm)
    · rw [hfix 4 (by simp) i h, h]; rfl
    · rw [h]; exact hm i i5 (h.trans h5.symm)
  have hforce := corners_force _ _ _ (fun x hx => ⟨q.apply x, Rubik4x4.anchored_preserves_corner hq hx,
    hF x, by rw [← Rubik4x4.anchored_comm_cubieNext hq]; exact hF _,
    by rw [← Rubik4x4.anchored_comm_cubieNext hq, ← Rubik4x4.anchored_comm_cubieNext hq]; exact hF _⟩)
  funext i
  rw [hu, hF i, hforce.1, hforce.2.1, hforce.2.2]
  have hid : ∀ c : Fin 6, recolour 1 3 5 c = c := by decide
  exact hid _

theorem isSolved_of_mono {P : Perm} (hP : InFullGroup P) (hm : Mono (act P Rubik4x4.solved)) :
    Rubik4x4.IsSolved (act P Rubik4x4.solved) := by
  obtain ⟨q, r, hq, hr, rfl⟩ := factor_full hP
  obtain ⟨r', hr', hrr', _⟩ := Rubik4x4.inRot_inv hr
  have hq1 : Mono (act q Rubik4x4.solved) := by
    intro i j hij
    have h := hm (r'.apply i) (r'.apply j) (rot_faces hr' i j hij)
    rw [Rubik4x4.act_comp] at h
    simp only [act, ← Perm.apply_comp, hrr', Perm.apply_id] at h
    exact h
  exact ⟨r, hr, by rw [Rubik4x4.act_comp, anchored_mono hq hq1]⟩

/-- **`G_SSQTM(4×4×4) ≥ 38`**, in the self-contained formulation of `PhysicalCube/Statement.lean`. -/
theorem lower_bound_38 : Statement := by
  obtain ⟨t, ht, hno⟩ := Rubik4x4.lower_bound_SSQTM_38
  obtain ⟨s, hs, hrel⟩ := lift_reachable ht
  refine ⟨s, hs, ?_⟩
  rintro ⟨w, hlen, hsol⟩
  apply hno
  refine ⟨w.map toMove, ?_, by simpa using hlen, ?_⟩
  · intro m hm
    obtain ⟨m0, _, rfl⟩ := List.mem_map.mp hm
    exact toMove_valid m0
  · obtain ⟨P, hP, rfl⟩ := perm_of_reachable ht
    obtain ⟨Q, hQ, hev⟩ := full_run w hP
    have hmono := mono_of_solved (rel_run w hrel) hsol
    rw [hev] at hmono ⊢
    exact isSolved_of_mono hQ hmono

end PhysicalCube
