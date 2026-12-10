import Submission.MaxFlat24

/-! Unit suspension of stationary lattice shifts, retaining actual line coefficients.
Useful for chart data or invariant selections originally defined only on integer translates. -/
noncomputable section
namespace E101Susp24
open Set Function Filter MeasureTheory E101MaxFlat24
open scoped ENNReal

abbrev Plane := ℝ × ℝ
abbrev Site := ℤ × ℤ
abbrev Phase := UnitAddCircle × UnitAddCircle
abbrev phase : Measure Phase := volume.prod volume

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
instance : IsProbabilityMeasure phase := by dsimp [phase]; infer_instance

/-- The embedding of integer translations. -/
def emb (n : Site) : Plane := ((n.1 : ℝ),(n.2 : ℝ))

def cell (x : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 x
lemma cell_measurable : Measurable cell := measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
lemma cell_mem (x : UnitAddCircle) : cell x ∈ Ico (0:ℝ) 1 := by simpa only [cell, zero_add] using (AddCircle.equivIco 1 0 x).2
@[simp] lemma cell_coe (x : ℝ) : cell (x : UnitAddCircle) = Int.fract x := by simp [cell]
@[simp] lemma coe_cell (x : UnitAddCircle) : ((cell x : ℝ) : UnitAddCircle) = x := AddCircle.coe_equivIco
@[simp] lemma circ_int (n : ℤ) : ((n : ℝ) : UnitAddCircle) = 0 := by
  rw [← mul_one (n : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]

def point (x : Phase) : Plane := (cell x.1, cell x.2)
def wrap (t : Plane) : Phase := ((t.1 : UnitAddCircle),(t.2 : UnitAddCircle))
def rot (t : Plane) (x : Phase) : Phase := wrap t + x
def jump (t : Plane) (x : Phase) : Site := (⌊cell x.1 + t.1⌋, ⌊cell x.2 + t.2⌋)

@[fun_prop] lemma point_measurable : Measurable point := (cell_measurable.comp measurable_fst).prodMk (cell_measurable.comp measurable_snd)
@[fun_prop] lemma wrap_measurable : Measurable wrap := (AddCircle.measurable_mk'.comp measurable_fst).prodMk (AddCircle.measurable_mk'.comp measurable_snd)
@[fun_prop] lemma rot_measurable : Measurable (uncurry rot) := (wrap_measurable.comp measurable_fst).add measurable_snd
@[fun_prop] lemma jump_measurable : Measurable (uncurry jump) := by
  apply Measurable.prodMk <;> apply Int.measurable_floor.comp <;> apply Measurable.add
  · exact (cell_measurable.comp measurable_fst).comp measurable_snd
  · exact measurable_fst.comp measurable_fst
  · exact (cell_measurable.comp measurable_snd).comp measurable_snd
  · exact measurable_snd.comp measurable_fst

@[simp] lemma wrap_point (x : Phase) : wrap (point x) = x := by ext <;> simp [wrap,point]
lemma rot_add (t h : Plane) (x : Phase) : rot t (rot h x) = rot (t+h) x := by
  rw [rot,rot,rot, ← add_assoc]; rfl
@[simp] lemma rot_emb (n : Site) (x : Phase) : rot (emb n) x = x := by ext <;> simp [rot,wrap,emb]
@[simp] lemma jump_emb (n : Site) (x : Phase) : jump (emb n) x = n := by
  exact Prod.ext (by simp [jump,emb,Int.floor_eq_zero_iff.mpr (cell_mem x.1)]) (by simp [jump,emb,Int.floor_eq_zero_iff.mpr (cell_mem x.2)])
private lemma cell_add (t : ℝ) (x : UnitAddCircle) : cell ((t:UnitAddCircle)+x) = cell x + t - ⌊cell x+t⌋ := by
  rw [←coe_cell x, ← AddCircle.coe_add, cell_coe, Int.fract, coe_cell, add_comm t]
lemma point_rot (t : Plane) (x : Phase) : point (rot t x) = point x + t - emb (jump t x) :=
  Prod.ext (cell_add t.1 x.1) (cell_add t.2 x.2)
lemma jump_add (t h : Plane) (x : Phase) : jump t (rot h x) + jump h x = jump (t+h) x := by
  have h1 := congrArg Prod.fst (point_rot h x)
  have h2 := congrArg Prod.snd (point_rot h x)
  change cell (rot h x).1 = cell x.1 + h.1 - (↑(jump h x).1:ℝ) at h1
  change cell (rot h x).2 = cell x.2 + h.2 - (↑(jump h x).2:ℝ) at h2
  ext
  · change ⌊cell (rot h x).1 + t.1⌋ + (jump h x).1 = ⌊cell x.1 + (t.1+h.1)⌋
    rw [h1, show cell x.1+h.1-(↑(jump h x).1:ℝ)+t.1 = cell x.1+(t.1+h.1)-(↑(jump h x).1:ℝ) by ring, Int.floor_sub_intCast]; omega
  · change ⌊cell (rot h x).2 + t.2⌋ + (jump h x).2 = ⌊cell x.2 + (t.2+h.2)⌋
    rw [h2, show cell x.2+h.2-(↑(jump h x).2:ℝ)+t.2 = cell x.2+(t.2+h.2)-(↑(jump h x).2:ℝ) by ring, Int.floor_sub_intCast]; omega

variable {X : Type*} [MeasurableSpace X]

def step (T : Site → X → X) (t : Plane) (z : Phase × X) := (rot t z.1, T (jump t z.1) z.2)
def lifted {A : Type*} (f : Site → X → A) (t : Plane) (z : Phase × X) := f (jump t z.1) z.2

lemma lifted_measurable {A : Type*} [MeasurableSpace A] {f : Site → X → A} (h : ∀ n, Measurable (f n)) :
    Measurable (uncurry (lifted f)) := by
  have hf : Measurable (uncurry f) := measurable_from_prod_countable_right h
  exact hf.comp ((jump_measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
lemma step_measurable {T : Site → X → X} (h : ∀ n, Measurable (T n)) : Measurable (uncurry (step T)) :=
  (rot_measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (lifted_measurable h)
omit [MeasurableSpace X] in
@[simp] lemma step_emb (T : Site → X → X) (n : Site) (z : Phase × X) : step T (emb n) z = (z.1,T n z.2) := by simp [step]
omit [MeasurableSpace X] in
@[simp] lemma lifted_emb {A : Type*} (f : Site → X → A) (n : Site) (z : Phase × X) : lifted f (emb n) z = f n z.2 := by simp [lifted]
omit [MeasurableSpace X] in
lemma step_add {T : Site → X → X} (h : ∀ n m x, T n (T m x) = T (n+m) x) (t u : Plane) (z : Phase × X) :
    step T t (step T u z) = step T (t+u) z := Prod.ext (rot_add ..) (by dsimp only [step]; rw [h, jump_add])
omit [MeasurableSpace X] in
lemma step_zero {T : Site → X → X} (h : ∀ x, T 0 x = x) (z : Phase × X) : step T 0 z = z := by
  rw [show (0:Plane) = emb 0 by ext <;> simp [emb]]
  simp [h]
lemma rot_preserving (t : Plane) : MeasurePreserving (rot t) phase phase := measurePreserving_add_left phase _
lemma step_preserving {T : Site → X → X} {μ : Measure X} [SFinite μ] (h : ∀ n, MeasurePreserving (T n) μ μ) (t : Plane) :
    MeasurePreserving (step T t) (phase.prod μ) (phase.prod μ) :=
  (rot_preserving t).skew_product (g := fun a x => T (jump t a) x) (show Measurable (lifted T t) from (lifted_measurable (fun n => (h n).measurable)).of_uncurry_left) (ae_of_all _ (fun a => (h (jump t a)).map_eq))

/-- Ergodicity for the original integer action suffices; single horizontal and
vertical shifts need not themselves be ergodic. Invariance is modulo null for each time. -/
theorem step_ergodic {T : Site → X → X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : ∀ n, MeasurePreserving (T n) μ μ) (he : JointErgodic μ T) : JointErgodic (phase.prod μ) (step T) := by
  intro s hs hinv
  let sec (p : Phase) := Prod.mk p ⁻¹' s
  have hsec (p) : MeasurableSet (sec p) := measurable_prodMk_left hs
  let b : Set Phase := {p | μ (sec p) ≠ 0}
  have hb : MeasurableSet b := measurable_measure_prodMk_left hs (measurableSet_singleton 0).compl
  have hinv' (t : Plane) : ∀ᵐ p ∂phase, ∀ᵐ x ∂μ, step T t (p,x) ∈ s ↔ (p,x) ∈ s :=
    Measure.ae_ae_of_ae_prod (hinv t).mem_iff
  have hbinv (g : Phase) : (g + ·) ⁻¹' b =ᵐ[phase] b := by
    filter_upwards [hinv' (point g)] with p hp
    have hz : T (jump (point g) p) ⁻¹' sec (g+p) =ᵐ[μ] sec p := by
      filter_upwards [hp] with x hx
      change ((g+p, T (jump (point g) p) x) ∈ s) = ((p,x) ∈ s)
      exact propext (by simpa only [step, rot, wrap_point] using hx)
    have hpres := (hT (jump (point g) p)).measure_preimage (hsec (g+p)).nullMeasurableSet
    change (μ (sec (g+p)) ≠ 0) = (μ (sec p) ≠ 0)
    exact congrArg (· ≠ 0) (hpres.symm.trans (measure_congr hz))
  let : ErgodicVAdd Phase Phase phase := instErgodicVAddOfIsAddLeftInvariant
  have hbool := eventuallyConst_set.mp (ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Phase) hb hbinv)
  have hsect (n : Site) : ∀ᵐ p ∂phase, T n ⁻¹' sec p =ᵐ[μ] sec p := by
    filter_upwards [hinv' (emb n)] with p hp
    filter_upwards [hp] with x hx
    change ((p, T n x) ∈ s) = ((p,x) ∈ s)
    exact propext (by simpa only [step_emb] using hx)
  rcases hbool with hone | hzero
  · left
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    filter_upwards [hone, ae_all_iff.mpr hsect] with p hp hi
    exact (he (sec p) (hsec p) hi).resolve_right (fun h => hp (measure_eq_zero_iff_ae_notMem.mpr h))
  · right
    apply (Measure.ae_prod_iff_ae_ae hs.compl).mpr
    filter_upwards [hzero] with p hp
    exact measure_eq_zero_iff_ae_notMem.mp (not_ne_iff.mp hp)

#print axioms step_add
#print axioms step_preserving
#print axioms step_ergodic
end E101Susp24
