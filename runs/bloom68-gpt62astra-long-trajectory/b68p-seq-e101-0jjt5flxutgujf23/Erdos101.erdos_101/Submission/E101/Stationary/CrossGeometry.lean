import Submission.E101.Stationary.StripWeak

/-! # Ordered crossings of two transverse whole wires

The two factors below are offset measures in the **same** sample. Nothing is
conditioned on a point being designated, or on the number of other wires through it.
The first coordinate of the plane is time, the second height.
-/

namespace E101.Stationary
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section

abbrev CrossPlane := ℝ × ℝ
abbrev WirePairs (A B : Type*) := (ℝ × A) × (ℝ × B)
abbrev MarkedCross (A B : Type*) := CrossPlane × (A × B)

/-- Pointwise transversality suffices. In particular any two separated ports work. -/
def Transverse {A B : Type*} (v : A → ℝ) (w : B → ℝ) : Prop := ∀ a b, v a ≠ w b

def crossPoint (v w H H' : ℝ) : CrossPlane :=
  let t := (H' - H) / (v - w)
  (t, H + v * t)

theorem crossPoint_solves {v w : ℝ} (hne : v ≠ w) (H H' : ℝ) :
    let q := crossPoint v w H H'
    q.2 = H + v*q.1 ∧ q.2 = H' + w*q.1 := by
  refine ⟨rfl, ?_⟩; dsimp [crossPoint]; field_simp [sub_ne_zero.mpr hne]; ring

theorem crossPoint_unique {v w H H' : ℝ} (hne : v ≠ w) {q : CrossPlane}
    (h : q.2 = H + v*q.1) (h' : q.2 = H' + w*q.1) : q = crossPoint v w H H' := by
  have ht : q.1 = (H' - H) / (v - w) := (eq_div_iff (sub_ne_zero.mpr hne)).2 (by linarith)
  exact Prod.ext ht (by simpa only [crossPoint, ← ht] using h)

variable {A B : Type*} {v : A → ℝ} {w : B → ℝ}

def crossMap (v : A → ℝ) (w : B → ℝ) (p : WirePairs A B) : MarkedCross A B :=
  (crossPoint (v p.1.2) (w p.2.2) p.1.1 p.2.1, p.1.2, p.2.2)

theorem continuous_crossMap [TopologicalSpace A] [TopologicalSpace B] (hv : Continuous v) (hw : Continuous w)
    (sep : Transverse v w) : Continuous (crossMap v w) := by
  have ht : Continuous (fun p : WirePairs A B => (p.2.1-p.1.1)/(v p.1.2-w p.2.2)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun p => sub_ne_zero.mpr (sep _ _))
  unfold crossMap crossPoint; fun_prop

variable [MeasurableSpace A] [MeasurableSpace B]

@[fun_prop] theorem measurable_crossMap (hv : Measurable v) (hw : Measurable w) : Measurable (crossMap v w) := by
  unfold crossMap crossPoint; fun_prop

/-- Actual ordered pair measure, with multiplicity. -/
def crossing (v : A → ℝ) (w : B → ℝ) (m : Measure (ℝ × A)) (n : Measure (ℝ × B)) : Measure (MarkedCross A B) :=
  (m.prod n).map (crossMap v w)

def crossScale (R : ℝ) (p : MarkedCross A B) : MarkedCross A B := ((p.1.1/R,p.1.2/R),p.2)

@[fun_prop] theorem measurable_crossScale (R : ℝ) : Measurable (crossScale (A := A) (B := B) R) := by
  unfold crossScale; fun_prop

/-- Only space is rescaled; the mass divisor is the **area**, not the observed count. -/
def empiricalCross (v : A → ℝ) (w : B → ℝ) (m : Measure (ℝ × A)) (n : Measure (ℝ × B)) (R : ℝ) :=
  (ENNReal.ofReal R⁻¹)^2 • (crossing v w m n).map (crossScale R)

theorem crossing_scale (hv : Measurable v) (hw : Measurable w) (m : Measure (ℝ × A)) (n : Measure (ℝ × B))
    [SFinite m] [SFinite n] (R : ℝ) :
    crossing v w (empiricalOffset m R) (empiricalOffset n R) = empiricalCross v w m n R := by
  simp only [empiricalOffset, crossing, empiricalCross, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.map_smul, smul_smul, sq, Measure.map_prod_map _ _ (measurable_offsetScale _) (measurable_offsetScale _),
    Measure.map_map (measurable_crossMap hv hw) ((measurable_offsetScale _).prodMap (measurable_offsetScale _)),
    Measure.map_map (measurable_crossScale _) (measurable_crossMap hv hw)]
  congr 2; funext p; refine Prod.ext ?_ rfl; apply Prod.ext <;>
    simp [crossMap, crossScale, offsetScale, crossPoint, div_eq_mul_inv] <;> ring

/-- Rerooting subtracts the lattice vector from a crossing point. -/
def crossShift (g : ℤ × ℤ) (p : MarkedCross A B) : MarkedCross A B := ((p.1.1-g.1,p.1.2-g.2),p.2)

@[fun_prop] theorem measurable_crossShift (g : ℤ × ℤ) : Measurable (crossShift (A := A) (B := B) g) := by
  unfold crossShift; fun_prop

theorem crossing_shift (hv : Measurable v) (hw : Measurable w) (sep : Transverse v w)
    (m : Measure (ℝ × A)) (n : Measure (ℝ × B)) [SFinite m] [SFinite n] (g : ℤ × ℤ) :
    crossing v w (m.map (offsetShear v g)) (n.map (offsetShear w g)) = (crossing v w m n).map (crossShift g) := by
  rw [crossing, Measure.map_prod_map _ _ (measurable_offsetShear hv _) (measurable_offsetShear hw _),
    crossing, Measure.map_map (measurable_crossShift _) (measurable_crossMap hv hw),
    Measure.map_map (measurable_crossMap hv hw) ((measurable_offsetShear hv _).prodMap (measurable_offsetShear hw _))]
  congr 1; funext p; refine Prod.ext ?_ rfl; symm
  obtain ⟨h,h'⟩ := crossPoint_solves (sep p.1.2 p.2.2) p.1.1 p.2.1
  apply crossPoint_unique (sep p.1.2 p.2.2) <;>
    dsimp only [Function.comp_apply, crossShift, crossMap, Prod.map, offsetShear] <;> linarith

theorem sigmaFinite_of_offsetSlab {m : Measure (ℝ × A)} (hm : ∀ a b, m (offsetSlab a b) < ∞) : SigmaFinite m := by
  refine ⟨⟨⟨fun k : ℕ => offsetSlab (-k) k, fun _ => trivial, fun k => hm _ _, ?_⟩⟩⟩
  apply eq_univ_of_forall; intro p
  obtain ⟨k,hk⟩ := exists_nat_gt |p.1|
  exact mem_iUnion.mpr ⟨k, (abs_lt.mp hk).1.le, (abs_lt.mp hk).2⟩

omit [MeasurableSpace A] [MeasurableSpace B] in
/-- Localize before taking products. This uses the speed cap, not any bound
on the number of wires or any compactness of the mark spaces. -/
theorem cross_preimage_subset (hv : ∀ a, |v a| ≤ 1) (hw : ∀ b, |w b| ≤ 1) (sep : Transverse v w)
    {U : Set CrossPlane} {D : ℝ} (hU : ∀ q ∈ U, |q.1| + |q.2| < D) :
    crossMap v w ⁻¹' (Prod.fst ⁻¹' U) ⊆ offsetSlab (-D) D ×ˢ offsetSlab (-D) D := by
  intro p hp
  let q := (crossMap v w p).1
  have hb := hU q hp
  obtain ⟨h,h'⟩ := crossPoint_solves (sep p.1.2 p.2.2) p.1.1 p.2.1
  have aux (H u : ℝ) (he : q.2 = H + u*q.1) (hu : |u| ≤ 1) : H ∈ Ico (-D) D := by
    have : |H| < D := calc
      |H| = |q.2 - u*q.1| := by rw [he]; ring_nf
      _ ≤ |q.2| + |u*q.1| := abs_sub _ _
      _ ≤ |q.2| + 1 * |q.1| := by rw [abs_mul]; gcongr
      _ < D := by linarith
    exact ⟨(abs_lt.mp this).1.le, (abs_lt.mp this).2⟩
  exact ⟨aux _ _ h (hv _), aux _ _ h' (hw _)⟩

theorem crossing_restrict_offsets (hv : Measurable v) (hw : Measurable w) (m : Measure (ℝ × A))
    (n : Measure (ℝ × B)) [SFinite m] [SFinite n] {s : Set (MarkedCross A B)} (hs : MeasurableSet s)
    {t : Set (ℝ × A)} {u : Set (ℝ × B)} (hsub : crossMap v w ⁻¹' s ⊆ t ×ˢ u) :
    (crossing v w (m.restrict t) (n.restrict u)).restrict s = (crossing v w m n).restrict s := by
  simp only [crossing, Measure.restrict_map (measurable_crossMap hv hw) hs, Measure.prod_restrict,
    Measure.restrict_restrict_of_subset hsub]

end
end E101.Stationary
