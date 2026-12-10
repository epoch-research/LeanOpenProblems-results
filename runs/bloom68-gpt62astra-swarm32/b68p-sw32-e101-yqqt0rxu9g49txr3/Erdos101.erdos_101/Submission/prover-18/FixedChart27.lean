import Submission.MeasChart27
import Submission.ConullCore27

/-!
# A fixed embedded field and Borel rational coordinates on an ergodic component
-/

namespace Erdos101.FixedChart

open MeasureTheory Set Filter Matrix

variable {K R I J H : Type*} [Field K] [Fintype R] [DecidableEq R]

def RayChange (p : I ≃ J) (q : Matrix R I K) (w : Matrix R J K) : Prop :=
  ∃ (A : Matrix R R K) (c : I → K), IsUnit A ∧ (∀ i, c i ≠ 0) ∧
    ∀ j i, w j (p i) = c i * (A*q) j i

omit [DecidableEq R] in
private theorem mul_change {p : I ≃ J} {q : Matrix R I K} {w : Matrix R J K}
    {A : Matrix R R K} {c : I → K} (he : ∀ j i, w j (p i) = c i * (A*q) j i)
    (B : Matrix R R K) (j : R) (i : I) : (B*w) j (p i) = c i * ((B*A)*q) j i := by
  rw [Matrix.mul_assoc, Matrix.mul_apply (M := B) (N := w), Matrix.mul_apply (M := B) (N := A*q), Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [he]; ring

variable {p : I ≃ J} {q : Matrix R I K} {w : Matrix R J K}


theorem RayChange.symm (h : RayChange p q w) : RayChange p.symm w q := by
  obtain ⟨A,c,hA,hc,he⟩ := h
  refine ⟨A⁻¹, fun i ↦ (c (p.symm i))⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr hA,
    fun i ↦ inv_ne_zero (hc _), fun j i ↦ ?_⟩
  obtain ⟨i,rfl⟩ := p.surjective i
  change q j (p.symm (p i)) = (c (p.symm (p i)))⁻¹ * _
  rw [p.symm_apply_apply, mul_change he, Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.one_mul, inv_mul_cancel_left₀ (hc i)]

theorem RayChange.trans {p' : J ≃ H} {z : Matrix R H K} (h : RayChange p q w)
    (h' : RayChange p' w z) : RayChange (p.trans p') q z := by
  obtain ⟨A,c,hA,hc,he⟩ := h
  obtain ⟨B,d,hB,hd,hf⟩ := h'
  exact ⟨B*A, fun i ↦ d (p i)*c i, hB.mul hA, fun i ↦ mul_ne_zero (hd _) (hc _), fun j i ↦ by
    rw [Equiv.trans_apply, hf, mul_change he, mul_assoc]⟩

theorem RayChange.chartable {q : Matrix R I ℝ} {w : Matrix R J ℝ} (h : RayChange p q w)
    (C : IntermediateField ℚ ℝ) : MeasChart.Chartable C q ↔ MeasChart.Chartable C w := by
  obtain ⟨A,c,hA,hc,he⟩ := h
  exact MeasChart.chartable_relab_iff C A hA p.symm (c ∘ p.symm) (fun i ↦ hc _) fun j i ↦ by
    simpa only [p.apply_symm_apply, Function.comp_apply] using he j (p.symm i)

theorem RayChange.descend {F : Type*} [Field F] [Infinite F] [Algebra F K]
    {q : Matrix R I F} {w : Matrix R J F}
    (h : RayChange p (q.map (algebraMap F K)) (w.map (algebraMap F K))) : RayChange p q w := by
  obtain ⟨A,c,hA,hc,he⟩ := h
  obtain ⟨B,d,hB,hd,hq⟩ := RayMatrixDescent.exists_reprojection q (w.submatrix id p) A c hA hc
    (fun j i ↦ (he j i).symm)
  exact ⟨B,d,hB,hd,fun j i ↦ (hq j i).symm⟩

abbrev JointErgodic {G X : Type*} [MeasurableSpace X] (μ : Measure X) (T : G → X → X) : Prop :=
  ∀ s : Set X, MeasurableSet s → (∀ g, T g ⁻¹' s =ᵐ[μ] s) → (∀ᵐ x ∂μ, x ∈ s) ∨ ∀ᵐ x ∂μ, x ∉ s

variable {G X : Type*} [MeasurableSpace X] [Countable I]
variable {T : G → X → X} {μ : Measure X} {ρ : G → X → Equiv.Perm I} {Q : X → Matrix R I ℝ}

theorem exists_ae_field [IsProbabilityMeasure μ] (he : JointErgodic μ T)
    (hq : ∀ j i, Measurable fun x ↦ Q x j i)
    (hQ : ∀ᵐ x ∂μ, ∃ C : IntermediateField ℚ ℝ, NumberField C ∧ MeasChart.Chartable C (Q x))
    (hm : ∀ g, ∀ᵐ x ∂μ, RayChange (ρ g x) (Q x) (Q (T g x))) :
    ∃ C : IntermediateField ℚ ℝ, NumberField C ∧ ∀ᵐ x ∂μ, MeasChart.Chartable C (Q x) := by
  classical
  obtain ⟨menu, hr, hcount⟩ := NumberMenu27.numberField_menu ℝ
  have hC (n : ℕ) : NumberField (menu n) := hr.le (mem_range_self n)
  let good (n : ℕ) := {x | MeasChart.Chartable (menu n) (Q x)}
  have hinv (n g) : T g ⁻¹' good n =ᵐ[μ] good n := by
    filter_upwards [hm g] with x h using propext (h.chartable (menu n)).symm
  have hzero (n) := he (good n) (MeasChart.measurableSet_chartable _ (hcount n) hq) (hinv n)
  by_contra hn
  have hnone (n : ℕ) : ∀ᵐ x ∂μ, x ∉ good n := (hzero n).resolve_left (fun h ↦ hn ⟨_, hC n, h⟩)
  obtain ⟨x, hx, C, hnf, hxC⟩ := ((ae_all_iff.mpr hnone).and hQ).exists
  obtain ⟨n,rfl⟩ := hr.ge hnf
  exact hx n hxC

structure Realization (C : IntermediateField ℚ ℝ) (μ : Measure X) (Q : X → Matrix R I ℝ) where
  frame : X → Matrix R R ℝ
  scale : X → I → ℝ
  point : X → I → R → C
  measurable_frame : ∀ j r, Measurable fun x ↦ frame x j r
  measurable_scale : ∀ i, Measurable fun x ↦ scale x i
  measurable_fiber : ∀ i j c, MeasurableSet {x | point x i j = c}
  frame_unit : ∀ x, IsUnit (frame x)
  scale_ne : ∀ x i, scale x i ≠ 0
  compare : ∀ᵐ x ∂μ, ∀ j i, (point x i j : ℝ) = scale x i * (frame x * Q x) j i

namespace Realization

omit [Countable I]

variable {C : IntermediateField ℚ ℝ} (D : Realization C μ Q)

def mat (x : X) : Matrix R I C := Matrix.of fun j i ↦ D.point x i j

theorem measurable_point [Countable C] [MeasurableSpace C] (i : I) : Measurable fun x ↦ D.point x i := by
  apply measurable_pi_iff.mpr
  intro j
  exact measurable_to_countable' fun c ↦ D.measurable_fiber i j c

theorem change : ∀ᵐ x ∂μ, RayChange (.refl I) (Q x) ((D.mat x).map (algebraMap C ℝ)) := by
  filter_upwards [D.compare] with x h using ⟨D.frame x, D.scale x, D.frame_unit x, D.scale_ne x, h⟩

theorem transport (hT : ∀ g, Measure.QuasiMeasurePreserving (T g) μ μ)
    (hm : ∀ g, ∀ᵐ x ∂μ, RayChange (ρ g x) (Q x) (Q (T g x))) (g : G) :
    ∀ᵐ x ∂μ, RayChange (ρ g x) (D.mat x) (D.mat (T g x)) := by
  filter_upwards [D.change, hm g, (hT g).ae D.change] with x h1 h h2
  exact ((h1.symm.trans h).trans h2).descend

theorem zero_iff : ∀ᵐ x ∂μ, ∀ i, D.point x i = 0 ↔ (Q x).col i = 0 := by
  filter_upwards [D.compare] with x h i
  have eqv : (fun j ↦ (D.point x i j : ℝ)) = D.scale x i • ((D.frame x) *ᵥ (Q x).col i) :=
    funext fun j ↦ h j i
  have hzero : D.point x i = 0 ↔ (fun j ↦ (D.point x i j : ℝ)) = 0 :=
    ⟨fun he ↦ funext fun j ↦ by simp [he], fun he ↦ funext fun j ↦ Subtype.ext (congrFun he j)⟩
  rw [hzero, eqv, smul_eq_zero, or_iff_right (D.scale_ne x i),
    ← Matrix.mulVec_zero (D.frame x), (Matrix.mulVec_injective_of_isUnit (D.frame_unit x)).eq_iff, Matrix.mulVec_zero]

end Realization

theorem realize_ae (C : IntermediateField ℚ ℝ) (hct : (C : Set ℝ).Countable)
    (hq : ∀ j i, Measurable fun x ↦ Q x j i) (hc : ∀ᵐ x ∂μ, MeasChart.Chartable C (Q x)) :
    Nonempty (Realization C μ Q) := by
  classical
  let S := {x | MeasChart.Chartable C (Q x)}
  have hS := MeasChart.measurableSet_chartable C hct hq
  let Q' (x : X) : Matrix R I ℝ := Matrix.of fun j i ↦ if x ∈ S then Q x j i else 0
  have eq_on {x} (h : x ∈ S) : Q' x = Q x := Matrix.ext fun _ _ ↦ if_pos h
  have eq_off {x} (h : x ∉ S) : Q' x = 0 := Matrix.ext fun _ _ ↦ if_neg h
  have hm (j : R) (i : I) : Measurable fun x ↦ Q' x j i := by
    exact Measurable.ite (p := fun x ↦ x ∈ S) hS (hq j i) measurable_const
  have hgood (x) : MeasChart.Chartable C (Q' x) := by
    by_cases h : x ∈ S
    · rw [eq_on h]; exact h
    · rw [eq_off h]
      exact ⟨1, fun _ ↦ 1, isUnit_one, fun _ ↦ one_ne_zero, by simp⟩
  obtain ⟨B,d,hB,hd,hcomp⟩ := MeasChart.choose_chart C hct hm hgood
  let w (x : X) (i : I) (j : R) : C := ⟨d x i * (B x * Q' x) j i, (hcomp x).2.2 j i⟩
  refine ⟨⟨B,d,w,hB,hd, ?_,fun x ↦ (hcomp x).1,fun x ↦ (hcomp x).2.1,?_⟩⟩
  · intro i j c
    simp only [Subtype.ext_iff, w, Matrix.mul_apply]
    exact measurableSet_eq_fun ((hd i).mul (Finset.univ.measurable_sum
      (fun r _ ↦ (hB j r).mul (hm r i)))) measurable_const
  · filter_upwards [hc] with x hx j i
    have h : x ∈ S := hx
    change d x i * (B x * Q' x) j i = _
    rw [eq_on h]

theorem exists_realization [IsProbabilityMeasure μ] (he : JointErgodic μ T)
    (hq : ∀ j i, Measurable fun x ↦ Q x j i)
    (hQ : ∀ᵐ x ∂μ, ∃ C : IntermediateField ℚ ℝ, NumberField C ∧ MeasChart.Chartable C (Q x))
    (hm : ∀ g, ∀ᵐ x ∂μ, RayChange (ρ g x) (Q x) (Q (T g x))) :
    ∃ C : IntermediateField ℚ ℝ, NumberField C ∧ Nonempty (Realization C μ Q) := by
  obtain ⟨C,hC,h⟩ := exists_ae_field he hq hQ hm
  exact ⟨C,hC,realize_ae C (NumberMenu27.numberField_carrier_countable ℝ C hC) hq h⟩

end Erdos101.FixedChart
