import Submission.L2Rep10

/-! # The translation/rotation representation associated to a law of proper colorings -/
noncomputable section
open Set Filter MeasureTheory
open scoped InnerProductSpace
namespace HN
variable {A Ω : Type*} [NormedField A] [MeasurableSpace Ω] {k : ℕ} {μ : Measure Ω}

/-- Data of an invariant random coloring, prior to passing to its Hilbert space. -/
structure ColorLawData (A : Type*) [NormedField A] (k : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) where
  color : Ω → A → Fin k
  measurable_color : ∀ a, Measurable (fun w => color w a)
  color_injective : Function.Injective color
  proper : ∀ w x y, ‖x - y‖ = 1 → color w x ≠ color w y
  shift : A → Ω → Ω
  shift_preserving : ∀ a, MeasurePreserving (shift a) μ μ
  shift_eval : ∀ a w x, color (shift a w) x = color w (x+a)
  rotate : ∀ u : A, ‖u‖ = 1 → Ω → Ω
  rotate_preserving : ∀ u hu, MeasurePreserving (rotate u hu) μ μ
  rotate_eval : ∀ u hu w x, color (rotate u hu w) x = color w (u*x)

namespace ColorLawData
variable (D : ColorLawData A k μ)

def T (a : A) : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  pullL2 (D.shift_preserving a) (D.shift_preserving (-a)) fun w =>
    D.color_injective (funext fun x => by simp [D.shift_eval])

def R (u : A) (hu : ‖u‖ = 1) : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ :=
  pullL2 (D.rotate_preserving u hu) (D.rotate_preserving u⁻¹ (by simp [hu])) fun w =>
    D.color_injective (funext fun x => by
      have h0 : u ≠ 0 := fun h => by simp [h] at hu
      simp [D.rotate_eval, h0])

lemma T_zero (f : Lp ℝ 2 μ) : D.T 0 f = f := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving f (D.shift_preserving 0)).trans (Eventually.of_forall fun w => ?_)
  exact congrArg f (D.color_injective (funext fun x => by simp [D.shift_eval]))

lemma T_add (a b : A) (f : Lp ℝ 2 μ) : D.T (a+b) f = D.T a (D.T b f) := by
  apply Lp.ext
  rw [T, T, T, pullL2_apply, pullL2_apply, pullL2_apply, ← Lp.compMeasurePreserving_comp_apply]
  refine (Lp.coeFn_compMeasurePreserving ..).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving ..).symm
  refine Eventually.of_forall fun w => ?_
  exact congrArg f (D.color_injective (funext fun x => by simp [Function.comp_apply, D.shift_eval,add_comm a b,add_assoc]))

lemma R_T (u : A) (hu : ‖u‖ = 1) (a : A) (f : Lp ℝ 2 μ) :
    D.R u hu (D.T a f) = D.T (u*a) (D.R u hu f) := by
  apply Lp.ext
  simp only [R, T, pullL2_apply, ← Lp.compMeasurePreserving_comp_apply]
  refine (Lp.coeFn_compMeasurePreserving ..).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving ..).symm
  refine Eventually.of_forall fun w => ?_
  exact congrArg f (D.color_injective (funext fun x => by simp [Function.comp_apply, D.rotate_eval,D.shift_eval,mul_add]))

lemma coeFn_T (a : A) (f : Lp ℝ 2 μ) : ⇑(D.T a f) =ᵐ[μ] f ∘ D.shift a :=
  Lp.coeFn_compMeasurePreserving _ (D.shift_preserving a)

lemma T_posPart (a : A) (f : Lp ℝ 2 μ) : D.T a (Lp.posPart f) = Lp.posPart (D.T a f) := pullL2_posPart ..

lemma T_nonneg (a : A) {f : Lp ℝ 2 μ} (hf : 0 ≤ f) : 0 ≤ D.T a f := by
  apply (Lp.coeFn_nonneg _).1
  filter_upwards [D.coeFn_T a f, (D.shift_preserving a).quasiMeasurePreserving.ae ((Lp.coeFn_nonneg _).2 hf)] with w hw hx
  rw [hw]
  exact hx

variable [IsFiniteMeasure μ]

def coord (a : A) (i : Fin k) : Lp ℝ 2 μ := colorL2 (D.measurable_color a) i

lemma T_coord (a x : A) (i : Fin k) : D.T a (D.coord x i) = D.coord (x+a) i :=
  pullL2_colorL2 _ _ _ _ _ (fun w => D.shift_eval a w x) i

lemma R_coord (u : A) (hu : ‖u‖ = 1) (x : A) (i : Fin k) :
    D.R u hu (D.coord x i) = D.coord (u*x) i :=
  pullL2_colorL2 _ _ _ _ _ (fun w => D.rotate_eval u hu w x) i

lemma R_root (u : A) (hu : ‖u‖ = 1) (i : Fin k) : D.R u hu (D.coord 0 i) = D.coord 0 i := by
  rw [D.R_coord, mul_zero]

lemma coord_nonneg (x : A) (i : Fin k) : 0 ≤ D.coord x i := colorL2_nonneg ..
lemma coord_sum (x : A) : ∑ i, D.coord x i = Lp.const 2 μ (1 : ℝ) := colorL2_sum ..
lemma T_const (x : A) (q : ℝ) : D.T x (Lp.const 2 μ q) = Lp.const 2 μ q := pullL2_const ..
lemma inner_root_unit (a : A) (hu : ‖a‖ = 1) (i : Fin k) :
    ⟪D.coord 0 i, D.T a (D.coord 0 i)⟫_ℝ = 0 := by
  rw [D.T_coord, zero_add]
  exact inner_colorL2_zero_of_ne _ _ (fun w => D.proper w 0 a (by simpa using hu)) i
end ColorLawData
end HN
