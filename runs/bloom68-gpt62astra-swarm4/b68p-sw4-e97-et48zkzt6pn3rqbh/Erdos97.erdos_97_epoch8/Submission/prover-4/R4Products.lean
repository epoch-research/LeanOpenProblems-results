import Submission.Core

/-! Products of the moving gains, viewed in the frame of each layer. -/

noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate

namespace E97.R4

variable {ι σ : Type} [DecidableEq ι] (D : Pattern ι σ) {P : Params ι} (M : Motion P)

/-- The actual point, before factoring out its macrotriangle vertex. -/
def point (s : σ) (n : ℕ) : ℂ :=
  (∏ i ∈ D.U s \ D.F s, M.H i n) * ∏ i ∈ D.F s, M.F i n

/-- The same point in its layer's multiplicative frame. -/
def frame (s : σ) (n : ℕ) : ℂ :=
  (∏ i ∈ D.U s \ D.F s, M.H i n * P.g) * ∏ i ∈ D.F s, M.F i n / P.g

omit [DecidableEq ι] in
lemma macro_ne_zero (l : Layer) : macroPt P.g l ≠ 0 := by
  cases l <;> simp [macroPt, P.gnz]

lemma point_eq (s : σ) (n : ℕ) : point D M s n = macroPt P.g (D.layer s) * frame D M s n := by
  unfold point frame
  rw [prod_mul_distrib, prod_div_distrib]
  simp only [prod_const, card_sdiff_of_subset (D.subset s), D.sizeF s, D.sizeU s]
  cases D.layer s <;> norm_num [macroPt, Layer.size, Layer.full] <;> field_simp [P.gnz]

/-- Iterated product rule on an arbitrary finite support. -/
private lemma jet_prod (J : JetRules) (S : Finset ι) (f : ι → ℕ → ℂ) (v a : ι → ℝ)
    (h : ∀ i, Jet P.u M.e (f i) (v i) (a i)) :
    Jet P.u M.e (fun n => ∏ i ∈ S, f i n) (∑ i ∈ S, v i) (∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    constructor <;> simp [normal, tangent]
  | insert i S hi ih =>
    simpa only [prod_insert hi, sum_insert hi] using J.mul P.unit M.epos M.elim0 (h i) ih

/-- The full states introduce the same total quadratic energy per full label. -/
def offset (P : Params ι) (l : Layer) : ℝ := l.full * (kap P.u ((P.g⁻¹)^2) * smallS^2)

private lemma frame_jet (J : JetRules) (s : σ) : Jet P.u M.e (frame D M s) (phase D P s)
    (offset P (D.layer s) - kap P.u P.g * (∑ i ∈ D.U s, P.x i^2) -
      kap P.u ((P.g⁻¹)^2) * ∑ i ∈ D.F s, P.z i^2) := by
  have h := J.mul P.unit M.epos M.elim0
    (jet_prod M J (D.U s \ D.F s) _ _ _ M.jH) (jet_prod M J (D.F s) _ _ _ M.jF)
  have hv : (∑ i ∈ D.U s \ D.F s, P.x i) + (∑ i ∈ D.F s, (P.x i + P.z i)) =
      phase D P s := by
    rw [sum_add_distrib, ← add_assoc, sum_sdiff (D.subset s)]; rfl
  have ha : (∑ i ∈ D.U s \ D.F s, -(kap P.u P.g * P.x i^2)) +
      (∑ i ∈ D.F s, kap P.u P.g * (P.x i + P.z i)^2) =
      offset P (D.layer s) - kap P.u P.g * (∑ i ∈ D.U s, P.x i^2) -
        kap P.u ((P.g⁻¹)^2) * ∑ i ∈ D.F s, P.z i^2 := by
    have he := sum_congr (s₁ := D.F s) rfl (fun i _ => P.energy i)
    simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, D.sizeF] at he
    rw [sum_neg_distrib, ← mul_sum, ← mul_sum, sum_sdiff_eq_sub (D.subset s)]
    unfold offset
    linarith only [he]
  rw [← hv, ← ha]
  exact h

lemma frame_tendsto (J : JetRules) (s : σ) : Tendsto (frame D M s) atTop (𝓝 1) :=
  J.lim P.unit M.epos M.elim0 (frame_jet D M J s)

lemma frame_tangent (J : JetRules) (s : σ) :
    Tendsto (fun n => tangent P.u (frame D M s n - 1) / M.e n) atTop (𝓝 (phase D P s)) :=
  (frame_jet D M J s).tan

lemma frame_normal (J : JetRules) (s : σ) :
    Tendsto (fun n => normal P.u (frame D M s n - 1) / M.e n^2) atTop
      (𝓝 (offset P (D.layer s) - height D P s)) := by
  have h := (frame_jet D M J s).nor
  convert h using 2
  unfold height
  ring

end E97.R4
