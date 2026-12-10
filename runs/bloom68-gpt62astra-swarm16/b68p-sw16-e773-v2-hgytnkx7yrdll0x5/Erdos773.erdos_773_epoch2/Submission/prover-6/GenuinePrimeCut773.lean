import Submission.FlatDegenerate773
import Submission.FrameWindowPhysicalRow
import Submission.Interfaces
import Submission.Bias

/-! # Deleting a closed strip of short pairs from the genuine frame test

All weights are those of the original flat law. Cutting short pairs neither
renormalizes the outer sum nor changes either of the two long intervals.
-/

noncomputable section
namespace Erdos773.GenuinePrimeCut
open Finset
open FlatLaw (Row support weight z)

/-- The closed near strip is discarded, including its boundary. -/
abbrev Far (r : ℕ) (b : ℕ × ℕ) : Prop := (r:ℤ) < |(b.1:ℤ) - b.2|

def shortRows (P : Finset ℕ) (r : ℕ) : Finset (ℕ × ℕ) := (P ×ˢ P).filter (Far r)

/-- The original weighted test with the genuine four-distinct-absolute-roots mask. -/
def masked (P : Finset ℕ) (S V : ℕ) (F : Row → ℂ) : ℂ :=
  ∑ u ∈ support P S V, if FlatDegenerate.DistinctAbs u then (weight P S V u : ℂ) * F u else 0

/-- Exact disintegration for *any* test and short-pair cut, even for an empty pool.
The weight outside `boxMean` is the original ordered-pair weight. -/
theorem sum_cut_eq_boxes (P : Finset ℕ) (S V : ℕ) (K : ℕ × ℕ → Prop) [DecidablePred K]
    (F : Row → ℂ) :
    (∑ u ∈ support P S V, if K u.1 then (weight P S V u : ℂ) * F u else 0) =
      ∑ b ∈ (P ×ˢ P).filter K, ((1 / (P.card:ℝ)^2 : ℝ) : ℂ) *
        OddPrimeWindow.boxMean (S/(b.1*b.2)) V (fun v ↦ F (b,v)) := by
  rw [FlatLaw.sum_support, sum_filter, sum_product]
  refine sum_congr rfl fun m _ ↦ sum_congr rfl fun n _ ↦ ?_
  by_cases hk : K (m,n)
  · simp only [if_pos hk, weight, OddPrimeWindow.boxMean, OddPrimeWindow.volume,
      FlatLaw.box, OddPrimeWindow.box, ← mul_sum]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp [hk]

/-- Complex test comparison. The first loss pays for undoing the genuine mask;
the second pays for the original mass of the removed short pairs. -/
theorem norm_masked_sub_cut {P : Finset ℕ} {M L : ℕ} (hL : 0 < L)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) (r : ℕ) (F : Row → ℂ)
    (hF : ∀ u ∈ support P (2*M*(M*L)) L, ‖F u‖ ≤ 1) :
    ‖masked P (2*M*(M*L)) L F -
      ∑ b ∈ shortRows P r, ((1 / (P.card:ℝ)^2 : ℝ) : ℂ) *
        OddPrimeWindow.boxMean (2*M*(M*L)/(b.1*b.2)) L (fun v ↦ F (b,v))‖ ≤
        (2*(r:ℝ)+2)/P.card + 16/L := by
  let S := 2*M*(M*L)
  let full := ∑ u ∈ support P S L, (weight P S L u : ℂ) * F u
  let cut := ∑ u ∈ support P S L, if Far r u.1 then (weight P S L u : ℂ) * F u else 0
  have hgen : ‖masked P S L F - full‖ ≤ 1/(P.card:ℝ) + 16/L := by
    refine le_trans ?_ (FlatDegenerate.mass_not_distinctAbs_le hL hp)
    simpa only [masked, full, one_mul, Complex.real_smul] using
      FlatDegenerate.norm_mask_error P S L FlatDegenerate.DistinctAbs F 1 (fun u hu _ ↦ hF u hu)
  have hnear : ‖cut - full‖ ≤ (2*(r:ℝ)+1)/P.card := by
    refine le_trans ?_ (FlatDegenerate.mass_near_le P S L r)
    change ‖cut - full‖ ≤ FlatDegenerate.mass P S L (fun u ↦ |(u.1.1:ℤ)-u.1.2| ≤ (r:ℤ))
    simpa only [cut, full, one_mul, Complex.real_smul, Far, not_lt] using
      FlatDegenerate.norm_mask_error P S L (fun u ↦ Far r u.1) F 1 (fun u hu _ ↦ hF u hu)
  rw [shortRows, ← sum_cut_eq_boxes]
  change ‖masked P S L F - cut‖ ≤ _
  calc
    _ ≤ ‖masked P S L F - full‖ + ‖full - cut‖ := by
      simpa only [dist_eq_norm] using dist_triangle (masked P S L F) full cut
    _ ≤ (1/(P.card:ℝ) + 16/L) + (2*(r:ℝ)+1)/P.card :=
      add_le_add hgen ((norm_sub_rev ..).le.trans hnear)
    _ = _ := by ring

/-- The complex-valued word on signed integers used by the physical window. -/
abbrev cword {N : ℕ} (w : Fin N → ℝ) (x : ℤ) : ℂ := (Bias.evenExt w x : ℂ)

theorem cword_off {N : ℕ} (w : Fin N → ℝ) (x : ℤ) (hx : x ∉ Bias.box N) : cword w x = 0 := by
  simp only [cword, Bias.evenExt_off w hx, Complex.ofReal_zero]

theorem norm_cword_le_one {N : ℕ} {w : Fin N → ℝ} (hw : ∀ x, |w x| ≤ 1) (x : ℤ) :
    ‖cword w x‖ ≤ 1 := by
  simpa only [cword, Complex.norm_real, Real.norm_eq_abs] using Bias.abs_evenExt_le_one hw x

/-- No mask or slot permutation: evaluates the words in geometric order. -/
def fourTest (G : Fin 4 → ℤ → ℂ) (u : Row) : ℂ :=
  G 0 (z u 0) * G 1 (z u 1) * G 2 (z u 2) * G 3 (z u 3)

theorem norm_fourTest_le_one {G : Fin 4 → ℤ → ℂ} (hG : ∀ i x, ‖G i x‖ ≤ 1) (u : Row) :
    ‖fourTest G u‖ ≤ 1 := by
  simp only [fourTest, norm_mul]
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hG 0 _) (norm_nonneg _) (hG 1 _))
    (norm_nonneg _) (hG 2 _)) (norm_nonneg _) (hG 3 _)

/-- In `Terminal.physical` the formal arguments are `(w₀,w₁,w₃,w₂)`.
After evaluation in signed physical coordinates, the four factors are `(w₀,w₁,w₂,w₃)`. -/
theorem ofReal_physical {N : ℕ} (P : Finset ℕ) (S V : ℕ) (w : Terminal.Words N) :
    (Terminal.physical (FrameForm.form N (support P S V) (weight P S V) z) w : ℂ) =
      masked P S V (fourTest (fun i ↦ cword (w i))) := by
  rw [Terminal.physical, FrameForm.form_apply, Complex.ofReal_sum, masked]
  apply sum_congr rfl; intro u _
  by_cases h : FrameForm.genuine (z u)
  · rw [if_pos h, if_pos (show FlatDegenerate.DistinctAbs u from h)]
    simp only [Complex.ofReal_mul]
    rfl
  · rw [if_neg h, if_neg (show ¬FlatDegenerate.DistinctAbs u from h), Complex.ofReal_zero]

/-- Generic four-word comparison, directly with the original physical row mean.
There is no compact-support, reality or evenness requirement for this comparison. -/
theorem norm_masked_sub_rows {M L N : ℕ} {P : Finset ℕ} (hM : 0 < M) (hL : 0 < L)
    (hN : N = M*L) (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) (r : ℕ) (G : Fin 4 → ℤ → ℂ)
    (hG : ∀ i x, ‖G i x‖ ≤ 1) :
    ‖masked P (2*M*(M*L)) L (fourTest G) -
      ∑ b ∈ shortRows P r, ((1 / (P.card:ℝ)^2 : ℝ) : ℂ) *
        FrameWindowPhysical.rowMean M N b (G 0) (G 1) (G 2) (G 3)‖ ≤
        (2*(r:ℝ)+2)/P.card + 16/L := by
  subst N
  simp only [FrameWindowPhysical.rowMean, FrameWindowPhysical.height_mul hM]
  exact norm_masked_sub_cut hL hp r (fourTest G) (fun u _ ↦ norm_fourTest_le_one hG u)

/-- From a genuinely masked scalar hit on the canonical law to an *unmasked*
four-slot hit on the original remaining ordered pairs, with the same row weights.
No positivity of `δ`, primality, or even nonemptiness of `P` is required. -/
theorem physical_cut {M L N : ℕ} {P : Finset ℕ} (hM : 0 < M) (hL : 0 < L)
    (hN : N = M*L) (hp : ∀ p ∈ P, 0 < p ∧ p ≤ 2*M) (r : ℕ) (w : Terminal.Words N)
    (hw : ∀ i x, |w i x| ≤ 1) {δ : ℝ}
    (hit : δ ≤ |Terminal.physical (FrameForm.form N (support P (2*M*(M*L)) L)
      (weight P (2*M*(M*L)) L) z) w|) :
    δ - ((2*(r:ℝ)+2)/P.card + 16/L) ≤
      ‖∑ b ∈ shortRows P r, ((1 / (P.card:ℝ)^2 : ℝ) : ℂ) * FrameWindowPhysical.rowMean M N b
        (cword (w 0)) (cword (w 1)) (cword (w 2)) (cword (w 3))‖ := by
  let G := fun i ↦ cword (w i)
  have htest : δ ≤ ‖masked P (2*M*(M*L)) L (fourTest G)‖ := by
    rw [← ofReal_physical P (2*M*(M*L)) L w, Complex.norm_real, Real.norm_eq_abs]
    exact hit
  have h := norm_masked_sub_rows hM hL hN hp r G (fun i ↦ norm_cword_le_one (hw i))
  exact sub_le_iff_le_add.mpr (htest.trans ((norm_le_insert' _ _).trans (add_le_add le_rfl h)))

end Erdos773.GenuinePrimeCut
