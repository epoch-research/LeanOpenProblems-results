import Mathlib
import Submission.E101.Extract.CuspInfoBudget

/-!
# A bounded receiver statistic costs information

Coarsen the receiver to a Boolean test separating its two conditional laws.
For a Boolean receiver, `H(x) + 2 x²` is concave on `[0,1]`. Its Jensen gap gives
`I(receiver; T) ≥ 2 p q (mean₀ - mean₁)²` for *any* `[0,1]` receiver score.
The score may be chosen separately at each node, but is the same on both sides.
-/

namespace E101.CuspInfo

noncomputable section
open Finset Real
open scoped Classical

variable {ρ α β : Type*}

/-- Strong binary-entropy concavity, including endpoint branch laws. -/
lemma binEntropy_mix {a b p q : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    2*p*q*(a-b)^2 ≤ binEntropy (p*a+q*b) - p*binEntropy a - q*binEntropy b := by
  have hc : ConcaveOn ℝ (Set.Icc 0 1) (fun x : ℝ => binEntropy x + 2*x^2) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (f' := fun x => log (1-x) - log x + 4*x) (f'' := fun x => -1/(1-x) - x⁻¹ + 4)
    · exact (binEntropy_continuous.add (by fun_prop)).continuousOn
    · intro x hx; rw [interior_Icc] at hx
      have he := (hasDerivAt_binEntropy hx.1.ne' hx.2.ne).add (((hasDerivAt_id x).pow 2).const_mul 2)
      exact (he.congr_deriv (by norm_num; ring)).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have he := ((((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr hx.2).ne').sub
        (hasDerivAt_log hx.1.ne')).add ((hasDerivAt_id x).const_mul 4)
      exact (he.congr_deriv (by simp)).hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have hd := sub_pos.mpr hx.2
      have hx0 : 0 < x := hx.1
      field_simp [hx0, hd]
      nlinarith [sq_nonneg (2*x-1)]
  have h := hc.2 ha hb hp hq hpq
  simp only [smul_eq_mul] at h
  have hv : p*a^2 + q*b^2 - (p*a+q*b)^2 = p*q*(a-b)^2 := by
    rw [show q = 1-p by linarith]; ring
  linarith only [h, hv]

lemma law_false_add_true {s : Finset ρ} (hs : s.Nonempty) (T : ρ → Bool) :
    law s T false + law s T true = 1 := by
  simpa only [Fintype.sum_bool, add_comm] using sum_law hs T univ (fun _ _ => mem_univ _)

lemma entropyMass_bit (s : Finset ρ) (U : ρ → Bool) :
    entropyMass s U = s.card * binEntropy (law s U true) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [entropyMass]
  rw [entropyMass_eq_sum_law s U univ (fun _ _ => mem_univ _), Fintype.sum_bool,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← eq_sub_of_add_eq (law_false_add_true hs U)]

lemma rowMean_split (s : Finset ρ) (T : ρ → Bool) (f : ρ → ℝ) :
    rowMean s f = law s T false * rowMean (fiber s T false) f +
                  law s T true * rowMean (fiber s T true) f := by
  have w (u : Finset ρ) : (u.card : ℝ) / s.card * rowMean u f = (∑ r ∈ u, f r) / s.card := by
    rw [← card_mul_rowMean]; ring
  rw [law, law, w, w, ← add_div, sum_branches, rowMean]

lemma law_true_eq_mean (s : Finset ρ) (U : ρ → Bool) :
    law s U true = rowMean s (fun r => if U r then 1 else 0) := by
  simpa [Fintype.sum_bool] using
    sum_law_mul s U univ (fun _ _ => mem_univ _) (fun b => if b then 1 else 0)

lemma law_true_split (s : Finset ρ) (T U : ρ → Bool) :
    law s U true = law s T false * law (fiber s T false) U true +
                   law s T true * law (fiber s T true) U true := by
  simpa only [← law_true_eq_mean] using rowMean_split s T (fun r => if U r then 1 else 0)

/-- A two-point receiver: the entropy drop is at least twice the between-side variance. -/
theorem bool_gap_le_mutualInfo (s : Finset ρ) (U T : ρ → Bool) :
    2 * law s T false * law s T true * (law (fiber s T false) U true - law (fiber s T true) U true)^2 ≤
      mutualInfo s U T := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [law, mutualInfo]
  have hm : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have h := binEntropy_mix
    (a := law (fiber s T false) U true) (b := law (fiber s T true) U true)
    ⟨law_nonneg .., law_le_one ..⟩ ⟨law_nonneg .., law_le_one ..⟩
    (law_nonneg s T false) (law_nonneg s T true) (law_false_add_true hs T)
  rw [← law_true_split] at h
  refine h.trans_eq ?_
  rw [mutualInfo, infoMass_bit, entropyMass_bit, entropyMass_bit, entropyMass_bit]
  have w (b : Bool) : law s T b * s.card = (fiber s T b).card := div_mul_cancel₀ _ hm.ne'
  rw [eq_div_iff hm.ne', ← w false, ← w true]; ring

/-- A receiver-readable Boolean test cannot be more informative about `T` than the full receiver. -/
theorem test_le_mutualInfo {s : Finset ρ} {X : ρ → α} {U : ρ → Bool} (T : ρ → Bool)
    (hU : Reads s X U) : mutualInfo s U T ≤ mutualInfo s X T := by
  rw [mutualInfo_comm s X T, mutualInfo_cut_right T hU, mutualInfo_comm s U T]
  linarith only [mul_nonneg (law_nonneg s U false) (mutualInfo_nonneg (fiber s U false) T X),
                 mul_nonneg (law_nonneg s U true) (mutualInfo_nonneg (fiber s U true) T X)]

/-- Signed difference of the two conditional receiver laws, low minus high. -/
def lawDiff (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) (a : α) : ℝ :=
  law (fiber s T false) X a - law (fiber s T true) X a

/-- Total variation of the branch laws; sum over the actual parent support. -/
def branchTV (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) : ℝ :=
  (∑ a ∈ s.image X, |lawDiff s X T a|) / 2

/-- Difference of the two conditional means of a *fixed* score on rows. -/
def branchGap (s : Finset ρ) (T : ρ → Bool) (f : ρ → ℝ) : ℝ :=
  rowMean (fiber s T false) f - rowMean (fiber s T true) f

private lemma mem_parent_image {s : Finset ρ} (X : ρ → α) {T : ρ → Bool} {b : Bool} :
    ∀ r ∈ fiber s T b, X r ∈ s.image X := fun _ hr => mem_image_of_mem X (mem_fiber.mp hr).1

lemma sum_lawDiff {s : Finset ρ} (X : ρ → α) {T : ρ → Bool}
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) :
    ∑ a ∈ s.image X, lawDiff s X T a = 0 := by
  simp only [lawDiff, sum_sub_distrib, sum_law hl X _ (mem_parent_image X),
    sum_law hr X _ (mem_parent_image X), sub_self]

lemma branchGap_eq_sum (s : Finset ρ) (X : ρ → α) (T : ρ → Bool) (z : α → ℝ) :
    branchGap s T (fun r => z (X r)) = ∑ a ∈ s.image X, lawDiff s X T a * z a := by
  simp only [branchGap, lawDiff, sub_mul, sum_sub_distrib, sum_law_mul _ X _ (mem_parent_image X)]

/-- Finite Pinsker for a bit on the actual row law. No pair-linearity, rank hypotheses
or lower bound on either branch probability. Both conditional laws must exist. -/
theorem pinsker_cut {s : Finset ρ} (X : ρ → α) {T : ρ → Bool}
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) :
    2 * law s T false * law s T true * (branchTV s X T)^2 ≤ mutualInfo s X T := by
  let B := fun a => decide (0 ≤ lawDiff s X T a)
  let U := fun r => B (X r)
  have hU : Reads s X U := reads_of_function B (fun _ _ => rfl)
  have hd : law (fiber s T false) U true - law (fiber s T true) U true = branchTV s X T := calc
    _ = branchGap s T (fun r => if B (X r) then 1 else 0) := by simp only [law_true_eq_mean, branchGap, U]
    _ = ∑ a ∈ s.image X, lawDiff s X T a * (if B a then 1 else 0) :=
      branchGap_eq_sum s X T (fun a => if B a then 1 else 0)
    _ = ∑ a ∈ s.image X, (|lawDiff s X T a| + lawDiff s X T a) / 2 := by
      apply sum_congr rfl; intro a _
      by_cases h : 0 ≤ lawDiff s X T a
      · simp [B, h, abs_of_nonneg h]
      · simp [B, h, abs_of_neg (lt_of_not_ge h)]
    _ = _ := by rw [← sum_div, sum_add_distrib, sum_lawDiff X hl hr, add_zero, branchTV]
  rw [← hd]
  exact (bool_gap_le_mutualInfo s U T).trans (test_le_mutualInfo T hU)

lemma abs_branchGap_le_tv {s : Finset ρ} (X : ρ → α) {T : ρ → Bool} (z : α → ℝ)
    (hz : ∀ r ∈ s, z (X r) ∈ Set.Icc 0 1)
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) :
    |branchGap s T (fun r => z (X r))| ≤ branchTV s X T := by
  have hc : ∑ a ∈ s.image X, lawDiff s X T a * (z a-1/2) = ∑ a ∈ s.image X, lawDiff s X T a * z a := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_lawDiff X hl hr, zero_mul, sub_zero]
  rw [branchGap_eq_sum, ← hc, branchTV, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro a ha
  obtain ⟨r, hm, rfl⟩ := mem_image.mp ha
  rw [abs_mul, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  obtain ⟨h₀, h₁⟩ := hz r hm
  rw [abs_le]; constructor <;> linarith

/-- One receiver slot with any normalized rank (or other `[0,1]` score). -/
theorem ranked_gap_cost {s : Finset ρ} (X : ρ → α) {T : ρ → Bool} (z : α → ℝ)
    (hz : ∀ r ∈ s, z (X r) ∈ Set.Icc 0 1)
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) :
    2 * law s T false * law s T true * (branchGap s T (fun r => z (X r)))^2 ≤ mutualInfo s X T := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) (law_nonneg ..))
    (law_nonneg ..))) (pinsker_cut X hl hr)
  exact sq_le_sq.mpr ((abs_branchGap_le_tv X z hz hl hr).trans (le_abs_self _))

/-- The receiver in the ordered-cut application has two slots. The score on a row
is rank₁/S minus rank₀/S, not necessarily a function of either receiver slot alone. -/
theorem ranked_pair_cost {s : Finset ρ} {T : ρ → Bool} (X₀ : ρ → α) (X₁ : ρ → β)
    (z₀ : α → ℝ) (z₁ : β → ℝ) (h₀ : ∀ r ∈ s, z₀ (X₀ r) ∈ Set.Icc 0 1)
    (h₁ : ∀ r ∈ s, z₁ (X₁ r) ∈ Set.Icc 0 1)
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) :
    law s T false * law s T true * (branchGap s T (fun r => z₁ (X₁ r) - z₀ (X₀ r)))^2 ≤
      mutualInfo s X₀ T + mutualInfo s X₁ T := by
  let g₀ := branchGap s T (fun r => z₀ (X₀ r))
  let g₁ := branchGap s T (fun r => z₁ (X₁ r))
  have he : branchGap s T (fun r => z₁ (X₁ r) - z₀ (X₀ r)) = g₁ - g₀ := by
    simp only [branchGap, g₀, g₁, rowMean, sum_sub_distrib, sub_div]; ring
  have hsq : (g₁-g₀)^2 ≤ 2*g₀^2 + 2*g₁^2 := by nlinarith only [sq_nonneg (g₁+g₀)]
  rw [he]
  calc
    _ ≤ law s T false * law s T true * (2*g₀^2 + 2*g₁^2) :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (law_nonneg ..) (law_nonneg ..))
    _ = 2 * law s T false * law s T true * g₀^2 + 2 * law s T false * law s T true * g₁^2 := by ring
    _ ≤ _ := add_le_add (ranked_gap_cost X₀ z₀ h₀ hl hr) (ranked_gap_cost X₁ z₁ h₁ hl hr)

/-- Equation (5) from the **mean-gap hypothesis** of (4); the order/counting
argument supplying that hypothesis is separate. The cost is linear in the rarer side. -/
theorem minority_charge {s : Finset ρ} {T : ρ → Bool} (X₀ : ρ → α) (X₁ : ρ → β)
    (z₀ : α → ℝ) (z₁ : β → ℝ) (h₀ : ∀ r ∈ s, z₀ (X₀ r) ∈ Set.Icc 0 1)
    (h₁ : ∀ r ∈ s, z₁ (X₁ r) ∈ Set.Icc 0 1)
    (hl : (fiber s T false).Nonempty) (hr : (fiber s T true).Nonempty) {a : ℝ}
    (hgap : a^2 / 16 ≤ branchGap s T (fun r => z₁ (X₁ r) - z₀ (X₀ r))) :
    a^4 * min (law s T false) (law s T true) / 512 ≤ mutualInfo s X₀ T + mutualInfo s X₁ T := by
  refine le_trans ?_ (ranked_pair_cost X₀ X₁ z₀ z₁ h₀ h₁ hl hr)
  let p := law s T false
  let q := law s T true
  have hp : 0 ≤ p := law_nonneg ..
  have hq : 0 ≤ q := law_nonneg ..
  have hpq : p+q=1 := law_false_add_true (hl.mono (fiber_subset s T false)) T
  have hm : min p q ≤ 2*p*q := by
    rcases le_total p q with h | h
    · rw [min_eq_left h]; nlinarith only [mul_nonneg hp (show 0 ≤ 2*q-1 by linarith)]
    · rw [min_eq_right h]; nlinarith only [mul_nonneg hq (show 0 ≤ 2*p-1 by linarith)]
  have hs := (sq_le_sq₀ (show 0 ≤ a^2/16 by positivity) ((by positivity : 0 ≤ a^2/16).trans hgap)).2 hgap
  calc
    _ ≤ a^4 * (2*p*q) / 512 := by gcongr
    _ = p*q*(a^2/16)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hp hq)

end
end E101.CuspInfo
