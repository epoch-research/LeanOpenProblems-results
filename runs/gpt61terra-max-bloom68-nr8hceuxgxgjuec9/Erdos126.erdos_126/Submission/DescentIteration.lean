import Submission.Basic
import Submission.Trim
import Submission.ProductSingle
import Submission.ProductGrid
import Submission.BoundedHeight

/-!
# Iterating the height contraction

A normalized subset of a normalized subset can be pulled back to an actual
subset of the original set, without losing any vertices or changing the
final normalized set.  We use this to iterate the fourth-power contraction
from `Trim` and to keep the logarithmic height and cardinality bounds at
all stages.
-/

namespace Erdos126Support.DescentIteration

open Finset
open Erdos126Support.Trim

/-- Multiplying every element of a finite set multiplies its content. -/
lemma content_image_mul (A : Finset ℕ) (d : ℕ) :
    content (A.image fun x => d * x) = d * content A := by
  unfold content
  rw [Finset.gcd_image]
  simpa using
    (Finset.gcd_mul_left (s := A) (f := id) (a := d))

/-- Normalization cancels a common positive scale, including for an empty
set. -/
theorem normalize_image_mul (A : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    normalize (A.image fun x => d * x) = normalize A := by
  unfold Trim.normalize
  rw [content_image_mul, Finset.image_image]
  apply Finset.image_congr
  intro x hx
  simp only [Function.comp_apply, Nat.mul_div_mul_left _ _ hd]

/-- Pull back a subset of a normalized positive set.  The content is the
product of the old scale and the new content, and both the cardinality and
final normalized set are preserved exactly.  The empty case is included. -/
theorem normalize_subset_preimage (D E : Finset ℕ) (hD : Positive D)
    (hED : E ⊆ normalize D) :
    ∃ C : Finset ℕ, C ⊆ D ∧ C.card = E.card ∧
      content C = content D * content E ∧
      E = C.image (fun x => x / content D) ∧ normalize C = normalize E := by
  classical
  by_cases hne : D.Nonempty
  · have hd : 0 < content D := content_pos hD hne
    let C := E.image fun y => content D * y
    have hsub : C ⊆ D := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (hED hy)
      rw [← hzy, Nat.mul_div_cancel' (content_dvd_of_mem hz)]
      exact hz
    have hc : C.card = E.card := by
      apply Finset.card_image_of_injective
      intro a b hab
      exact Nat.eq_of_mul_eq_mul_left hd hab
    have himage : E = C.image (fun x => x / content D) := by
      dsimp [C]
      rw [Finset.image_image]
      simp [Function.comp_def, Nat.mul_div_cancel_left _ hd]
    refine ⟨C, hsub, hc, ?_, himage, ?_⟩
    · exact content_image_mul E (content D)
    · exact normalize_image_mul E (content D) hd
  · have hDe : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hEe : E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have := hED hx
      simp [hDe, Trim.normalize] at this
    subst D
    subst E
    refine ⟨∅, by simp, by simp, by simp [content], by simp, ?_⟩
    rfl

/-- A positive nonempty set has positive height. -/
lemma height_pos_of_positive (A : Finset ℕ) (hA : Positive A) (hne : A.Nonempty) :
    0 < height A := by
  obtain ⟨x, hx⟩ := hne
  exact (hA x hx).trans_le (Finset.le_sup (f := id) hx)

/-- Logarithmic height used in the descent. -/
noncomputable def logHeight (A : Finset ℕ) : ℝ :=
  Real.log (2 * (height A : ℝ))

/-- Convert the integral fourth-power contraction into the logarithmic
one-step inequality. -/
theorem log_contraction_of_fourth_power (H H' k : ℕ)
    (hH : 0 < H) (hH' : 0 < H')
    (hpow : H' ^ 4 ≤ (2 : ℕ) ^ (8 * k) * (2 * H)) :
    Real.log (2 * (H' : ℝ)) ≤ (1 / 4 : ℝ) * Real.log (2 * (H : ℝ)) +
      (2 * (k : ℝ) + 1) * Real.log 2 := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hH'r : (0 : ℝ) < H' := by exact_mod_cast hH'
  have hpowr : (H' : ℝ) ^ 4 ≤ (2 : ℝ) ^ (8 * k) * (2 * (H : ℝ)) := by
    exact_mod_cast hpow
  have hlog := Real.log_le_log (pow_pos hH'r 4) hpowr
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  push_cast at hlog
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hH'r)]
  nlinarith

/-- The one-set divisibility theorem discharges the bounded-height interface
at the exact explicit threshold. -/
theorem boundedGcdHeight_at_threshold (S : Finset ℕ) (hk : 2 ≤ S.card) :
    BoundedGcdHeight S (BoundedHeight.heightThreshold S.card) := by
  intro A G hG hA hs hg hc
  exact BoundedHeight.bounded_gcd_height S A G sumProd_dvd_delta_mul_sumLcm_pow
    hk hG hA hs hg hc

/-- A convenient relaxed version using the polynomial threshold `5k^4`. -/
theorem boundedGcdHeight_at_five (S : Finset ℕ) (hk : 2 ≤ S.card) :
    BoundedGcdHeight S (5 * S.card ^ 4) := by
  intro A G hG hA hs hg hc
  exact BoundedHeight.bounded_gcd_height_of_five_mul_pow_four S A G
    sumProd_dvd_delta_mul_sumLcm_pow hk hG hA hs hg hc

/-- The two unconditional global product theorems supply the grid premise
for every positive ambient set. -/
theorem gridProductComparison (X : Finset ℕ) (hX : Positive X) :
    GridProductComparison X :=
  gridProductComparison_of_global X hX
    crossProd_dvd_delta_mul_delta_mul_crossLcm_pow delta_mul_delta_le_crossProd

/-- One complete trimming step, with the fourth-power bound converted to
logarithmic height.  The initial set need not be primitive. -/
theorem one_step_log_contraction (S X : Finset ℕ) (B : ℕ)
    (hk : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hX : Positive X) (hsmooth : SmoothSums S X)
    (hcard : B + trimLoss S.card < X.card) (hheight : BoundedGcdHeight S B) :
    ∃ D : Finset ℕ, D ⊆ X ∧ X.card ≤ D.card + trimLoss S.card ∧ B < D.card ∧
      Positive (normalize D) ∧ SmoothSums S (normalize D) ∧ content (normalize D) = 1 ∧
      logHeight (normalize D) ≤ (1 / 4 : ℝ) * logHeight X +
        (2 * (S.card : ℝ) + 1) * Real.log 2 := by
  obtain ⟨D, hDX, hloss, _, _, _, hnormcard, hYpos, hYsmooth, hYprim, hYcard, hpow⟩ :=
    height_contraction_of_gridProduct S X B hk hS hX hsmooth hcard
      (gridProductComparison X hX) hheight
  have hDcard : B < D.card := by simpa only [hnormcard] using hYcard
  have hXheight : 0 < height X :=
    height_pos_of_positive X hX (Finset.card_pos.mp (by omega))
  have hYheight : 0 < height (normalize D) :=
    height_pos_of_positive (normalize D) hYpos (Finset.card_pos.mp (by omega))
  refine ⟨D, hDX, hloss, hDcard, hYpos, hYsmooth, hYprim, ?_⟩
  exact log_contraction_of_fourth_power (height X) (height (normalize D)) S.card
    hXheight hYheight hpow

/-- Iterated descent with an arbitrary justified bounded-height threshold.
The fixed additive term is the fixed point of `h ↦ h/4 + (2k+1)log 2`.
The subset is always a subset of the *original* `X`, not merely of an
intermediate normalized set. -/
theorem iterate_of_boundedGcdHeight (S X : Finset ℕ) (B j : ℕ)
    (hk : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hX : Positive X) (hprimitive : content X = 1) (hsmooth : SmoothSums S X)
    (hcard : B + j * trimLoss S.card < X.card)
    (hheight : BoundedGcdHeight S B) :
    ∃ C : Finset ℕ, C ⊆ X ∧ X.card ≤ C.card + j * trimLoss S.card ∧
      B < C.card ∧
      logHeight (normalize C) ≤ (1 / 4 : ℝ) ^ j * logHeight X +
        (4 / 3 : ℝ) * (2 * (S.card : ℝ) + 1) * Real.log 2 := by
  have hiter : ∀ n : ℕ, B + n * trimLoss S.card < X.card →
      ∃ C : Finset ℕ, C ⊆ X ∧ X.card ≤ C.card + n * trimLoss S.card ∧
        B < C.card ∧
        logHeight (normalize C) ≤ (1 / 4 : ℝ) ^ n * logHeight X +
          (4 / 3 : ℝ) * (2 * (S.card : ℝ) + 1) * Real.log 2 := by
    intro n
    induction n with
    | zero =>
        intro hc
        have hnormX : normalize X = X := by simp [Trim.normalize, hprimitive]
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hconst : 0 ≤ (4 / 3 : ℝ) * (2 * (S.card : ℝ) + 1) * Real.log 2 :=
          mul_nonneg (by positivity) hlog2
        refine ⟨X, Finset.Subset.rfl, by simp, by simpa using hc, ?_⟩
        rw [hnormX]
        simp only [pow_zero, one_mul]
        linarith
    | succ n ih =>
        intro hc
        rw [Nat.succ_mul] at hc
        have hcprev : B + n * trimLoss S.card < X.card := by omega
        obtain ⟨C, hCX, hCloss, hCB, hClog⟩ := ih hcprev
        have hCpos : Positive C := fun x hx => hX x (hCX hx)
        have hCsmooth : SmoothSums S C := by
          intro x hx y hy hxy
          exact hsmooth x (hCX hx) y (hCX hy) hxy
        have hYcard : B + trimLoss S.card < (normalize C).card := by
          rw [normalize_card]
          omega
        obtain ⟨D, hDY, hDloss, hDB, _, _, _, hstep⟩ :=
          one_step_log_contraction S (normalize C) B hk hS
            (normalize_positive hCpos) (normalize_smooth hCsmooth) hYcard hheight
        obtain ⟨E, hEC, hEcard, _, _, hEnorm⟩ :=
          normalize_subset_preimage C D hCpos hDY
        refine ⟨E, hEC.trans hCX, ?_, ?_, ?_⟩
        · rw [Nat.succ_mul, hEcard]
          have hCloss' : X.card ≤ (normalize C).card + n * trimLoss S.card := by
            simpa only [normalize_card] using hCloss
          omega
        · rw [hEcard]
          exact hDB
        · calc
            logHeight (normalize E) = logHeight (normalize D) := by rw [hEnorm]
            _ ≤ (1 / 4 : ℝ) * logHeight (normalize C) +
                (2 * (S.card : ℝ) + 1) * Real.log 2 := hstep
            _ ≤ (1 / 4 : ℝ) *
                ((1 / 4 : ℝ) ^ n * logHeight X +
                  (4 / 3 : ℝ) * (2 * (S.card : ℝ) + 1) * Real.log 2) +
                (2 * (S.card : ℝ) + 1) * Real.log 2 :=
                  add_le_add_left (mul_le_mul_of_nonneg_left hClog (show (0 : ℝ) ≤ 1 / 4 by norm_num)) _
            _ = (1 / 4 : ℝ) ^ (n + 1) * logHeight X +
                (4 / 3 : ℝ) * (2 * (S.card : ℝ) + 1) * Real.log 2 := by
                  rw [pow_succ]
                  ring
  exact hiter j hcard

/-- General form of the descent, with a justified threshold at least `k`.
It records both versions of the cardinality loss and the usual properties
of the final normalized set. -/
theorem height_descent_of_boundedGcdHeight (S X : Finset ℕ) (B j : ℕ)
    (hk : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hX : Positive X) (hprimitive : content X = 1) (hsmooth : SmoothSums S X)
    (hBk : S.card ≤ B) (hcard : B + j * trimLoss S.card < X.card)
    (hheight : BoundedGcdHeight S B) :
    ∃ C : Finset ℕ, C ⊆ X ∧ X.card ≤ C.card + j * trimLoss S.card ∧
      (X \ C).card ≤ j * trimLoss S.card ∧ B < C.card ∧ S.card + 1 ≤ C.card ∧
      Positive (normalize C) ∧ SmoothSums S (normalize C) ∧ content (normalize C) = 1 ∧
      Real.log (2 * (height (normalize C) : ℝ)) ≤
        (1 / 4 : ℝ) ^ j * Real.log (2 * (height X : ℝ)) +
          (4 / 3 : ℝ) * (2 * (S.card : ℝ) + 1) * Real.log 2 := by
  obtain ⟨C, hCX, hloss, hCB, hlog⟩ :=
    iterate_of_boundedGcdHeight S X B j hk hS hX hprimitive hsmooth hcard hheight
  have hdel : (X \ C).card ≤ j * trimLoss S.card := by
    have heq := Finset.card_sdiff_add_card_eq_card hCX
    omega
  have hCpos : Positive C := fun x hx => hX x (hCX hx)
  have hCsmooth : SmoothSums S C := by
    intro x hx y hy hxy
    exact hsmooth x (hCX hx) y (hCX hy) hxy
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨C, hCX, hloss, hdel, hCB, by omega, normalize_positive hCpos,
    normalize_smooth hCsmooth, normalize_content_eq_one hCpos hCne, ?_⟩
  exact hlog

/-- Unconditional descent at the explicit threshold from §3.  In particular,
`trimLoss k = 64*k^4 + 2*k`. -/
theorem height_descent_at_threshold (S X : Finset ℕ) (j : ℕ)
    (hk : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hX : Positive X) (hprimitive : content X = 1) (hsmooth : SmoothSums S X)
    (hcard : BoundedHeight.heightThreshold S.card + j * trimLoss S.card < X.card) :
    ∃ C : Finset ℕ, C ⊆ X ∧ X.card ≤ C.card + j * trimLoss S.card ∧
      (X \ C).card ≤ j * trimLoss S.card ∧
      BoundedHeight.heightThreshold S.card < C.card ∧ S.card + 1 ≤ C.card ∧
      Positive (normalize C) ∧ SmoothSums S (normalize C) ∧ content (normalize C) = 1 ∧
      Real.log (2 * (height (normalize C) : ℝ)) ≤
        (1 / 4 : ℝ) ^ j * Real.log (2 * (height X : ℝ)) +
          (4 / 3 : ℝ) * (2 * (S.card : ℝ) + 1) * Real.log 2 := by
  apply height_descent_of_boundedGcdHeight S X (BoundedHeight.heightThreshold S.card) j
    hk hS hX hprimitive hsmooth _ hcard (boundedGcdHeight_at_threshold S hk)
  unfold BoundedHeight.heightThreshold
  omega

/-- Unconditional descent using the simpler threshold `5k^4`, with the loss
`64k^4 + 2k` written out. -/
theorem height_descent (S X : Finset ℕ) (j : ℕ)
    (hk : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hX : Positive X) (hprimitive : content X = 1) (hsmooth : SmoothSums S X)
    (hcard : 5 * S.card ^ 4 + j * (64 * S.card ^ 4 + 2 * S.card) < X.card) :
    ∃ C : Finset ℕ, C ⊆ X ∧
      X.card ≤ C.card + j * (64 * S.card ^ 4 + 2 * S.card) ∧
      (X \ C).card ≤ j * (64 * S.card ^ 4 + 2 * S.card) ∧
      5 * S.card ^ 4 < C.card ∧ S.card + 1 ≤ C.card ∧
      Positive (normalize C) ∧ SmoothSums S (normalize C) ∧ content (normalize C) = 1 ∧
      Real.log (2 * (height (normalize C) : ℝ)) ≤
        (1 / 4 : ℝ) ^ j * Real.log (2 * (height X : ℝ)) +
          (4 / 3 : ℝ) * (2 * (S.card : ℝ) + 1) * Real.log 2 := by
  have hBk : S.card ≤ 5 * S.card ^ 4 :=
    (Nat.le_pow (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))
  have h := height_descent_of_boundedGcdHeight S X (5 * S.card ^ 4) j
    hk hS hX hprimitive hsmooth hBk (by simpa [trimLoss] using hcard)
    (boundedGcdHeight_at_five S hk)
  simpa only [trimLoss] using h

/-- The case of `k` descent steps, with no auxiliary interface assumptions. -/
theorem height_descent_k (S X : Finset ℕ)
    (hk : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hX : Positive X) (hprimitive : content X = 1) (hsmooth : SmoothSums S X)
    (hcard : 5 * S.card ^ 4 + S.card * (64 * S.card ^ 4 + 2 * S.card) < X.card) :
    ∃ C : Finset ℕ, C ⊆ X ∧
      X.card ≤ C.card + S.card * (64 * S.card ^ 4 + 2 * S.card) ∧
      (X \ C).card ≤ S.card * (64 * S.card ^ 4 + 2 * S.card) ∧
      5 * S.card ^ 4 < C.card ∧ S.card + 1 ≤ C.card ∧
      Positive (normalize C) ∧ SmoothSums S (normalize C) ∧ content (normalize C) = 1 ∧
      Real.log (2 * (height (normalize C) : ℝ)) ≤
        (1 / 4 : ℝ) ^ S.card * Real.log (2 * (height X : ℝ)) +
          (4 / 3 : ℝ) * (2 * (S.card : ℝ) + 1) * Real.log 2 :=
  height_descent S X S.card hk hS hX hprimitive hsmooth hcard

/-- The `k`-step budget is available under the `34 k^6` cardinality
hypothesis used in the polynomial bound. -/
theorem k_step_budget_le_34 (k : ℕ) (hk : 2 ≤ k) :
    5 * k ^ 4 + k * (64 * k ^ 4 + 2 * k) ≤ 34 * k ^ 6 := by
  have hpow : k ^ 2 ≤ k ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2k : 2 * k ≤ k ^ 2 := by
    have h := Nat.mul_le_mul_right k hk
    nlinarith
  have hcoeff : 64 * k + 7 ≤ 34 * k ^ 2 := by nlinarith
  calc
    5 * k ^ 4 + k * (64 * k ^ 4 + 2 * k) ≤ (64 * k + 7) * k ^ 4 := by
      nlinarith [hpow]
    _ ≤ (34 * k ^ 2) * k ^ 4 := Nat.mul_le_mul_right _ hcoeff
    _ = 34 * k ^ 6 := by ring

/-- The full `k`-step conclusion follows from the `34k^6` hypothesis. -/
theorem height_descent_k_of_card_gt_34 (S X : Finset ℕ)
    (hk : 2 ≤ S.card) (hS : ∀ p ∈ S, p.Prime)
    (hX : Positive X) (hprimitive : content X = 1) (hsmooth : SmoothSums S X)
    (hcard : 34 * S.card ^ 6 < X.card) :
    ∃ C : Finset ℕ, C ⊆ X ∧
      X.card ≤ C.card + S.card * (64 * S.card ^ 4 + 2 * S.card) ∧
      (X \ C).card ≤ S.card * (64 * S.card ^ 4 + 2 * S.card) ∧
      5 * S.card ^ 4 < C.card ∧ S.card + 1 ≤ C.card ∧
      Positive (normalize C) ∧ SmoothSums S (normalize C) ∧ content (normalize C) = 1 ∧
      Real.log (2 * (height (normalize C) : ℝ)) ≤
        (1 / 4 : ℝ) ^ S.card * Real.log (2 * (height X : ℝ)) +
          (4 / 3 : ℝ) * (2 * (S.card : ℝ) + 1) * Real.log 2 :=
  height_descent_k S X hk hS hX hprimitive hsmooth
    ((k_step_budget_le_34 S.card hk).trans_lt hcard)

end Erdos126Support.DescentIteration
