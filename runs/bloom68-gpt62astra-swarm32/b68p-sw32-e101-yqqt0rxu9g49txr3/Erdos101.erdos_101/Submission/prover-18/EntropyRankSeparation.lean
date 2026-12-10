import Submission.EntropyKLMap
import Submission.EntropyMidrank

/-!
# Mean rank separation from bounded mutual information

Use the second marginal to assign normalized midpoint ranks to *both* scores.
The independent reference law can tie, but the actual pair should not tie on
its support. `mean_midCDF_gap_ge` then gives a lower bound on the expected
absolute rank difference in terms of the pair's information alone.
-/

namespace Erdos101.EntropySplit.Law

noncomputable section
open Finset
open scoped Classical BigOperators

variable {α A B : Type*} [Fintype α] [Fintype A] [Fintype B]

theorem joint_prod_support (p : Law α) (X : α → A) (Y : α → B) :
    ∀ z, 0 < p.map (fun a => (X a, Y a)) z → 0 < (p.map X).prod (p.map Y) z := by
  intro z hz
  obtain ⟨a, rfl, ha⟩ := (p.map_pos_iff _ z).mp hz
  exact mul_pos (ha.trans_le (p.mass_le_map X a)) (ha.trans_le (p.mass_le_map Y a))

/-- Information of the joint relative to the product of its own marginals. -/
theorem kl_joint_prod_eq (p : Law α) (X : α → A) (Y : α → B) :
    (p.map (fun a => (X a, Y a))).kl ((p.map X).prod (p.map Y)) =
      p.H X + p.H Y - p.H (fun a => (X a, Y a)) := by
  have he : (p.map (fun a => (X a, Y a))).expect (fun z => Real.log ((p.map X).prod (p.map Y) z)) =
      p.expect (fun a => Real.log (p.map X (X a))) + p.expect (fun a => Real.log (p.map Y (Y a))) := by
    rw [expect_map, ← expect_add]
    apply p.expect_congr_of_support; intro a ha
    exact Real.log_mul (ha.trans_le (p.mass_le_map X a)).ne' (ha.trans_le (p.mass_le_map Y a)).ne'
  rw [kl, he, p.H_eq_neg_expect_log X, p.H_eq_neg_expect_log Y, H]
  ring

/-- With the normalization of `EntropySplit.F`, the KL budget is `2*F`. -/
theorem kl_joint_prod_le_two_F {C D : Type*} [Fintype C] [Fintype D]
    (p : Law α) {X : α → A} {Y : α → B} {U : α → C} {V : α → D}
    (hxy : Function.Injective (fun a => (X a, Y a))) (huv : Function.Injective (fun a => (U a, V a))) :
    (p.map (fun a => (X a, Y a))).kl ((p.map X).prod (p.map Y)) ≤ 2 * p.F X Y U V := by
  have hu := p.H_pair_le U V
  rw [p.H_of_injective huv] at hu
  rw [kl_joint_prod_eq, p.H_of_injective hxy, F]; linarith only [hu]

/-- Independent close-pair scale for a KL budget `K` (natural logarithms). -/
def rankScale (K : ℝ) : ℝ := Real.exp (-2 * (K + Real.log 2)) / 4

theorem rankScale_pos (K : ℝ) : 0 < rankScale K := div_pos (Real.exp_pos _) (by norm_num)

/-- Under the actual joint, at most half the mass has distinct scores and
midpoint distance at most `rankScale K`. No condition on the actual ties is
needed until we deduce the mean distance. -/
theorem joint_closeTest_le_half (p : Law α) (X : α → A) (Y : α → B) (hX : A → ℝ) (hY : B → ℝ)
    {K : ℝ} (hK : (p.map (fun a => (X a, Y a))).kl ((p.map X).prod (p.map Y)) ≤ K) :
    (p.map (fun a => (X a, Y a))).map ((p.map Y).closeTest hX hY (rankScale K)) true ≤ 1 / 2 := by
  apply half_mass_of_kl_small_event _ _ _ (p.joint_prod_support X Y) hK
  calc
    _ ≤ 4 * rankScale K := prod_closeTest_le _ _ hX hY (rankScale_pos K).le
    _ = _ := by unfold rankScale; ring

/-- Positive-probability actual pairs have unequal scores. Arbitrary product
pairs are still allowed to tie. Then expected absolute rank separation is
at least half the close-pair scale. -/
theorem mean_midCDF_gap_ge (p : Law α) (X : α → A) (Y : α → B) (hX : A → ℝ) (hY : B → ℝ)
    {K : ℝ} (hK : (p.map (fun a => (X a, Y a))).kl ((p.map X).prod (p.map Y)) ≤ K)
    (hne : ∀ a, 0 < p a → hY (Y a) ≠ hX (X a)) :
    rankScale K / 2 ≤ p.expect (fun a =>
      |(p.map Y).midCDF hY (hY (Y a)) - (p.map Y).midCDF hY (hX (X a))|) := by
  let s := rankScale K
  let r := (p.map Y).midCDF hY
  let Z (a : α) := (X a, Y a)
  let C := (p.map Y).closeTest hX hY s
  let w := p.map (fun a => C (Z a))
  have hc : w true ≤ 1/2 := by
    change p.map (fun a => C (Z a)) true ≤ _
    rw [← p.map_map_apply Z C true]; exact p.joint_closeTest_le_half X Y hX hY hK
  have hw : w true + w false = 1 := by simpa only [Fintype.sum_bool] using w.total
  have hf : 1/2 ≤ w false := by linarith only [hw, hc]
  calc
    _ = (1/2) * s := by dsimp [s]; ring
    _ ≤ w false * s := mul_le_mul_of_nonneg_right hf (rankScale_pos K).le
    _ = w.expect (fun b => if b = false then s else 0) := by simp [expect]
    _ = p.expect (fun a => if C (Z a) = false then s else 0) := expect_map ..
    _ ≤ _ := by
      apply p.expect_le_of_support; intro a ha
      split
      · next h =>
          have hn : ¬(hY (Y a) ≠ hX (X a) ∧ |r (hY (Y a)) - r (hX (X a))| ≤ s) :=
            of_decide_eq_false h
          exact le_of_lt (lt_of_not_ge fun hle => hn ⟨hne a ha, hle⟩)
      · exact abs_nonneg _

end
end Erdos101.EntropySplit.Law
