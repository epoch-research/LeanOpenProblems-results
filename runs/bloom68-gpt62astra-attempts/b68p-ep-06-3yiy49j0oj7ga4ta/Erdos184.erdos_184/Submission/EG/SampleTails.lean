import Submission.EG.SampleMoment
import Submission.EG.SampleCuts

/-! Event bounds for individual vertex subsets. Both use the same finite Bernoulli law. -/
namespace EG.Sampling

def badCut (U : Finset ℕ) (h : ℝ) (A : Finset ℕ) (R : Edges ℕ) : Prop :=
  A.card ≤ (U \ A).card ∧ (cut R A (U \ A) : ℝ) < h * A.card

def badDense (n0 : ℕ) (A : Finset ℕ) (R : Edges ℕ) : Prop :=
  n0 ≤ A.card ∧ (A.card : ℝ) ^ (2 - eps) < ((induced R A).card : ℝ)

/-- Exponential lower tail, charged to the smaller side of the cut. -/
theorem cut_tail (E : Edges ℕ) (U A : Finset ℕ) {p g h d : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hA : A ⊆ U) (hex : Expands E U g)
    (hgap : h + d ≤ p * g / 2) :
    mass E p (badCut U h A) ≤ Real.exp (-d) ^ A.card := by
  classical
  by_cases hs : A.card ≤ (U \ A).card
  · let F := crossPairs A (U \ A)
    have hF (R : Edges ℕ) : (R ∩ F).card = cut R A (U \ A) := card_inter_cross R Finset.disjoint_sdiff
    have hk : g * A.card ≤ (↑(E ∩ F).card : ℝ) := by
      simpa only [hF, min_eq_left hs] using hex A hA
    have hhalf : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
    have hcoef : p * (Real.exp (-1) - 1) ≤ -(p / 2) := by
      linarith only [mul_le_mul_of_nonneg_left hhalf hp]
    rw [← Real.exp_nat_mul]
    refine (chernoff E F hp hp' (-1) (-(h * A.card)) (badCut U h A) ?_).trans (Real.exp_le_exp.mpr ?_)
    · intro R _ hb
      rw [hF]
      linarith only [hb.2]
    · linarith only [mul_le_mul_of_nonneg_left hcoef (Nat.cast_nonneg (E ∩ F).card),
        mul_le_mul_of_nonneg_left hk hp, mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg A.card)]
  · rw [mass_zero _ _ _ (fun _ _ hb => hs hb.1)]; positivity

/-- Exponential upper tail for the edges induced by `A`.  The tilt `t` gains
`t * |A|^(2-eps)` in the exponent; under `hscale` the moment costs at most
`|A|^(2-eps)`. -/
theorem dense_tail (E : Edges ℕ) (A : Finset ℕ) {n0 : ℕ} {p X t d : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (hw : (A.card : ℝ) ≤ X)
    (hscale : p * Real.exp t * X ^ eps ≤ 1)
    (hgap : n0 ≤ A.card → 0 < (A.card : ℝ) ∧ d * A.card ≤ (t - 1) * (A.card : ℝ) ^ (2 - eps)) :
    mass E p (badDense n0 A) ≤ Real.exp (-d) ^ A.card := by
  classical
  by_cases hs : n0 ≤ A.card
  · obtain ⟨hwpos, hmargin⟩ := hgap hs
    have hk : (↑(E ∩ A.sym2).card : ℝ) ≤ (A.card : ℝ) ^ 2 := by exact_mod_cast card_induced_le_sq E A
    have hfactor : p * Real.exp t * (A.card : ℝ) ^ eps ≤ 1 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hwpos.le hw (by norm_num [eps]))
        (mul_nonneg hp (Real.exp_nonneg t))).trans hscale
    have hsplit : (A.card : ℝ) ^ 2 = (A.card : ℝ) ^ (2-eps) * (A.card : ℝ) ^ eps := by
      rw [← Real.rpow_add hwpos, sub_add_cancel, Real.rpow_two]
    have hcost : (↑(E ∩ A.sym2).card : ℝ) * (p * (Real.exp t - 1)) ≤ (A.card : ℝ) ^ (2-eps) := calc
      _ ≤ (↑(E ∩ A.sym2).card : ℝ) * (p * Real.exp t) := by gcongr; linarith
      _ ≤ (A.card : ℝ) ^ 2 * (p * Real.exp t) := mul_le_mul_of_nonneg_right hk (mul_nonneg hp (Real.exp_nonneg t))
      _ = (A.card : ℝ) ^ (2-eps) * (p * Real.exp t * (A.card : ℝ) ^ eps) := by rw [hsplit]; ring
      _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hwpos.le _) hfactor
    rw [← Real.exp_nat_mul]
    refine (chernoff E A.sym2 hp hp' t ((A.card : ℝ) ^ (2-eps) * t) (badDense n0 A) ?_).trans (Real.exp_le_exp.mpr ?_)
    · intro R _ hb
      exact mul_le_mul_of_nonneg_right hb.2.le ht
    · linarith only [hcost, hmargin]
  · rw [mass_zero _ _ _ (fun _ _ hb => hs hb.1)]; positivity

end EG.Sampling
