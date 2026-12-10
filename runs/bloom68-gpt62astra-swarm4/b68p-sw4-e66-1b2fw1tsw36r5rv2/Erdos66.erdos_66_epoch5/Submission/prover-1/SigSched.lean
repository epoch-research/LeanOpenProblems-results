import Submission.EntropyEnds
import Submission.EntropyLocal

/-! ## Total entropy of a hidden-window table -/

namespace Erdos66.Schedule.Ladder
open Filter Finset Topology Erdos66.Entropy
variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable (S : Ladder P a r F c pad)

private theorem sum_log_prime_sub {j : ℕ} (I : Finset ℕ) (hI : I ⊆ range (j+1)) :
    (∑ i ∈ I, Real.log (S.p i)) ≤ S.L j := by
  have hB : S.L j = ∑ f ∈ range (j+1), Real.log (S.M f) := by
    simp only [L,S.product_formula j,Nat.cast_prod]
    rw [Real.log_prod]; exact fun f _ => Nat.cast_ne_zero.mpr (S.M_pos _).ne'
  rw [hB]
  refine (sum_le_sum fun f (_ : f ∈ I) => ?_).trans (sum_le_sum_of_subset_of_nonneg hI ?_)
  · apply Real.log_le_log (Nat.cast_pos.mpr (S.p_pos _))
    exact_mod_cast ((Nat.le_mul_of_pos_right _ (S.R_pos f)).trans
      (Nat.le_self_pow (by decide) _): S.p f ≤ S.M f)
  · exact fun f _ _ => Real.log_natCast_nonneg _

/-- A single majorant for all hidden intervals at a stage, with all actual table sizes. -/
theorem table_entropy_bound {psize h : ℕ → ℕ} {j : ℕ} (I : Finset ℕ) (hI : I ⊆ range (j+1))
    (hL : ∀ i ∈ I, 0 < psize i) (hsz : ∀ i ∈ I, psize i ^ (h i ^ 2) ≤ S.p i ^ 10)
    (hcap : ∀ i ∈ I, S.k j * S.K i ≤ h i ^ 2) (hK : ∀ i ∈ I, S.K i ≤ j+S.A) :
    Real.log (Tables I S.R psize S.K) / S.L j ≤
      10/((j:ℝ)+S.A) + (16*Real.log 5)/((j:ℝ)+S.A)^2 + 320/(S.k j:ℝ) := by
  let M : ℝ := (j:ℝ)+S.A
  have hA := S.offset_ge
  have hM : 0 < M := by dsimp [M]; positivity
  have hML : M^4 ≤ S.L j := S.large j
  have hg := S.guard_entropy j
  have hR : (∑ i ∈ I, Real.log (S.R i)) / S.L j ≤ 5/M := (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg hI fun f _ _ => Real.log_natCast_nonneg _) (S.L_pos j).le).trans hg
  have hcR : (I.card : ℝ) ≤ M := by
    dsimp only [M]
    exact_mod_cast (show I.card ≤ j+S.A from (card_le_card hI).trans (by simp; omega))
  have hnum : (((I.card : ℝ)*(↑(j+S.A) : ℝ)) / S.L j) ≤ 1/M^2 := by
    rw [Nat.cast_add,div_le_div_iff₀ (S.L_pos j) (pow_pos hM 2),one_mul]
    calc _ ≤ (M*M)*M^2 := by gcongr
         _ = M^4 := by ring
         _ ≤ _ := hML
  have hp := (div_le_one (S.L_pos j)).2 (S.sum_log_prime_sub I hI)
  have ht := log_Tables_le_card_mul (S.W.positive j) (fun i _ => S.R_pos i) hL hsz hcap hK
  have hk : (0:ℝ) ≤ 320/(S.k j:ℝ) := by positivity
  have hlg : 0 ≤ 16 * Real.log 5 := by positivity
  apply (div_le_div_of_nonneg_right ht (S.L_pos _).le).trans
  change _ ≤ 10/M + _/M^2 + _
  rw [add_div,add_div]
  rw [mul_div_assoc 2, mul_div_assoc (16*Real.log 5), mul_div_assoc (320/(S.k j:ℝ))]
  calc _ ≤ 2*(5/M)+(16*Real.log 5)*(1/M^2)+(320/(S.k j:ℝ))*1 := by gcongr
       _ = _ := by ring

end Erdos66.Schedule.Ladder
