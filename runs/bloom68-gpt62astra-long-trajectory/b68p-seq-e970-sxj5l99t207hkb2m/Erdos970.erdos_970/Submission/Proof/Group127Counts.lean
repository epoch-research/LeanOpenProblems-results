import Submission.Proof.Group127Tau

/-! # Uniform dyad and divisor counts for the weighted pool -/
namespace Erdos970.Research.Group127
open Finset Supply126 Real
noncomputable section

/-- Number of different power-of-two lower endpoints. Works for arbitrary
masks and nonintegral exponent bounds; no estimate for the number of primes. -/
theorem count_bases (A : Finset ℕ) {L E : ℝ} (hL : 1≤L) (hE : 0≤E) (pos : ∀ a ∈ A, 0<a)
    (up : ∀ a ∈ A, (a:ℝ) ≤ L^E) : ((A.image base).card:ℝ) ≤ 1 + E*log L/log 2 := by
  classical
  by_cases emp : A.Nonempty
  · let n := (A.image Nat.log2).max' (emp.image _)
    have hn : n ∈ A.image Nat.log2 := max'_mem ..
    obtain ⟨a,ha,he⟩ := mem_image.mp hn
    have sub : A.image base ⊆ (range (n+1)).image fun i => 2^i := by
      rintro _ hb; obtain ⟨b,hba,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨b.log2,mem_range.mpr (Nat.lt_succ_of_le (le_max' (A.image Nat.log2) b.log2 (mem_image_of_mem Nat.log2 hba))),rfl⟩
    have card := (card_le_card sub).trans card_image_le
    rw [card_range] at card
    have ln := (Real.log2_le_logb a).trans (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (pos _ ha)) (up _ ha)) (log_nonneg (by norm_num)))
    rw [Real.log_rpow (zero_lt_one.trans_le hL),he] at ln
    exact (Nat.cast_le.mpr card).trans (by push_cast; linarith only [ln])
  · rw [not_nonempty_iff_eq_empty.mp emp]; simp only [image_empty,card_empty,Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg (mul_nonneg hE (log_nonneg hL)) (log_nonneg (by norm_num)))

/-- Exact compensation: dyad volume times the sum over `(f,e|f)` costs
`XW/t` times a single log. Empty or subunit length costs nothing. -/
theorem prefix_price {v N t V : ℕ} {Z : ℝ} (hN : 1≤log N) (hv : v ≤ N)
    (ht : 0<t) (len : (v:ℝ)*V*t ≤ Z) :
    (∑ f ∈ Ioc 0 v, (f.divisors.card:ℝ)) * V ≤ (Z*(1+log N)) * (t:ℝ)⁻¹ := by
  have hlog : log v ≤ log N := by
    by_cases z : v=0
    · simp [z]; linarith
    · exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)) (Nat.cast_le.mpr hv)
  have h := (sum_tau v).trans (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) (Nat.cast_nonneg _))
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr ht)]
  calc _ ≤ (v*(1+log N))*V*t := by gcongr
       _ = ((v:ℝ)*V*t)*(1+log N) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right len (by linarith)

end
end Erdos970.Research.Group127
