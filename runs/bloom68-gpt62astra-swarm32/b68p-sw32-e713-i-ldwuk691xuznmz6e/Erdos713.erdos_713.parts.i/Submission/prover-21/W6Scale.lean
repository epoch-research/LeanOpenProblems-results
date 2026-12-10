import Submission.W6Act

/-! Fixed tolerance for the nearly dyadic cardinality criterion. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Rigidity.W6Data
variable {I X : Type*} [Fintype I] [Fintype X] (T : W6Data I X)

/-- The permutation-reversed ordering of the same failures, useful when the start label
is summed last rather than first. -/
def errCount : ℕ := ∑ d, ∑ e, ∑ x, (univ.filter fun a ↦
  T.f a ((T.f e)⁻¹ (T.f d x)) ≠ T.f e ((T.f d)⁻¹ (T.f a x))).card

theorem totalErr_eq_errCount : T.totalErr = T.errCount := by
  unfold totalErr err errCount
  simp only [card_filter, ite_not]
  change (∑ a, ∑ d, ∑ e, ∑ x, if T.f e ((T.f d)⁻¹ (T.f a x)) =
    T.f a ((T.f e)⁻¹ (T.f d x)) then 0 else 1) = _
  conv_lhs => rw [sum_comm]
  conv_lhs => enter [2,d]; rw [sum_comm]
  conv_lhs => enter [2,d,2,e]; rw [sum_comm]
  simp only [eq_comm]

/-- A fixed bound on the Hamming error and the validity deficit yields the dyadic
certificate. Neither the exponent threshold nor the hole tolerance depend on the
number of configurations to be packed upstream. -/
theorem exists_dyadic_of_low_error {C : ℕ} (hpos : 1 ≤ C)
    (hH : 2^35*C*T.holes ≤ T.n^2) (hn : 2^35*C ≤ T.n)
    (hE : T.totalErr ≤ C*T.holes*T.n^2+C*T.n^3) :
    ∃ b j : ℕ, 100*b ≤ T.n ∧ T.n-b ≤ 2^j ∧ 2^j*(T.n-2*b) ≤ T.n^2 := by
  let n := T.n
  let b := n / 256
  have hb₁ : 256 * b ≤ n := Nat.mul_div_le n 256
  have hn' : 2^35*C ≤ n := hn
  have hb₂ : n ≤ 512 * b := by dsimp [b]; omega
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hsize : 128*b < T.n := by change 128*b < n; omega
  have hb2 := Nat.pow_le_pow_left hb₂ 2
  have hb3 := Nat.pow_le_pow_left hb₂ 3
  have hH' : 64*T.holes ≤ b^2 := by
    have hc : 2^35 ≤ 2^35*C := by omega
    have hm := Nat.mul_le_mul_right T.holes hc
    change 2^35*C*T.holes ≤ n^2 at hH
    nlinarith only [hH, hb2, hm]
  have hE' : 64*T.totalErr ≤ T.n*b^3 := by
    change 2^35*C*T.holes ≤ n^2 at hH
    change T.totalErr ≤ C*T.holes*n^2 + C*n^3 at hE
    have ha := Nat.mul_le_mul_right (n^2) hH
    have hc := Nat.mul_le_mul_right (n^3) hn'
    have hbnd := Nat.mul_le_mul_left n hb3
    change _ ≤ n*b^3
    nlinarith only [hE, ha, hc, hbnd, Nat.zero_le (n*b^3)]
  obtain ⟨j,hj₁,hj₂⟩ := T.two_pow hb hsize hH' hE'
  exact ⟨b,j,by change 100*b ≤ n; omega,hj₁,hj₂⟩

/-- Real-valued tolerance and W3-oriented sum version of `exists_dyadic_of_low_error`. -/
theorem exists_dyadic_of_trajectory_bound {C : ℕ} (hpos : 1 ≤ C)
    (hH : (T.holes:ℝ) ≤ (1 / (2^35*C:ℝ)) * (T.n:ℝ)^2) (hn : 2^35*C ≤ T.n)
    (hE : T.errCount ≤ C*T.holes*T.n^2+C*T.n^3) :
    ∃ b j : ℕ, 100*b ≤ T.n ∧ T.n-b ≤ 2^j ∧ 2^j*(T.n-2*b) ≤ T.n^2 := by
  apply T.exists_dyadic_of_low_error hpos ?_ hn ((T.totalErr_eq_errCount).trans_le hE)
  have hC : 0 < (2^35*C:ℝ) := by positivity
  have h : ((2^35*C:ℕ):ℝ)*T.holes ≤ (T.n:ℝ)^2 := by
    push_cast
    rw [one_div] at hH
    norm_num only [Nat.reducePow, Nat.cast_ofNat, Nat.cast_pow] at *
    exact (le_inv_mul_iff₀ hC).mp hH
  exact_mod_cast h

end Rigidity.W6Data
#print axioms Rigidity.W6Data.exists_dyadic_of_trajectory_bound
