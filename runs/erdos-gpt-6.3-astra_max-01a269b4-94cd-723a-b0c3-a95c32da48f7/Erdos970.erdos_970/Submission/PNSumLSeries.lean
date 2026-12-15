import Submission.PNDef

/-! Auxiliary Dirichlet-series identities and bounds for Liouville. -/

set_option autoImplicit false
noncomputable section
namespace E970.PN
open ArithmeticFunction hiding log id
open scoped ComplexOrder

/-- Liouville as a complex sequence. -/
def lioSeq (n : ℕ) : ℂ := liouville n

lemma lioSeq_norm (n : ℕ) (hn : n ≠ 0) : ‖lioSeq n‖ = 1 := by
  simp [lioSeq, liouville_apply hn, norm_pow]

lemma small_lio : Small lioSeq := by
  intro n hn
  rw [lioSeq_norm n hn.ne']
  exact le_add_of_nonneg_right (Real.log_natCast_nonneg _)

/-- Complete multiplicativity of the summands allows a direct Euler product. -/
private def lioTerm (s : ℂ) : ℕ →*₀ ℂ where
  toFun := LSeries.term lioSeq s
  map_zero' := LSeries.term_zero _ _
  map_one' := by simp [lioSeq, liouville_apply_one]
  map_mul' m n := by
    have hz : lioSeq 0 = 0 := by simp [lioSeq]
    have hc : ((m:ℂ)*n)^(-s) = (m:ℂ)^(-s) * (n:ℂ)^(-s) := by
      simpa only [Complex.ofReal_natCast] using
        Complex.mul_cpow_ofReal_nonneg m.cast_nonneg n.cast_nonneg (-s)
    simp only [LSeries.term_def₀ hz, Nat.cast_mul, hc, lioSeq, liouville_apply_mul,
      Int.cast_mul]
    ring

private lemma lioTerm_prime (s : ℂ) (p : Nat.Primes) :
    lioTerm s p = -((p:ℂ)^(-s)) := by
  change LSeries.term lioSeq s p = _
  rw [LSeries.term_def₀ (show lioSeq 0 = 0 by simp [lioSeq])]
  simp [lioSeq, liouville_apply p.prop.ne_zero, cardFactors_apply_prime p.prop]

/-- Prime by prime the Euler product for Liouville times that for ζ equals
that for ζ at twice the argument. -/
lemma lio_mul_zeta {s : ℂ} (hs : 1 < s.re) :
    LSeries lioSeq s * riemannZeta s = riemannZeta (2*s) := by
  have hs₂ : 1 < (2*s).re := by rw [two_mul, Complex.add_re]; linarith
  have hl : LSeriesSummable lioSeq s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n hn ↦ (lioSeq_norm n hn).le) hs
  have hp : HasProd (fun p : Nat.Primes ↦ (1 - lioTerm s p)⁻¹) (LSeries lioSeq s) :=
    EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := lioTerm s) hl.norm
  refine (hp.mul (riemannZeta_eulerProduct_hasProd hs)).unique
    ((riemannZeta_eulerProduct_hasProd hs₂).congr_fun ?_)
  intro p
  have he : (p:ℂ)^(-(2*s)) = ((p:ℂ)^(-s))^2 := by
    simpa only [Nat.cast_ofNat, mul_neg] using Complex.cpow_nat_mul (p:ℂ) 2 (-s)
  rw [lioTerm_prime, he, ← mul_inv]
  congr 1
  ring

/-- Absolute convergence comparison with ζ on the real axis. -/
private lemma norm_LSeries_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {r : ℝ} (hr : 1 < r) {s : ℂ} (hs : r ≤ s.re) :
    ‖LSeries f s‖ ≤ ‖riemannZeta r‖ := by
  have hr' : 1 < (r:ℂ).re := hr
  have hf' := LSeriesSummable_of_bounded_of_one_lt_re (f := f)
    (fun n _ ↦ hf n) (hr.trans_le hs)
  have h₁ := LSeriesSummable_one_iff.mpr hr'
  calc
    _ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hf'.norm
    _ ≤ ∑' n, ‖LSeries.term 1 (r:ℂ) n‖ := by
      refine hf'.norm.tsum_le_tsum (fun n ↦ ?_) h₁.norm
      exact (LSeries.norm_term_le s (show ‖f n‖ ≤ ‖(1:ℕ → ℂ) n‖ by simpa using hf n)).trans
        (LSeries.norm_term_le_of_re_le_re 1 hs n)
    _ = (riemannZeta r).re := by
      rw [← LSeries_one_eq_riemannZeta hr', LSeries, Complex.re_tsum h₁]
      apply tsum_congr
      intro n
      have hn : 0 ≤ LSeries.term 1 (r:ℂ) n := LSeries.term_nonneg (by simp) r
      exact congrArg Complex.re (Complex.norm_of_nonneg' hn)
    _ ≤ _ := Complex.re_le_norm _

lemma zeta_double_bound {s : ℂ} (hs : 3/4 ≤ s.re) :
    ‖riemannZeta (2*s)‖ ≤ ‖riemannZeta ((3/2:ℝ):ℂ)‖ := by
  have hs' : (3/2:ℝ) ≤ (2*s).re := by rw [two_mul, Complex.add_re]; linarith
  rw [← LSeries_one_eq_riemannZeta (by linarith : 1 < (2*s).re)]
  exact norm_LSeries_le (fun _ ↦ by simp) (by norm_num) hs'

/-- Reciprocal ζ is bounded in absolute value by the same majorant, using μ. -/
lemma inv_zeta_bound {r : ℝ} (hr : 1 < r) {s : ℂ} (hs : r ≤ s.re) :
    ‖(riemannZeta s)⁻¹‖ ≤ ‖riemannZeta r‖ := by
  have he := LSeries_one_mul_Lseries_moebius (hr.trans_le hs)
  rw [LSeries_one_eq_riemannZeta (hr.trans_le hs)] at he
  rw [inv_eq_of_mul_eq_one_right he]
  refine norm_LSeries_le (fun n ↦ ?_) hr hs
  rw [Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one (n:=n)

end E970.PN
