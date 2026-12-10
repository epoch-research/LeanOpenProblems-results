import Submission.Proof.Unweight13

/-! # Exact finite-height Dirichlet-mode consumer -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset Real
namespace Fejer13

noncomputable def logMode (f : ℕ → ℂ) (k : ℕ) (L t : ℝ) : ℂ :=
  LSeries (fun n : ℕ => (Complex.log n/(L:ℂ))^k * f n) (1+1/(L:ℂ)+Complex.I*(t:ℂ))

lemma mode_eq (f : ℕ → ℂ) (k : ℕ) {L : ℝ} (hL : 0<L) (ξ : ℝ) :
    (∑' n : ℕ, (wt k L n • f n) * phase (ξ*(log n/L^2))) = logMode f k L (-(2*π)*ξ/L^2) := by
  unfold logMode LSeries
  apply tsum_congr; intro n
  rcases eq_or_ne n 0 with rfl|hn
  · rw [wt_zero _ hL,zero_smul,zero_mul,LSeries.term_zero]
  have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [LSeries.term_of_ne_zero hn,Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]
  simp only [wt,Complex.real_smul,Complex.ofReal_mul,rpow_def_of_pos hn',Complex.ofReal_exp,
    Complex.ofReal_pow,Complex.natCast_log,phase,div_eq_mul_inv]
  rw [← Complex.exp_neg]
  have h : Complex.exp (↑(log n*-(1+1/L) : ℝ)) *
      Complex.exp (Complex.I*(2*π*(ξ*(log n/L^2)) : ℝ)) =
      Complex.exp (-(Complex.log n * (1+1/(L:ℂ)+Complex.I*((-(2*π)*ξ/L^2 :ℝ):ℂ)))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_inv,Complex.natCast_log] at h ⊢
  rw [← h]
  ring

/-- A finite bound in terms of actual `LSeries` test values on the same line
`Re(s)=1+1/L` for all the needed shifts. Only `‖f n‖≤1` is assumed about the
arithmetic coefficients. -/
theorem short_finite {N : ℕ} [NeZero N] (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (k : ℕ)
    {L η E : ℝ} (hL : 4≤L) (hη : 0<η) (hh : 2*η≤1) (hE : 0≤E)
    (hm : ∀ t : ℝ, |t| ≤ 2*π*(N:ℝ)/L^2 → ‖logMode f k L t‖ ≤ E)
    (u v : ℕ) (hu : 0<u) (huv : u≤v) (hl : L ≤ log u) (hr : log v ≤ L+1) :
    ‖∑ n ∈ Ioc u v, f n‖ ≤ 4*exp 3*exp L*dyadError k N L η E := by
  have hp : 0<L := by linarith
  have he : 0 ≤ dyadError k N L η E := by unfold dyadError; have := Cpos k; positivity
  apply unweight f k (by linarith) he u v hu huv hl hr
  intro b hub hbv
  apply weighted_dyad (a:=fun n => wt k L n • f n) k hL hη hh hE
  · intro n; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (wt_nonneg k hp n)]
    exact (mul_le_mul_of_nonneg_left (hf _) (wt_nonneg k hp _)).trans_eq (mul_one _)
  · intro r hr s hs; rw [mode_eq _ _ hp]
    apply hm
    simp only [abs_div,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg L),abs_of_pos (two_pos : (0:ℝ)<2),abs_of_pos pi_pos]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : (r:ℝ)<N := Nat.cast_lt.mpr (mem_range.mp hr)
    have h2 : (s:ℝ)<N := Nat.cast_lt.mpr (mem_range.mp hs)
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) r],by linarith [Nat.cast_nonneg (α:=ℝ) s]⟩
  · exact hu
  · exact hl
  · exact hub
  · have := log_le_log (by exact_mod_cast hu.trans_le hub : 0<(b:ℝ)) (Nat.cast_le.mpr hbv)
    linarith

end Fejer13
