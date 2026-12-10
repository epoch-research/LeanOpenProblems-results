import Submission.Proof.AllMode14
import Submission.Proof.SiegelJoin26
/-! # Unconditional savings for all normalized Möbius-character modes -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Actual14
open Filter MobiusMode14 Complex DirichletCharacter

/-- A single log-moment order, uniform for every Dirichlet character of the tested
moduli and every positive, negative, or zero test frequency. -/
theorem all_mode (a K : ℝ) (k : ℕ) (hK : 0 ≤ K) (hk : 20*(a+1) ≤ (k:ℝ)) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ L^K → ∀ χ : DirichletCharacter ℂ q,
      ∀ t : ℝ, |t| ≤ L^K → ‖mode χ k L (1+1/(L:ℂ)+Complex.I*t)‖ ≤ L^(-a) :=
  AllMode14.mode_all SiegelJoin26.norm_lower a K k hK hk

/-- A convenient unbundled coefficient interface. Each `k` depends only on the
savings exponent, not even on the fixed modulus/height bound. -/
theorem all_LSeries (a : ℝ) : ∃ k : ℕ, ∀ K : ℝ, 0 ≤ K →
    ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, (hq : 0 < q) → (q:ℝ) ≤ L^K → ∀ χ : DirichletCharacter ℂ q,
    ∀ t : ℝ, |t| ≤ L^K → ‖LSeries (fun n : ℕ => (Complex.log n / (L:ℂ))^k *
      (χ n * (↑(ArithmeticFunction.moebius n) : ℂ))) (1+1/(L:ℂ)+I*t)‖ ≤ L^(-a) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (20*(a+1))
  refine ⟨k,?_⟩
  intro K hK
  filter_upwards [all_mode a K k hK hk.le] with L H q hq hsize χ t ht
  have : NeZero q := ⟨hq.ne'⟩
  exact H q hsize χ t ht

end Erdos970.Actual14
