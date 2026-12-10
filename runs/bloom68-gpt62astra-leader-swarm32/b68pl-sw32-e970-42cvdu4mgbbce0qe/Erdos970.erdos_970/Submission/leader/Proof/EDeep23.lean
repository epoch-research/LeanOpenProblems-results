import Submission.Proof.EFinite23
import Submission.Proof.ECapture23

/-! Upper sieve through a bounded power of the maximal sieving prime. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Euler23
open Finset Real Masked23
noncomputable section

/-- Deterministic finite upper sieve, arbitrary translations, w/o Mertens or any
distribution premise. Deep enough to retain at least half the whole Euler weight. -/
theorem deep_upper : ∃ c > (0:ℝ), ∀ (Q H : ℕ) (P : Finset ℕ), 2≤Q → P⊆Q.primesLE → Q^8≤H →
    ∀ (a : ℤ) (r : ℕ→ℤ), (survivors a H P r:ℝ)*Z P ≤ c*H := by
  obtain ⟨c,hc,h⟩ := safe_unconditional
  refine ⟨2*c,by positivity,fun Q H P hQ hp hpow a r ↦ ?_⟩
  have h0 : 0<Q := by omega
  have hd := h P (Q^4) H (fun p h ↦ Nat.prime_of_mem_primesLE (hp h)) (pow_pos h0 _)
    (by simpa only [←pow_mul] using hpow) a r
  have he := mul_le_mul_of_nonneg_left (capture hQ hp) (Nat.cast_nonneg (α:=ℝ) (survivors a H P r))
  linarith only [hd,he]

#print axioms deep_upper
end
end Erdos970.Euler23
