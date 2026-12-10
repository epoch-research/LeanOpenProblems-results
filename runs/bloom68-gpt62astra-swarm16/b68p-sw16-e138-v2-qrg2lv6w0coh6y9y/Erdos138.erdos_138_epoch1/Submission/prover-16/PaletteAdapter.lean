import Submission.PurePrimeAssign
import Submission.ProjectionWords

/-! A single prime palette controls exceptional labels on every actual radix progression. -/

namespace Erdos138.PaletteAdapter
open Filter

/-- The label primes and the exception bound are uniform over actual progressions and
all positive energies in the range of `ProjectionLayout.collided_profile`. -/
theorem ready (b C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (_ : PureRadix.Scales b C n p) [Fact p.Prime],
      ∃ ell : ZMod p → ℕ,
        (∀ z, (ell z).Prime ∧ 2^(n^4) < ell z ∧ ell z ≤ 2^(2*n^4)) ∧
        ∀ a : ActualAP (p^(n^6)) (n^13), ∀ E : ℕ, 0 < E → E ≤ 9*(n^6)*p^2*(n^13)^2 →
          ((Finset.univ.image (ProjectionLayout.lab p (n^6) (n^13) a)).filter
            (fun z => ell z ∣ E)).card < n^4 := by
  filter_upwards [PurePrimeAssign.large (C := ((2*C+4 : ℕ) : ℝ)) (by positivity)] with n hn
  intro p sc _
  let F := ProjectionLayout.actualWords p (n^6) (n^13)
  let H := PureRadix.heightCap p (n^6) (n^13)
  have hF : F.card ≤ 2^((2*C+4)*n^7) := calc
    _ ≤ PureRadix.wordCap p (n^6) (n^13) := ProjectionLayout.actualWords_card_le sc.prime.pos _ _
    _ ≤ 2^((2*C+3)*n^7) := sc.wordCap_le
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have hH : 1 ≤ H := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨ell,hprime,hbad⟩ := hn F (H := H) hH
    (by simpa only [Nat.cast_mul, Nat.cast_pow] using PureRadix.cast_le_exp_of_le_two_pow hF)
    (by simpa only [Nat.cast_mul, Nat.cast_pow] using PureRadix.cast_le_exp_of_le_two_pow sc.heightCap_le)
  refine ⟨ell,hprime,fun a E hE hbound => hbad _ (ProjectionLayout.mem_actualWords a) E hE (hbound.trans ?_)⟩
  apply Nat.le_succ_of_le
  gcongr
  decide

end Erdos138.PaletteAdapter
