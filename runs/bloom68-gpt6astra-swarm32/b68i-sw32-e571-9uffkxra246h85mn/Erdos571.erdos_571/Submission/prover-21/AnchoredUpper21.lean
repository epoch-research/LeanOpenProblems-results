import Submission.FrameworkUpperStep17
import Submission.FiniteLocalForcing15
import Submission.HeavyToClean15
import Submission.LightToUpper15

/-!
# The unconditional general anchored-subdivision upper bound

The finite heavy-path forcing theorem supplies clean-path abundance. The
support-disjoint auxiliary graph supplies the matching light-path bound. Their
analytic integration, including regularization, applies at every subdivision
length, including zero internal vertices.
-/

namespace Erdos571

open SimpleGraph Filter Asymptotics

/-- The actual anchored upper theorem, with no remaining counting or forcing
hypotheses. All graph and asymptotic assumptions are precisely those required
by the rooted realization step. -/
theorem anchoredUpper21 : FrameworkStep17.AnchoredUpper := by
  classical
  intro A B _ _ F hF hA hB hnoiso α hα₁ hα₂ hupper k
  letI : Nontrivial (A ⊕ B) := by
    obtain ⟨v⟩ := hF.nonempty
    obtain ⟨w, hw⟩ := hnoiso v
    exact ⟨⟨v, w, F.ne_of_adj hw⟩⟩
  let P : (ℕ → ℕ) → Prop :=
    fun f => Monotone f ∧ f 0 = 1 ∧ f 1 = 1 ∧ ∀ i, 1 ≤ f i
  have hclean : CleanToUpper15.CleanPathAbundance
      (AnchoredPaths.graph F k) (k + 1) (k + 3) P :=
    HeavyToClean15.cleanPathAbundance_of_local_forcing
      (AnchoredPaths.graph F k) (k + 1) (k + 3)
      (FiniteLocalForcing15.exists_finite_localForcing F k)
  have hlight : CleanToUpper15.LightPathBound
      (AnchoredPaths.graph F k) (k + 1) (k + 3) α P :=
    LightToUpper15.lightPathBound_of_isBigO_for F hF hA hB α
      (by linarith) hupper k P
  have hαn : α < ((k + 3 : ℕ) : ℝ) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    linarith
  simpa only [Nat.cast_add, Nat.cast_ofNat] using
    CleanToUpper15.isBigO_extremalNumber_of_clean_light_for
      (AnchoredPaths.graph F k) (k + 1) (k + 3) α P hαn hclean hlight

end Erdos571
