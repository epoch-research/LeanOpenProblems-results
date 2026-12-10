import Submission.E713.PrismTraceDefs
import Submission.E713.PTFCS
import Submission.E713.PTFCover

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos713Partial.Prism
open PTF

private theorem sum_sq_uniform {I : Type} [Fintype I] (a : I → ℕ) (B : ℕ)
    (ha : ∀ i, a i ^ 2 ≤ B) : (∑ i, a i)^2 ≤ (Fintype.card I)^2 * B := by
  calc
    _ ≤ Fintype.card I * ∑ i, a i^2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I ↦ (1 : ℕ)) a
    _ ≤ Fintype.card I * (Fintype.card I * B) := by
      apply Nat.mul_le_mul_left
      calc
        _ ≤ ∑ _i : I, B := Finset.sum_le_sum fun i _ ↦ ha i
        _ = _ := by simp
    _ = _ := by ring

/-- If every indexed 64-cycle fails a comparison, its trace count is at most
`4096² b D` times the length-62 trace count. -/
theorem traceFail : TraceFail := by
  classical
  refine ⟨4096^2, by norm_num, ?_⟩
  intro X E _ _ _ g b D c hD hn
  have tests : Fintype.card Tests = 4096 := by norm_num [Tests, Ix]
  have hs : (Nat.card (Cycles g))^2 ≤ (Fintype.card Tests)^2 *
      ((b * moment g 31) * (D * moment g 30)) := calc
    _ ≤ (∑ t : Tests, fails g c t)^2 := Nat.pow_le_pow_left (cover_card g c hn) 2
    _ ≤ _ := sum_sq_uniform _ _ fun t ↦ single_test g (tag g c t.2.1) t.2.2 (tag_cap g c _) hD
  rw [← moment_cycles g, tests] at hs
  have h : moment g 31 ≤ 4096^2 * b * D * moment g 30 := by
    by_cases hz : moment g 31 = 0
    · simp [hz]
    · apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
      calc
        moment g 31 * moment g 31 = (moment g 31)^2 := by ring
        _ ≤ _ := hs
        _ = _ := by ring
  rw [trace_moment g 31, trace_moment g 30]
  exact_mod_cast h

end Erdos713Partial.Prism
