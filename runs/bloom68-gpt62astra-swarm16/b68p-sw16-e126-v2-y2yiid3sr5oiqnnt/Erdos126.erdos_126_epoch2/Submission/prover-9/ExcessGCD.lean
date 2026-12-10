import Submission.PolyBase
/-! Prime factors of a nonexceptional pair sum are bounded using its common part. -/
namespace Erdos126.Poly
theorem wt_add_le_gcd_of_wt_two_mul {p x c : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hc : 0 < c) {E : ℝ} (hE : 0 ≤ E) (h : wt p (x+c) ≤ wt p (2*x) + E) :
    wt p (x+c) ≤ wt p (x.gcd c) + (if p = 2 then Real.log 2 else 0) + E := by
  have ht : wt p (2*x) = wt p x + (if p = 2 then Real.log 2 else 0) := by
    unfold wt
    rw [Nat.factorization_mul (show 2 ≠ 0 by decide) hx.ne', Finsupp.add_apply,
      Nat.prime_two.factorization]
    by_cases h2 : p = 2
    · subst p; simp; ring
    · simp [h2]
  rw [ht] at h
  have hg : (x.gcd c).factorization p = min (x.factorization p) ((x+c).factorization p) := by
    rw [← Nat.gcd_self_add_right x c, Nat.factorization_gcd hx.ne' (by omega), Finsupp.inf_apply]
  by_cases hle : x.factorization p ≤ (x+c).factorization p
  · have hg' : wt p (x.gcd c) = wt p x := by rw [wt, hg, min_eq_left hle]; rfl
    rwa [hg']
  · have hg' : wt p (x.gcd c) = wt p (x+c) := by
      rw [wt, hg, min_eq_right (le_of_not_ge hle)]; rfl
    rw [hg']; split <;> linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]
end Erdos126.Poly
