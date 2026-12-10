import Submission.NearCover8
import Submission.NearCharts
import Submission.GoodTemplates
import Submission.BadTemplates
import Submission.Checksum

/-! # Small cover of the full tags of an exceptional progression -/

namespace E138

/-- Near-frozen orbits admit a low-description finite tag-word cover. Almost all
charts use one quadratic modulo their chart modulus; any exceptional chart is
encoded coordinatewise, and there are at most `2*(B+1)` such charts. -/
theorem count_near (B m K : ℕ) (hm : 0 < m) :
    ∃ C : ℕ, ∀ᶠ k : ℕ in Filter.atTop, ∀ R : ℕ, 1 < R → ∀ q : Fin m → ℕ,
      ∀ Q : ℕ, 2 ≤ Q → (∀ j, 0 < q j ∧ q j ≤ Q) →
      ∃ T : Finset (Fin k → Tag B m), T.card ≤ (k+1)^C * Q^(3*m + 8*(B+1)^2) ∧
        ∀ a d, Near B m k K R d → word k (tag B m k K R q) a d ∈ T := by
  refine count_near_from_templates (B:=B) (m:=m) (K:=K) ?_ ?_ good_templates ?_
  · obtain ⟨C,hC⟩ := check_templates B m K
    refine ⟨C, ?_⟩
    filter_upwards [hC] with k hk
    intro R hR
    exact hk R
  · refine ⟨8*(B+1), ?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1:ℕ)] with k hk
    intro R hR j q hq
    simpa [pow_mul] using (bad_templates (B:=B) (m:=m) (K:=K) (R:=R) (k:=k) (j:=j) (q:=q) hk hq)
  · intro k R a d hk hR hn
    obtain ⟨z,s,hs,hz,hg⟩ := near_affine_charts (a:=a) hm hk hn
    exact ⟨s,hs,fun j hj ↦ energy_good j z (hg j hj)⟩

end E138
