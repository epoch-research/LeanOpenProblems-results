import Submission.BookToTwin11
import Submission.CScale3

/-! A graph with at most `2*b+C` disjoint square pages per edge, nearly extremal in the
natural `b`-clone scale, admits a near-plane quotient on clusters of near-twins. -/
namespace Erdos713.BookStability
open Filter SimpleGraph
open scoped Classical

/-- Stage C: structural stability, uniform in the additive allowance `C` once fixed. -/
theorem book_quotient (C : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧ ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), BookCount.BookFree G (2*b+C) →
        (1-δ)*(n : ℝ)*Real.sqrt ((b : ℝ)*n) ≤ 2*(G.edgeFinset.card : ℝ) →
        ∃ (N : ℕ) (Q : SimpleGraph (Fin N)) (cell : Fin N → Finset (Fin n)),
          GoodQuotient G Q cell b e := by
  obtain ⟨s, hs, hs', hQuot⟩ := Clustering.quotient_of_ball_data_eventually e he
  obtain ⟨δ, hδ, hδs, hTwin⟩ := book_to_twin_eventually C hs hs'
  refine ⟨δ, hδ, hδs.trans hs', ?_⟩
  filter_upwards [hTwin, hQuot] with b hTwinB hQuotB
  filter_upwards [hTwinB, hQuotB] with n hTwinN hQuotN
  intro G hf hnear
  obtain ⟨hlo, hhi, _, U, hU, hd, hballs⟩ := hTwinN G hf hnear
  exact hQuotN G U hU hd hlo hhi hballs

end Erdos713.BookStability
