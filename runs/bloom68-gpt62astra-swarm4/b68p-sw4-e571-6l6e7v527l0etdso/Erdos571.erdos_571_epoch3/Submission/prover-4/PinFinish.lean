import Submission.PinUpper
import Submission.PinShadow
import Submission.PinLift
import Submission.PinLightRoutes

/-! Transfer of the extremal upper bound via the collision-free shadow and rich biclique cases. -/

open SimpleGraph

namespace Erdos571.TwoPin

/-- The light outcome realizes the bounded-degree shadow graph, with no path collisions. -/
theorem Pattern.light_bridge {U E : Type} (p : Pattern U E) (s : ℕ) (hconn : p.graph.Connected)
    (C L : ℕ) : ∃ B : ℕ, 0 < B ∧
      ∀ {q : ℕ} [NeZero q] (G : SimpleGraph (Fin q)) [DecidableRel G.Adj] (d : ℕ),
        0 < d → Light G (s + 1) d C L → p.pinned s ⊑ G ∨
          ∃ n m : ℕ, n ≤ 2 * G.maxDegree ∧ d ^ (s + 3) ≤ B * q * m ∧
            m ≤ extremalNumber n p.graph := by
  classical
  obtain ⟨B,hB,f⟩ := light_routes s C L
  refine ⟨B,hB,?_⟩
  intro q _ G _ d hd hl
  obtain ⟨R,hR⟩ := f G d hd hl
  obtain ⟨n,Q,hn,hQ⟩ := R.shadow G
  by_cases hc : p.graph ⊑ Q.graph
  · exact Or.inl ((p.lift_contained Q hconn hc s).trans hQ)
  · refine Or.inr ⟨n,R.P.card,hn,by simpa using hR,?_⟩
    have := card_edgeFinset_le_extremalNumber (G := Q.graph) (H := p.graph) hc
    simpa [Q.card_edgeFinset] using this

/-- Uniform upper transfer, assuming only the universal rich-path forcing lemma. -/
theorem Pattern.pinned_upper_of_rich {U E : Type} [Fintype U] [Fintype E]
    (p : Pattern U E) (s : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hβ1 : β < 1)
    (hconn : p.graph.Connected) (hupper : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ,
      (extremalNumber n p.graph : ℝ) ≤ A * (n : ℝ) ^ (1 + β))
    (hrich : ∀ K j c : ℕ, 2 ≤ j → j ≤ s + 1 → 0 < K → 0 < c → ∃ M req : ℕ,
      ∀ {q : ℕ} (G : SimpleGraph (Fin q)) [DecidableRel G.Adj] (d : ℕ),
        req ≤ d → G.maxDegree ≤ K * d → Rich G j d c M →
          (biclique (Fintype.card U)).pinned s ⊑ G) :
    ∃ A' : ℝ, 0 < A' ∧ ∀ n : ℕ, (extremalNumber n (p.pinned s) : ℝ) ≤
      A' * (n : ℝ) ^ (1 + 1 / ((s : ℝ) + 2 - β)) := by
  apply p.pinned_upper_of_bridge s β hβ hβ1 hupper _ (p.light_bridge s hconn)
  intro K j c hj hj' hK hc
  obtain ⟨M, req, f⟩ := hrich K j c hj hj' hK hc
  exact ⟨M, req, fun G _ d hr hmax hR => (p.pinned_biclique s).trans (f G d hr hmax hR)⟩

end Erdos571.TwoPin
