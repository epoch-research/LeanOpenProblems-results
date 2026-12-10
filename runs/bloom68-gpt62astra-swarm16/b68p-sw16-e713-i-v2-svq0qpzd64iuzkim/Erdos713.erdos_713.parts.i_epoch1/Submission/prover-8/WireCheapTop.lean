import Submission.WireRecordSupply
import Submission.WireGraph

/-! # From certified-host containment to all-order cheapness of `WireGraph.L` -/

namespace Erdos713.WireCheap

open Filter SimpleGraph

/-- If every sufficiently large certified host at one fixed base contains the
wire graph `L`, then its extremal number is little-o on all orders. -/
theorem littleO_of_supply_contains
    (hcopy : ∃ base : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)),
        Nonempty (Supply G A B base) → WireGraph.L ⊑ G) :
    (fun n : ℕ => (extremalNumber n WireGraph.L : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  obtain ⟨base, h⟩ := hcopy
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  by_contra hnc
  obtain ⟨n, hn, G, A, B, hfree, hsup⟩ := exists_record_supply WireGraph.L hnc base N
  exact hfree (hN n hn G A B hsup)

end Erdos713.WireCheap
