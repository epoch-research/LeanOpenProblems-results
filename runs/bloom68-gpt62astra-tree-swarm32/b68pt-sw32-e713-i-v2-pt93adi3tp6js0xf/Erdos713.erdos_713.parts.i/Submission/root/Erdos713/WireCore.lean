import Submission.Erdos713.Wiring
import Submission.Erdos713.WireSafe

/-! # The robust path criterion for mapping the bare equality core -/
namespace Erdos713.BoolNet
open E713 Pattern SimpleGraph Finset
open scoped Classical

/-- It suffices to realize the robust path relation at both ends of each
pattern edge. This produces the injective core map required before booking
the ears in a possibly larger graph. -/
theorem exists_wire_core {V : Type*} [Fintype V] (G : SimpleGraph V) (F : Pattern)
    (k T : ℕ) (r : F.Role ↪ V)
    (hT : 2 * Fintype.card F.Role + 4*(k*F.edgeCount) + 2 ≤ T)
    (hdeg : ∀ x, T ≤ G.degree x)
    (paths : ∀ e, wireSafe G k T (r (.inr (F.right e))) (r (.inl (F.left e)))) :
    ∃ q : Core F k ↪ V, (∀ i, q (.role i) = r i) ∧
      ∀ t : ℕ, ∀ {u v : Core F k}, Arc F k t (.core u) (.core v) → G.Adj (q u) (q v) := by
  classical
  obtain ⟨q,hr,hb,ho,hn,hc⟩ := wire_core_arcs G F k T (goodTurn G T) r hT hdeg (by
    intro a u b h S hS
    let D := (turnCN G a b).filter fun v => T ≤ (turnCN G u v).card
    obtain ⟨v,hv,hs⟩ := wiring_choose_not_mem D S (hS.trans_le h)
    obtain ⟨hab,ht⟩ := Finset.mem_filter.mp hv
    obtain ⟨x,hx,hs'⟩ := wiring_choose_not_mem (turnCN G u v) S (hS.trans_le ht)
    have hcv : G.Adj a v ∧ G.Adj b v := by simpa only [turnCN_mem] using hab
    have hcx : G.Adj u x ∧ G.Adj v x := by simpa only [turnCN_mem] using hx
    exact ⟨v,hs,x,hs',hcv.1,hcv.2,hcx.1,hcx.2⟩) paths
  refine ⟨q,hr,?_⟩
  intro t u v h
  cases h with
  | book b => exact hb b
  | oldWing e j s => exact ho e j s
  | newWing e j s => exact hn e j s
  | cross e => exact hc e

end Erdos713.BoolNet
