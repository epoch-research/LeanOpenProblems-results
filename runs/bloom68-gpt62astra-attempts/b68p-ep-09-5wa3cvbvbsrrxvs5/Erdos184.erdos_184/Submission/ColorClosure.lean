import Submission.CCScales
import Submission.CCRoute

/-! Three-color closure in a strong expander. All lists, and hence the coloring,
are chosen before the terminal pairs are specified. -/
namespace EG
open Finset SimpleGraph

/-- For all sufficiently large orders (depending only on `A`), one coloring
supports the simultaneous disjoint returns in `ColorClosure A`. -/
theorem colorClosure (A : ℕ) : ColorClosure A := by
  classical
  obtain ⟨N,hN⟩ := CC.scales A
  refine ⟨N,?_⟩
  intro V _ G hb hex
  obtain ⟨P⟩ := hN (Fintype.card V) hb
  obtain ⟨R⟩ := CC.buildLayers G hex P.order P.positive P.threshold P.halfDegree P.gain P.reach
  have nb (v : V) : P.t ≤ ((G.neighborFinset v).card : ℝ) := by
    rw [card_neighborFinset_eq_degree]
    linarith only [Rt.degree_of_expands hex P.order v, P.halfDegree, P.threshold]
  obtain ⟨c,rich⟩ := CC.color_layers R nb P.blocks P.count
  refine ⟨c,?_⟩
  intro k x y hk ends load
  obtain ⟨p,hpath,hdis,hclr⟩ := CC.route_requests rich (Rt.preconnected_of_expands hex P.positive)
    hk ends load P.load P.volume
  exact ⟨p,hpath,hdis,fun i => (hclr i).interior,fun i a b he => (hclr i).edges s(a,b) he⟩

end EG
