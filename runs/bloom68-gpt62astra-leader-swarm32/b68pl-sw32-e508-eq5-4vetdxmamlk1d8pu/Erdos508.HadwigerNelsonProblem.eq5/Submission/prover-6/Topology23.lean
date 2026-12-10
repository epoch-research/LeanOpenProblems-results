import Submission.CoverEndpoint23
import Submission.FragmentReroute2

/-! # Nonexistence of a five-hue open dense cover satisfying the arm and link conditions -/

namespace HN
open Set Metric GraphDisk1

/-- The purely topological endpoint. The closures of the five open, independent hues
cannot simultaneously have a totally disconnected triple locus, locally finite cyclic
links, no full mask and no three- or four-cycles of continuum arms. -/
theorem no_cover_of_geometry (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i))
    (hD : Dense (⋃ i, U i)) (c : ℂ → Fin 5)
    (hc : ∀ x y : ℂ, ‖x-y‖ = 1 → c x ≠ c y)
    (hcU : ∀ i x, x ∈ U i → c x = i)
    (hdust : IsTotallyDisconnected (ClipHonest.triple (fun i => closure (U i))))
    (hfinite : (square ∩ {x | ¬(ClipHonest.graph (fun i => closure (U i)) x).IsAcyclic}).Finite)
    (hmiss : ∀ x : ℂ, ∃ i, x ∉ closure (U i))
    (h3 : ∀ x : ℂ, ¬ ArmReroute.ArmCycle 3 (fun i => closure (U i)) x)
    (h4 : ∀ x : ℂ, ¬ ArmReroute.ArmCycle 4 (fun i => closure (U i)) x) : False := by
  apply CoverEndpoint.no_fragment_maps U hO hD
  · intro i x hx y hy he
    exact hc x y (by simpa only [dist_eq_norm] using he) ((hcU _ _ hx).trans (hcU _ _ hy).symm)
  · intro n _ F col hF hf hfull hdis
    exact ArmReroute.fragment_globalizer square CoverEndpoint.compact_square _
      (fun _ => isClosed_closure) F hF hf col hfull hdis hdust hfinite
      (fun x _ => hmiss x) (fun x _ => h3 x) (fun x _ => h4 x) 1 one_pos

end HN
#print axioms HN.no_cover_of_geometry
