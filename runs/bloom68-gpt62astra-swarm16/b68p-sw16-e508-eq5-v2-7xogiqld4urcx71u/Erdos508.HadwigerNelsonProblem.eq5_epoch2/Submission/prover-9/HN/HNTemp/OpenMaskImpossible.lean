import Submission.HN.HNTemp.FramePackets14
import Submission.HN.HNTemp.PacketCover14

/-!
# No regular-open binary sign envelope can give a measurably 3-colorable shell

Every right endpoint of a gap has a tilted image outside the open signs, else
the packet constructed in the endpoint's frame contradicts local three-color
triangle rigidity. The tilt has infinite order but the boundary is closed.
-/
namespace HNRibbon
open Filter Set MeasureTheory

private theorem transport_left {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V)
    (hdis : Disjoint U V) (hd : Dense (U ∪ V)) (hK : (U ∪ V)ᶜ ⊆ closure U ∩ closure V)
    (hswap : Swaps rot60 U V) {c : ℂ → Fin 3} (hc : AEMeasurable c volume)
    (hp : HN15.UnitProperOn c (oppositeSums U V)) {b : Circle} (hb : b ∉ U ∪ V)
    (left : HN15.LeftGap b U) : HN15.tilt*b ∉ U ∪ V := by
  intro hh
  obtain ⟨_, _, _, _, _, _, ⟨P⟩⟩ := exists_framed_packet hU hV hdis hd hK hswap b hb hh left.exists_wide
  exact P.false_inFrame (isOpen_oppositeSums hU hV) hc hp

/-- At least four colors are needed for the unit edges of the opposite-sign shell,
if the signs have a dense open unambiguous domain and both approach every residual point. -/
theorem open_mask_impossible {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V)
    (hu : U.Nonempty) (hv : V.Nonempty) (hdis : Disjoint U V) (hd : Dense (U ∪ V))
    (hK : (U ∪ V)ᶜ ⊆ closure U ∩ closure V) (hswap : Swaps rot60 U V)
    {c : ℂ → Fin 3} (hc : AEMeasurable c volume) (hp : HN15.UnitProperOn c (oppositeSums U V)) : False := by
  apply HN15.no_local_gap_transport hU hV hu hv hdis hd
  intro b hb hgap
  rcases hgap with h|h
  · exact transport_left hU hV hdis hd hK hswap hc hp hb h
  · rw [union_comm] at hb ⊢
    apply transport_left hV hU hdis.symm (union_comm U V ▸ hd) _ hswap.symm hc _ hb h
    · simpa only [union_comm V U,inter_comm (closure V)] using hK
    · simpa only [oppositeSums_comm V U] using hp

end HNRibbon
