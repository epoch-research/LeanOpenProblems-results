import Submission.HN.HNTemp.EndpointWings
import Submission.HN.HNTemp.PacketEndpoint7

/-! # Assemble the contact packet in the endpoint's frame

`exists_framed_wings` supplies just two curves per width.  The sixth-turn
symmetry rotates their approximating paths inside the *same* framed triangle
locus; it does not require the coloring to be invariant under any rotation.
All strict contacts, including the choice of tips and centers, are supplied
by `Erdos508.Contact.packet_of_end`.
-/

noncomputable section
namespace HNRibbon
open Erdos508.Contact Filter Set
open scoped Topology

/-- Add every rotated approximating path to an already established strict packet. -/
def framedPacketOfStrict {U V : Set Circle} (hswap : Swaps rot60 U V) (b : Circle)
    {L : ℝ} {s cut : ℕ → ℝ} (T : StrictPacket (inFrame b (oppositeSums U V)) L s cut)
    (wings : ∀ n β, sixty β → ArcsNear (TriLocus (inFrame b (oppositeSums U V)))
      (-L) (cut n) (arc β (s n))) :
    HN15.RibbonPacket (inFrame b (oppositeSums U V)) (-L) cut (rotO s) (rotI s) := by
  have hR : (rot60 : ℂ) = R := R_eq_cis.symm
  apply T.toRibbonPacket
  · intro n k
    change ArcsNear _ (-L) (cut n) (fun t => R ^ k.val * O (s n) t)
    simpa only [O_eq_arc, hR] using
      hswap.arcsNear_pow b k.val (wings n (Real.pi/3) (Or.inl rfl))
  · intro n k
    change ArcsNear _ (-L) (cut n) (fun t => R ^ k.val * I (s n) t)
    simpa only [I_eq_arc, hR] using
      hswap.arcsNear_pow b k.val (wings n (-(Real.pi/3)) (Or.inr rfl))

/-- On the exact scales and arcs returned by `exists_framed_wings`, a tilt into
one of the signs gives a full virtual packet.  The packet has the same `L`,
`K` and `s`; in particular there is no further subsequence or smaller interval. -/
def framedPacketOfWings {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Dense (U ∪ V)) (hswap : Swaps rot60 U V) (b : Circle)
    (hb : b ∈ closure U ∩ closure V) (hgap : b ∉ U ∪ V) (hh : HN15.tilt * b ∈ U ∪ V)
    {L K : ℝ} (hL : 0 < L) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[>] 0))
    (wings : ∀ n β, sixty β → ArcsNear (TriLocus (inFrame b (oppositeSums U V)))
      (-L) (-(K * (s n)^2)) (arc β (s n))) :
    HN15.RibbonPacket (inFrame b (oppositeSums U V)) (-L) (fun n => -(K * (s n)^2))
      (rotO s) (rotI s) := by
  have hneg (z : Circle) : z ∈ U ↔ -z ∈ V := by
    simpa only [neg_one_mul] using (hswap.neg_one.right z).symm
  have sc : Scales s (fun n => -(K * (s n)^2)) := by
    simpa only [neg_mul] using Scales.quadratic hs K
  exact framedPacketOfStrict hswap b (Classical.choice
    (packet_of_end hU hV hd hswap.left hswap.right hneg b hb hgap hh hL sc)) wings

/-- Select the two wing families at a left gap and obtain the complete packet
in that endpoint's frame, directly from hypotheses on the circle. -/
theorem exists_framed_packet {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V)
    (hdis : Disjoint U V) (hd : Dense (U ∪ V)) (hK : (U ∪ V)ᶜ ⊆ closure U ∩ closure V)
    (hswap : Swaps rot60 U V) (b : Circle) (hb : b ∉ U ∪ V) (hh : HN15.tilt * b ∈ U ∪ V)
    (wide : ∃ w > (0 : ℝ), ∀ t ∈ Ioo (-w) 0, b * Circle.exp t ∈ U) :
    ∃ L > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝[>] 0) ∧
      Nonempty (HN15.RibbonPacket (inFrame b (oppositeSums U V)) (-L)
        (fun n => -(K * (s n)^2)) (rotO s) (rotI s)) := by
  obtain ⟨L, hL, K, hK₀, s, hs, wings⟩ := exists_framed_wings hU hV hdis hK hswap b hb wide
  exact ⟨L, hL, K, hK₀, s, hs, ⟨framedPacketOfWings hU hV hd hswap b (hK hb) hb hh hL hs wings⟩⟩

end HNRibbon
