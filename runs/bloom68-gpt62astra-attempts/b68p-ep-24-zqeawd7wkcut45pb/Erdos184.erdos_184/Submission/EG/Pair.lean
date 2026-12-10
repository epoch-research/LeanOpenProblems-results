import Submission.EG.PairExtract
import Submission.EG.PairPackets

/-! Contact pairing for one core, conditional only on closing disjoint packets. -/
namespace EG

/-- Pair all but at most one regular contact at each exterior vertex, group the
pairs into bounded packets, and close precisely their edges. -/
theorem pairReduction : CanClosePackets → HasPairReduction := by
  intro close B L Z E F h s m D mid len hd hB onE expE _across hm hD deg out bd
  let R := B \ Z
  have hRB : R ⊆ B := Finset.sdiff_subset
  have hLR : Disjoint L R := hd.mono_right hRB
  obtain ⟨I, sel⟩ := Pairing.extract F L R hLR
  have hI := sel.card.trans hm
  obtain ⟨pkt, st⟩ := Pairing.assign I hI hD (sel.conflicts hRB hLR deg out)
  have data : PacketData I pkt B m D := {
    card := hI
    vertex_ok := fun t ht => ⟨hRB (sel.regular ht (by simp : t.a ∈ Pairing.ports t)),
      hRB (sel.regular ht (by simp : t.b ∈ Pairing.ports t)),
      Finset.disjoint_left.mp hd (sel.middle t ht), sel.distinct t ht⟩
    edge_disj := sel.separate
    load := fun v _ => by simpa only [Pairing.mem_ports] using sel.port_load deg v
    packet_size := st.size
    packet_disj := st.disj }
  obtain ⟨U, hUE, hexp, hcover⟩ := close I pkt B E h s m D len data onE expE hB bd
  refine ⟨F \ I.biUnion Triple.edges, Finset.sdiff_subset, sel.leftover, U, hUE, hexp, ?_⟩
  rw [Finset.sdiff_sdiff_eq_self sel.edges_sub]
  obtain ⟨M, hAtom, hsum, hcard⟩ := hcover
  exact ⟨M, hAtom, hsum, hcard.trans st.cost⟩

end EG
