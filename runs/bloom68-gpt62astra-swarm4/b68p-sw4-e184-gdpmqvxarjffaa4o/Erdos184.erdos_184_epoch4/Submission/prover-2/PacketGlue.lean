import Submission.PacketDefs

/-! # Gluing refinements of disjoint packets

`glue_packet_refinements` takes decompositions on the vertex types of the coarse
packets. It lifts their paid graphs to the ambient vertex type and takes their
supremum. The new packet family is the union of the lifted fine families. Every
fine packet retains a parent witnessing its size bound.
-/

namespace Erdos184

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {A : Finset V} {T : Finset (Finset V)}

/-- Disjoint packets contained in `A` can be charged at most `A.card` times in total. -/
theorem IsPackets.sum_card_le_active (hT : IsPackets G A T) :
    (∑ Q ∈ T, Q.card) ≤ A.card := by
  classical
  calc
    (∑ Q ∈ T, Q.card) = (T.biUnion id).card := (Finset.card_biUnion hT.disjoint).symm
    _ ≤ A.card := Finset.card_le_card (Finset.biUnion_subset_iff_forall_subset.mpr hT.contained)

namespace PacketGlue

/-- Extending a paid graph by isolated vertices preserves its cost and localizes its support. -/
theorem spanningCoe_paid [Fintype V] {Q : Finset V} {H : SimpleGraph ↥Q} {b : ℕ}
    (hle : H ≤ G.induce (Q : Set V)) (hc : CostLE H b) :
    H.spanningCoe ≤ G ∧ CostLE H.spanningCoe b ∧ H.spanningCoe.support ⊆ (Q : Set V) := by
  refine ⟨((map_monotone (Subtype.val : ↥Q → V)) hle).trans (G.spanningCoe_induce_le _), ?_, ?_⟩
  · obtain ⟨D, hgood, hdisj, hcovered, hcard⟩ := hc.pieces_image (Embedding.spanningCoe H).toCopy
    exact ⟨D, hgood, ⟨hdisj, hcovered.trans (edgeSet_map (Function.Embedding.subtype _) H).symm⟩,
      hcard⟩
  · rw [support_spanningCoe]
    rintro x ⟨z, _, rfl⟩
    exact z.property

/-- Forget the subtype tags on all vertices of all the fine packets in `Q`. -/
def ambientFamily (Q : Finset V) (U : Finset (Finset ↥Q)) : Finset (Finset V) :=
  U.map (Finset.mapEmbedding (Function.Embedding.subtype (· ∈ Q))).toEmbedding

theorem mem_ambientFamily {Q : Finset V} {U : Finset (Finset ↥Q)} {R : Finset V} :
    R ∈ ambientFamily Q U ↔ ∃ B ∈ U, B.map (Function.Embedding.subtype (· ∈ Q)) = R :=
  Finset.mem_map

@[simp] theorem sum_card_ambientFamily (Q : Finset V) (U : Finset (Finset ↥Q)) :
    (∑ R ∈ ambientFamily Q U, R.card) = ∑ B ∈ U, B.card := by
  simp [ambientFamily, Finset.sum_map]

/-- Separation in the local residual is separation in the ambient residual on the lifted packets. -/
theorem lift_packets {Q : Finset V} {H : SimpleGraph ↥Q} {U : Finset (Finset ↥Q)}
    (hU : IsPackets (G.induce (Q : Set V) \ H) Finset.univ U) :
    IsPackets (G \ H.spanningCoe) Q (ambientFamily Q U) := by
  let e : ↥Q ↪ V := Function.Embedding.subtype _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨B, hB, rfl⟩ := mem_ambientFamily.mp hR
    exact Finset.map_nonempty.mpr (hU.nonempty B hB)
  · intro R hR x hx
    obtain ⟨B, _, rfl⟩ := mem_ambientFamily.mp hR
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    exact a.property
  · intro R hR S hS hRS
    obtain ⟨B, hB, rfl⟩ := mem_ambientFamily.mp hR
    obtain ⟨C, hC, rfl⟩ := mem_ambientFamily.mp hS
    exact (Finset.disjoint_map e).mpr (hU.disjoint hB hC (ne_of_apply_ne (Finset.map e) hRS))
  · intro R hR S hS hRS x hx y hy hxy
    obtain ⟨B, hB, rfl⟩ := mem_ambientFamily.mp hR
    obtain ⟨C, hC, rfl⟩ := mem_ambientFamily.mp hS
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact hU.separated B hB C hC (ne_of_apply_ne (Finset.map e) hRS) a ha b hb
      ⟨hxy.1, fun hab ↦ hxy.2 ((map_adj_apply (f := e)).mpr hab)⟩

/-- Within one parent separation is supplied by its local family; across parents it comes
from `hT`. Nonemptiness prevents duplicate fine packets in different parents, hence the
exact sum identity (not just a union bound). -/
theorem refine_biUnion [DecidableEq V] {K : SimpleGraph V} (hT : IsPackets G A T) (hKG : K ≤ G)
    (U : Finset V → Finset (Finset V)) (hU : ∀ Q ∈ T, IsPackets K Q (U Q)) :
    IsPackets K A (T.biUnion U) ∧
      (∑ R ∈ T.biUnion U, R.card) = ∑ Q ∈ T, ∑ R ∈ U Q, R.card := by
  have hdisj : (T : Set (Finset V)).PairwiseDisjoint U := by
    intro Q hQ P hP hQP
    refine Finset.disjoint_left.mpr fun {R} hRQ hRP ↦ ?_
    obtain ⟨x, hx⟩ := (hU Q hQ).nonempty R hRQ
    exact Finset.disjoint_left.mp (hT.disjoint hQ hP hQP)
      ((hU Q hQ).contained R hRQ hx) ((hU P hP).contained R hRP hx)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Finset.sum_biUnion hdisj⟩
  · intro R hR
    obtain ⟨Q, hQ, hRQ⟩ := Finset.mem_biUnion.mp hR
    exact (hU Q hQ).nonempty R hRQ
  · intro R hR
    obtain ⟨Q, hQ, hRQ⟩ := Finset.mem_biUnion.mp hR
    exact ((hU Q hQ).contained R hRQ).trans (hT.contained Q hQ)
  · intro R hR S hS hRS
    obtain ⟨Q, hQ, hRQ⟩ := Finset.mem_biUnion.mp hR
    obtain ⟨P, hP, hSP⟩ := Finset.mem_biUnion.mp hS
    by_cases hQP : Q = P
    · subst P
      exact (hU Q hQ).disjoint hRQ hSP hRS
    · exact (hT.disjoint hQ hP hQP).mono ((hU Q hQ).contained R hRQ) ((hU P hP).contained S hSP)
  · intro R hR S hS hRS x hx y hy hxy
    obtain ⟨Q, hQ, hRQ⟩ := Finset.mem_biUnion.mp hR
    obtain ⟨P, hP, hSP⟩ := Finset.mem_biUnion.mp hS
    by_cases hQP : Q = P
    · subst P
      exact (hU Q hQ).separated R hRQ S hSP hRS x hx y hy hxy
    · exact hT.separated Q hQ P hP hQP x ((hU Q hQ).contained R hRQ hx)
        y ((hU P hP).contained S hSP hy) (hKG hxy)

private theorem cost_sup [Fintype V] {ι : Type*} (t : Finset ι) (H : ι → SimpleGraph V) (k : ι → ℕ)
    (hc : ∀ i ∈ t, CostLE (H i) (k i)) (hd : (t : Set ι).PairwiseDisjoint H) :
    CostLE (t.sup H) (∑ i ∈ t, k i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (CostLE.bot (V := V))
  | @insert i t hi ih =>
    have hm : t ⊆ insert i t := Finset.subset_insert _ _
    rw [Finset.sup_insert, Finset.sum_insert hi]
    apply (hc i (Finset.mem_insert_self ..)).sup (ih (fun j hj ↦ hc j (hm hj)) (Set.Pairwise.mono hm hd))
    exact Finset.disjoint_sup_right.mpr fun {j} hj ↦
      hd (Finset.mem_insert_self ..) (hm hj) (fun hij ↦ hi (hij ▸ hj))

end PacketGlue

/-- Ambient version: each local paid graph lives on `V` already, but must be supported in
its own coarse packet. No support hypothesis on the original ambient graph is needed. -/
theorem glue_ambient_packet_refinements [Fintype V] (hT : IsPackets G A T) (c r : ℕ)
    (u : Finset V → ℕ)
    (hlocal : ∀ Q ∈ T, ∃ H : SimpleGraph V, H ≤ G ∧ CostLE H (c * Q.card) ∧
      H.support ⊆ (Q : Set V) ∧ ∃ U : Finset (Finset V), IsPackets (G \ H) Q U ∧
        Q.card ≤ r * (∑ R ∈ U, R.card) ∧ ∀ R ∈ U, R.card ≤ u Q) :
    ∃ H : SimpleGraph V, H ≤ G ∧ CostLE H (c * A.card) ∧ H.support ⊆ (A : Set V) ∧
      ∃ S : Finset (Finset V), IsPackets (G \ H) A S ∧
        (∑ Q ∈ T, Q.card) ≤ r * (∑ R ∈ S, R.card) ∧
        ∀ R ∈ S, ∃ Q ∈ T, R ⊆ Q ∧ R.card ≤ u Q := by
  classical
  choose! H hHG hc hs U hU hcount hsize using hlocal
  have hd : (T : Set (Finset V)).PairwiseDisjoint H := by
    intro Q hQ P hP hQP
    exact SimpleGraph.disjoint_left.mpr fun x y e f ↦ Finset.disjoint_left.mp (hT.disjoint hQ hP hQP)
      (hs Q hQ e.left_mem_support) (hs P hP f.left_mem_support)
  have hcost : CostLE (T.sup H) (c * A.card) := by
    apply (PacketGlue.cost_sup T H (fun Q ↦ c * Q.card) hc hd).mono
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left c hT.sum_card_le_active
  have hsupp : (T.sup H).support ⊆ (A : Set V) := by
    rintro x ⟨y, hxy⟩
    rw [Finset.sup_eq_iSup] at hxy
    obtain ⟨Q, hQ⟩ := iSup_adj.mp hxy
    obtain ⟨hQT, e⟩ := iSup_adj.mp hQ
    exact hT.contained Q hQT (hs Q hQT e.left_mem_support)
  have hU' (Q : Finset V) (hQ : Q ∈ T) : IsPackets (G \ T.sup H) Q (U Q) := by
    refine { hU Q hQ with separated := ?_ }
    intro B hB C hC hBC x hx y hy hxy
    exact (hU Q hQ).separated B hB C hC hBC x hx y hy
      (sdiff_le_sdiff_left (Finset.le_sup (f := H) hQ) hxy)
  obtain ⟨hpack, hsum⟩ := PacketGlue.refine_biUnion hT sdiff_le U hU'
  refine ⟨T.sup H, Finset.sup_le hHG, hcost, hsupp, T.biUnion U, hpack, ?_, ?_⟩
  · rw [hsum, Finset.mul_sum]
    exact Finset.sum_le_sum hcount
  · intro R hR
    obtain ⟨Q, hQ, hRQ⟩ := Finset.mem_biUnion.mp hR
    exact ⟨Q, hQ, (hU Q hQ).contained R hRQ, hsize Q hQ R hRQ⟩

/-- Glue subtype-local paid graphs and fine packets, with an arbitrary parent-dependent
size bound `u`. For a coarse cover `A.card ≤ rcoarse * ∑ Q ∈ T, Q.card`, the returned
sum inequality gives a cover with factor `rcoarse * r`. -/
theorem glue_packet_refinements [Fintype V] (hT : IsPackets G A T) (c r : ℕ)
    (u : Finset V → ℕ)
    (hlocal : ∀ Q ∈ T, ∃ H : SimpleGraph ↥Q, H ≤ G.induce (Q : Set V) ∧ CostLE H (c * Q.card) ∧
      ∃ U : Finset (Finset ↥Q), IsPackets (G.induce (Q : Set V) \ H) Finset.univ U ∧
        Q.card ≤ r * (∑ B ∈ U, B.card) ∧ ∀ B ∈ U, B.card ≤ u Q) :
    ∃ H : SimpleGraph V, H ≤ G ∧ CostLE H (c * A.card) ∧ H.support ⊆ (A : Set V) ∧
      ∃ S : Finset (Finset V), IsPackets (G \ H) A S ∧
        (∑ Q ∈ T, Q.card) ≤ r * (∑ R ∈ S, R.card) ∧
        ∀ R ∈ S, ∃ Q ∈ T, R ⊆ Q ∧ R.card ≤ u Q := by
  apply glue_ambient_packet_refinements hT c r u
  intro Q hQ
  obtain ⟨H, hHG, hc, U, hU, hcount, hsize⟩ := hlocal Q hQ
  obtain ⟨hle, hcost, hsupp⟩ := PacketGlue.spanningCoe_paid hHG hc
  refine ⟨H.spanningCoe, hle, hcost, hsupp, PacketGlue.ambientFamily Q U,
    PacketGlue.lift_packets hU, ?_, ?_⟩
  · simpa only [PacketGlue.sum_card_ambientFamily] using hcount
  · intro R hR
    obtain ⟨B, hB, rfl⟩ := PacketGlue.mem_ambientFamily.mp hR
    simpa only [Finset.card_map] using hsize B hB

end Erdos184
