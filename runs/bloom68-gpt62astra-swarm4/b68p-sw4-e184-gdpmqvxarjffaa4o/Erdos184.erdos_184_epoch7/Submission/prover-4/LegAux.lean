import Submission.LegCycle

/-!
# Accounting for the auxiliary edges of routed batches

A selected vertex cannot be internal to any route. If it is an endpoint, the
unique route there spends just one incident edge. Thus the endpoint counts in
a leg plan bound the accumulated load of any subfamily of completed batches.
Edge and interior budgets are kept separate: a route of length `d` has at most
`d` edges and at most `d - 1` internal vertices.
-/

open SimpleGraph Finset

namespace EG.Low.Batch

universe u v w
variable {V : Type u} {K : Type v} {ι : Type w} [DecidableEq V]
  {G : SimpleGraph V} {S L R : Finset V} {tag : V → K} {b : Batch V}

/-- Indices counted by the endpoint-load bound of `exists_legPlan`. -/
def endIndices (b : Batch V) (x : V) : Finset (Fin b.count) :=
  univ.filter fun i ↦ (b.leg i).a = x ∨ (b.leg i).c = x

@[simp] theorem mem_endIndices {x : V} {i : Fin b.count} :
    i ∈ b.endIndices x ↔ (b.leg i).a = x ∨ (b.leg i).c = x := by simp [endIndices]

private theorem foot_of_end {x : V} {i : Fin b.count} (hi : i ∈ b.endIndices x) :
    x ∈ (b.leg i).foot := by
  rcases mem_endIndices.mp hi with rfl | rfl <;> simp [Leg.foot]

theorem Valid.endIndices_card_le_one (h : b.Valid G S L tag) (x : V) :
    (b.endIndices x).card ≤ 1 :=
  card_le_one_iff.mpr fun hi hj ↦ h.eq_of_mem_foot (foot_of_end hi) (foot_of_end hj)

omit [DecidableEq V] in
/-- Membership in a route's support, with the endpoint cases separated. -/
theorem Valid.route_support_cases (h : b.Valid G S L tag) (p : b.Routes G)
    (hR : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R)
    {i : Fin b.count} {x : V} (hx : x ∈ (p i).support) :
    x = (b.leg i).c ∨ x = (b.leg (b.next i)).a ∨ x ∈ R := by
  rcases (p i).mem_support_iff.mp hx with hx | hx
  · exact Or.inl hx
  · rw [← interior_append_end _ (h.c_ne_a i _), List.mem_append, List.mem_singleton] at hx
    exact Or.inr (hx.elim (fun hm ↦ Or.inr (hR i x hm)) Or.inl)

/-- With no direct endpoint-to-endpoint edge, one end of every routed edge is
in the reservoir and both ends are in `S ∪ R`. No length bound is needed. -/
theorem Valid.aux_edge_ends (h : b.Valid G S L tag) (p : b.Routes G)
    (hR : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R)
    (hdir : ∀ i, s((b.leg i).c, (b.leg (b.next i)).a) ∉ (p i).edges)
    {x y : V} (he : s(x,y) ∈ b.auxEdges p) :
    (x ∈ R ∧ y ∈ S ∪ R) ∨ (y ∈ R ∧ x ∈ S ∪ R) := by
  obtain ⟨i, hi⟩ := mem_auxEdges.mp he
  have ends {z : V} (hz : z ∈ (p i).support) := h.route_support_cases p hR hz
  have both {z : V} (hz : z ∈ (p i).support) : z ∈ S ∪ R := by
    rcases ends hz with rfl | rfl | hz
    · exact mem_union_left _ (h.1 i).2.2.1
    · exact mem_union_left _ (h.1 _).1
    · exact mem_union_right _ hz
  have hx := (p i).fst_mem_support_of_mem_edges hi
  have hy := (p i).snd_mem_support_of_mem_edges hi
  by_cases hxR : x ∈ R
  · exact Or.inl ⟨hxR, both hy⟩
  by_cases hyR : y ∈ R
  · exact Or.inr ⟨hyR, both hx⟩
  rcases (ends hx).imp_right (fun ho ↦ ho.resolve_right hxR) with rfl | rfl <;>
    rcases (ends hy).imp_right (fun ho ↦ ho.resolve_right hyR) with rfl | rfl
  · exact False.elim (((p i).adj_of_mem_edges hi).ne rfl)
  · exact False.elim (hdir i hi)
  · exact False.elim (hdir i (Sym2.eq_swap ▸ hi))
  · exact False.elim (((p i).adj_of_mem_edges hi).ne rfl)

/-- Witness version of `aux_edge_ends`, with the reservoir end first. -/
theorem Valid.exists_ends_of_mem_aux (h : b.Valid G S L tag) (p : b.Routes G)
    (hR : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R)
    (hdir : ∀ i, s((b.leg i).c, (b.leg (b.next i)).a) ∉ (p i).edges)
    {e : Sym2 V} (he : e ∈ b.auxEdges p) : ∃ x ∈ R, ∃ y ∈ S ∪ R, e = s(x,y) := by
  induction e using Sym2.ind with | _ x y
  rcases h.aux_edge_ends p hR hdir he with ⟨hr, hu⟩ | ⟨hr, hu⟩
  · exact ⟨x, hr, y, hu, rfl⟩
  · exact ⟨y, hr, x, hu, Sym2.eq_swap⟩

omit [DecidableEq V] in
private theorem Valid.end_of_support (h : b.Valid G S L tag) (hSR : Disjoint S R)
    (p : b.Routes G) (hR : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R)
    {i : Fin b.count} {x : V} (hx : x ∈ S) (hm : x ∈ (p i).support) :
    x = (b.leg i).c ∨ x = (b.leg (b.next i)).a :=
  (h.route_support_cases p hR hm).imp_right fun ho ↦ ho.resolve_right (Finset.disjoint_left.mp hSR hx)

/-- A selected vertex on an auxiliary edge must be a recorded leg endpoint. -/
theorem Valid.end_of_mem_aux (h : b.Valid G S L tag) (hSR : Disjoint S R)
    (p : b.Routes G) (hR : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R)
    {x : V} (hx : x ∈ S) {e : Sym2 V} (he : e ∈ b.auxEdges p) (hxe : x ∈ e) :
    ∃ i, (b.leg i).a = x ∨ (b.leg i).c = x := by
  obtain ⟨i, hi⟩ := mem_auxEdges.mp he
  rcases h.end_of_support hSR p hR hx (Walk.mem_support_of_mem_edges hi hxe) with hh | hh
  · exact ⟨i, Or.inr hh.symm⟩
  · exact ⟨b.next i, Or.inl hh.symm⟩

omit [DecidableEq V] in
private theorem Valid.eq_route_index (h : b.Valid G S L tag) {i j : Fin b.count} {x : V}
    (hi : x = (b.leg i).c ∨ x = (b.leg (b.next i)).a)
    (hj : x = (b.leg j).c ∨ x = (b.leg (b.next j)).a) : i = j := by
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact h.eq_of_mem_foot (x := x) (by simp [hi, Leg.foot]) (by simp [hj, Leg.foot])
  · exact False.elim (h.c_ne_a i _ (hi.symm.trans hj))
  · exact False.elim (h.c_ne_a j _ (hj.symm.trans hi))
  · exact b.next_injective (h.eq_of_mem_foot (x := x)
      (by simp [hi, Leg.foot]) (by simp [hj, Leg.foot]))

/-- A selected vertex has at most one auxiliary neighbor: the second or
penultimate vertex of its unique incident route. -/
theorem Valid.eq_of_aux_neighbors (h : b.Valid G S L tag) (hSR : Disjoint S R)
    (p : b.Routes G) (hp : ∀ i, (p i).IsPath)
    (hR : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R) {x y z : V} (hx : x ∈ S)
    (hy : s(x,y) ∈ b.auxEdges p) (hz : s(x,z) ∈ b.auxEdges p) : y = z := by
  obtain ⟨i, hi⟩ := mem_auxEdges.mp hy
  obtain ⟨j, hj⟩ := mem_auxEdges.mp hz
  have ei := h.end_of_support hSR p hR hx ((p i).fst_mem_support_of_mem_edges hi)
  have ej := h.end_of_support hSR p hR hx ((p j).fst_mem_support_of_mem_edges hj)
  obtain rfl := h.eq_route_index ei ej
  rcases ei with rfl | rfl
  · exact ((hp i).eq_snd_of_mem_edges hi).trans ((hp i).eq_snd_of_mem_edges hj).symm
  · exact ((hp i).eq_penultimate_of_mem_edges hi).trans ((hp i).eq_penultimate_of_mem_edges hj).symm

theorem Valid.aux_incidence_le_one (h : b.Valid G S L tag) (hSR : Disjoint S R)
    (p : b.Routes G) (hp : ∀ i, (p i).IsPath)
    (hR : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R) {x : V} (hx : x ∈ S) :
    ((b.auxEdges p).filter (fun e ↦ x ∈ e)).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro e f he hf
  obtain ⟨he, hxe⟩ := mem_filter.mp he
  obtain ⟨hf, hxf⟩ := mem_filter.mp hf
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxf
  rw [h.eq_of_aux_neighbors hSR p hp hR hx he hf]

/-- The count billed to the leg plan is exact at every selected vertex. -/
theorem Valid.aux_incidence_eq (h : b.Valid G S L tag) (hSR : Disjoint S R)
    (p : b.Routes G) (hp : ∀ i, (p i).IsPath)
    (hR : ∀ i x, x ∈ (p i).support.tail.dropLast → x ∈ R) {x : V} (hx : x ∈ S) :
    ((b.auxEdges p).filter (fun e ↦ x ∈ e)).card = (b.endIndices x).card := by
  let F := (b.auxEdges p).filter (fun e ↦ x ∈ e)
  have hf : F.card ≤ 1 := h.aux_incidence_le_one hSR p hp hR hx
  have hi := h.endIndices_card_le_one x
  have hn : F.Nonempty ↔ (b.endIndices x).Nonempty := by
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨he, hxe⟩ := mem_filter.mp he
      obtain ⟨i, hi⟩ := h.end_of_mem_aux hSR p hR hx he hxe
      exact ⟨i, mem_endIndices.mpr hi⟩
    · rintro ⟨i, hi⟩
      have hnil (t) : ¬ (p t).Nil := Walk.not_nil_of_ne (h.c_ne_a t _)
      rcases mem_endIndices.mp hi with rfl | rfl
      · obtain ⟨j, rfl⟩ := b.next_surjective i
        exact ⟨_, mem_filter.mpr ⟨mem_auxEdges.mpr ⟨j, (p j).mk_penultimate_end_mem_edges (hnil j)⟩,
          Sym2.mem_mk_right ..⟩⟩
      · exact ⟨_, mem_filter.mpr ⟨mem_auxEdges.mpr ⟨i, (p i).mk_start_snd_mem_edges (hnil i)⟩,
          Sym2.mem_mk_left ..⟩⟩
  rw [← card_pos, ← card_pos] at hn
  change F.card = _
  omega

/-- Actual budget, permitting unequal route lengths. -/
theorem auxEdges_card_le_sum (p : b.Routes G) :
    (b.auxEdges p).card ≤ ∑ i, (p i).length := by
  refine card_biUnion_le.trans (sum_le_sum fun i _ ↦ ?_)
  exact (List.toFinset_card_le _).trans_eq (p i).length_edges

/-- Uniform edge budget; set the bound to `D + 2` if that is the available
route-length bound. -/
theorem auxEdges_card_le (p : b.Routes G) {D : ℕ} (hD : ∀ i, (p i).length ≤ D) :
    (b.auxEdges p).card ≤ b.count * D := by
  simpa using (auxEdges_card_le_sum p).trans (sum_le_sum fun i _ ↦ hD i)

/-- Number of internal vertices to forbid on subsequent routes of this batch. -/
theorem interiors_card_le (p : b.Routes G) {D : ℕ} (hD : ∀ i, (p i).length ≤ D + 1) :
    (univ.biUnion fun i ↦ (p i).support.tail.dropLast.toFinset).card ≤ b.count * D := by
  refine (card_biUnion_le_card_mul _ _ D fun i _ ↦ ?_).trans_eq (by simp)
  refine (List.toFinset_card_le _).trans ?_
  simp only [List.length_dropLast, List.length_tail, Walk.length_support]
  have := hD i
  omega

section Accumulation
variable (T : Finset ι) (bs : ι → Batch V) (p : ∀ t, (bs t).Routes G)

/-- Cardinality budget after adding any finite subfamily to an initial pool. -/
theorem card_accum_aux_le (U : Finset (Sym2 V)) {D : ℕ}
    (hD : ∀ t ∈ T, ∀ i, (p t i).length ≤ D) :
    (U ∪ T.biUnion (fun t ↦ (bs t).auxEdges (p t))).card ≤
      U.card + (∑ t ∈ T, (bs t).count) * D := by
  rw [sum_mul]
  exact (card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le.trans
    (sum_le_sum fun t ht ↦ auxEdges_card_le _ (hD t ht))) _)

/-- Accumulated selected-vertex incidence. No disjointness *between* batches
is assumed: taking a union can only decrease their total cost. -/
theorem incidence_accum_aux_le (U : Finset (Sym2 V)) (h : ∀ t ∈ T, (bs t).Valid G S L tag)
    (hSR : Disjoint S R) (hp : ∀ t ∈ T, ∀ i, (p t i).IsPath)
    (hR : ∀ t ∈ T, ∀ i x, x ∈ (p t i).support.tail.dropLast → x ∈ R) {x : V} (hx : x ∈ S) :
    ((U ∪ T.biUnion (fun t ↦ (bs t).auxEdges (p t))).filter (fun e ↦ x ∈ e)).card ≤
      (U.filter (fun e ↦ x ∈ e)).card + ∑ t ∈ T, ((bs t).endIndices x).card := by
  rw [filter_union, filter_biUnion]
  exact (card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le.trans
    (sum_le_sum fun t ht ↦ ((h t ht).aux_incidence_eq hSR _ (hp t ht) (hR t ht) hx).le)) _)

/-- Restricting neighbor counts to an arbitrary test set cannot cost more
than the billed incidences. In particular `A` can be the routing reservoir. -/
theorem neighbors_accum_aux_le (A : Finset V) (U : Finset (Sym2 V))
    (h : ∀ t ∈ T, (bs t).Valid G S L tag) (hSR : Disjoint S R)
    (hp : ∀ t ∈ T, ∀ i, (p t i).IsPath)
    (hR : ∀ t ∈ T, ∀ i x, x ∈ (p t i).support.tail.dropLast → x ∈ R) {x : V} (hx : x ∈ S) :
    (A.filter (fun y ↦ s(x,y) ∈ U ∪ T.biUnion (fun t ↦ (bs t).auxEdges (p t)))).card ≤
      (A.filter (fun y ↦ s(x,y) ∈ U)).card + ∑ t ∈ T, ((bs t).endIndices x).card := by
  let E := T.biUnion (fun t ↦ (bs t).auxEdges (p t))
  have he : (E.filter (fun e ↦ x ∈ e)).card ≤ ∑ t ∈ T, ((bs t).endIndices x).card := by
    simpa only [empty_union, filter_empty, card_empty, zero_add] using
      incidence_accum_aux_le T bs p ∅ h hSR hp hR hx
  have hn : (A.filter (fun y ↦ s(x,y) ∈ E)).card ≤ (E.filter (fun e ↦ x ∈ e)).card :=
    card_le_card_of_injOn (Sym2.mkEmbedding x) (fun y hy ↦
      mem_filter.mpr ⟨(mem_filter.mp hy).2, Sym2.mem_mk_left ..⟩) (Sym2.mkEmbedding x).injective.injOn
  change (A.filter (fun y ↦ s(x,y) ∈ U ∪ E)).card ≤ _
  simp_rw [mem_union, filter_or]
  exact (card_union_le ..).trans (Nat.add_le_add_left (hn.trans he) _)

end Accumulation
end EG.Low.Batch
