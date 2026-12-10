import Submission.DenseDef
import Submission.VisitDef

/-! # From colored links to unordered bridge supplies

Choose a single orientation of each unordered cluster pair. For a given half, retain
its same-half, different-index links and forget the orientation. For the incidence
bound, orient each incident edge *away from the vertex being counted* instead.
-/

namespace Erdos184

open SimpleGraph Finset

variable {V K : Type*}

/-- The predicate counted for authenticating links by the coloring estimates. -/
abbrev MonoLinkColor (col : V → Cell) (h : Bool) (p : V × V) : Prop :=
  (col p.1).1 = h ∧ col p.1 = col p.2

/-- The predicate counted for usable bridges by the coloring estimates. -/
abbrev BridgeLinkColor (col : V → Cell) (h : Bool) (p : V × V) : Prop :=
  (col p.1).1 = h ∧ (col p.2).1 = h ∧ (col p.1).2 ≠ (col p.2).2

open scoped Classical in
private noncomputable def clusterEnds [Fintype K] : Sym2 K → K × K :=
  letI : LinearOrder K := (Fintype.equivFin K).linearOrder
  Sym2.lift ⟨fun i j ↦ (min i j, max i j), fun i j ↦ Prod.ext (min_comm i j) (max_comm i j)⟩

private theorem clusterEnds_spec [Fintype K] (k : Sym2 K) :
    s((clusterEnds k).1, (clusterEnds k).2) = k := by
  classical
  let : LinearOrder K := (Fintype.equivFin K).linearOrder
  induction k using Sym2.ind with
  | _ i j =>
    change s(min i j, max i j) = s(i, j)
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact Sym2.eq_swap

open scoped Classical in
/-- Bridge supplies by half and unordered cluster pair, using one fixed order on `K`. -/
noncomputable def coloredSupply [Fintype K] (link : K → K → Finset (V × V))
    (col : V → Cell) (h : Bool) (k : Sym2 K) : Finset (Sym2 V) :=
  ((link (clusterEnds k).1 (clusterEnds k).2).filter (BridgeLinkColor col h)).image Sym2.mk.uncurry

variable [Fintype V] [Fintype K] {G : SimpleGraph V} {cl : V → K}
    {s L M T : ℕ} {link : K → K → Finset (V × V)} {col : V → Cell}

private theorem coloredSupply_witness (ap : ClusterApprox G cl s L M T link)
    {h : Bool} {k : Sym2 K} {e : Sym2 V} (he : e ∈ coloredSupply link col h k) :
    ∃ x y, e = s(x, y) ∧ (x, y) ∈ link (cl x) (cl y) ∧ Sym2.map cl e = k ∧
      BridgeLinkColor col h (x, y) := by
  classical
  obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp he
  obtain ⟨hl, hc⟩ := mem_filter.mp hp
  obtain ⟨hx, hy, _, _⟩ := ap.supplyValid _ _ (x, y) hl
  refine ⟨x, y, rfl, ?_, ?_, hc⟩
  · simpa only [← hx, ← hy] using hl
  · exact (congrArg₂ Sym2.mk hx hy).trans (clusterEnds_spec k)

/-- Every member has exactly the validity certificate required by bridge allocation. -/
theorem coloredSupply_valid (ap : ClusterApprox G cl s L M T link) (col : V → Cell)
    (h : Bool) (k : Sym2 K) (e : Sym2 V) (he : e ∈ coloredSupply link col h k) :
    ∃ x y, e = s(x, y) ∧ G.Adj x y ∧ Sym2.map cl e = k ∧
      (col x).1 = h ∧ (col y).1 = h ∧ (col x).2 ≠ (col y).2 := by
  obtain ⟨x, y, heq, hl, hk, hc⟩ := coloredSupply_witness ap he
  exact ⟨x, y, heq, (ap.supplyValid _ _ _ hl).2.2.1, hk, hc⟩

open scoped Classical in
/-- After orienting out of `v`, each possible destination cluster contributes at most
`L` incident edges, across both halves together. -/
theorem coloredSupply_incidence (ap : ClusterApprox G cl s L M T link) (col : V → Cell) (v : V) :
    ((allSupply (coloredSupply link col)).filter fun e ↦ v ∈ e).card ≤ Fintype.card K * L := by
  classical
  let outgoing (j : K) := ((link (cl v) j).filter fun p ↦ p.1 = v).image Sym2.mk.uncurry
  have sub : ((allSupply (coloredSupply link col)).filter fun e ↦ v ∈ e) ⊆ univ.biUnion outgoing := by
    intro e he
    obtain ⟨hall, hv⟩ := mem_filter.mp he
    simp only [allSupply, mem_biUnion, mem_univ, true_and] at hall
    obtain ⟨h, k, hk⟩ := hall
    obtain ⟨x, y, rfl, hl, _, _⟩ := coloredSupply_witness ap hk
    rcases Sym2.mem_iff.mp hv with hx | hy
    · subst x
      exact mem_biUnion.mpr ⟨cl y, mem_univ _, mem_image.mpr ⟨(v, y), mem_filter.mpr ⟨hl, rfl⟩, rfl⟩⟩
    · subst y
      exact mem_biUnion.mpr ⟨cl x, mem_univ _, mem_image.mpr
        ⟨(v, x), mem_filter.mpr ⟨(ap.symm _ _ _ _).mp hl, rfl⟩, Sym2.eq_swap⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun j _ ↦
    card_image_le.trans (ap.supL (cl v) j v))

omit [Fintype K] in
/-- On one ordered link, forgetting orientation cannot identify two distinct pairs:
the first and second vertices belong to different specified clusters. -/
private theorem linkEdge_injOn (ap : ClusterApprox G cl s L M T link) (i j : K) :
    Set.InjOn Sym2.mk.uncurry (link i j : Set (V × V)) := by
  intro p hp q hq he
  rcases Sym2.mk_eq_mk_iff.mp he with he | he
  · exact he
  · obtain ⟨hi, _, _, hij⟩ := ap.supplyValid i j p hp
    have hj := (ap.supplyValid i j q hq).2.1
    have hxy : p.1 = q.2 := congrArg Prod.fst he
    exact (hij (hi.symm.trans ((congrArg cl hxy).trans hj))).elim

private theorem coloredSupply_card (ap : ClusterApprox G cl s L M T link) (col : V → Cell)
    (h : Bool) (k : Sym2 K) : (coloredSupply link col h k).card =
      ((link (clusterEnds k).1 (clusterEnds k).2).filter (BridgeLinkColor col h)).card := by
  classical
  exact card_image_of_injOn ((linkEdge_injOn ap _ _).mono (filter_subset _ _))

omit [Fintype K] in
/-- On an all-links pair, each unordered authenticating edge has an oriented lift to
one of the counted same-cell links. Both endpoint colors come from the *same* walk. -/
private theorem requestEdges_le_monoLinks {n : ℕ} (F : MonoFamily G col n) (i j : K) (b : Bool)
    (hall : ∀ x y, cl x = i → cl y = j → G.Adj x y → (x, y) ∈ link i j) :
    (requestEdges F cl b s(i, j)).card ≤ ((link i j).filter (MonoLinkColor col b)).card := by
  classical
  apply card_le_card_of_surjOn Sym2.mk.uncurry
  intro e he
  obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
  obtain ⟨hadj, hk, r, hw, hb⟩ := mem_filter.mp he
  have hxy : G.Adj x y := G.mem_edgeSet.mp (mem_edgeFinset.mp hadj)
  have hx := F.mono r x ((F.p r).walk.fst_mem_support_of_mem_edges hw)
  have hy := F.mono r y ((F.p r).walk.snd_mem_support_of_mem_edges hw)
  rcases Sym2.eq_iff.mp hk with ⟨hxi, hyj⟩ | ⟨hxj, hyi⟩
  · exact ⟨(x, y), mem_filter.mpr ⟨hall x y hxi hyj hxy, (congrArg Prod.fst hx).trans hb,
      hx.trans hy.symm⟩, rfl⟩
  · exact ⟨(y, x), mem_filter.mpr ⟨hall y x hyi hxj hxy.symm, (congrArg Prod.fst hy).trans hb,
      hy.trans hx.symm⟩, Sym2.eq_swap⟩

/-- The supply itself is empty on the diagonal, regardless of intracluster requests. -/
theorem coloredSupply_empty_of_isDiag (ap : ClusterApprox G cl s L M T link) (col : V → Cell)
    (h : Bool) (k : Sym2 K) (hk : k.IsDiag) : coloredSupply link col h k = ∅ := by
  have heq : (clusterEnds k).1 = (clusterEnds k).2 := by
    apply Sym2.mk_isDiag_iff.mp
    rwa [clusterEnds_spec]
  simp only [coloredSupply, heq, ap.diag, filter_empty, image_empty]

/-- The smaller of path count and request-edge count fits on every non-loop key.
Rich pairs only need the path-count bound, even if the request edge is not in a link. -/
theorem coloredSupply_capacity {n : ℕ} (ap : ClusterApprox G cl s L M T link)
    (F : MonoFamily G col n)
    (hbalance : ∀ i j, i ≠ j → ∀ h, min n ((link i j).filter (MonoLinkColor col (!h))).card ≤
      ((link i j).filter (BridgeLinkColor col h)).card)
    (hrich : ∀ i j, i ≠ j → ∀ h, M ≤ (link i j).card → n ≤ ((link i j).filter (BridgeLinkColor col h)).card)
    (h : Bool) (k : Sym2 K) (hk : ¬ k.IsDiag) :
    min n (requestEdges F cl (!h) k).card ≤ (coloredSupply link col h k).card := by
  let i := (clusterEnds k).1
  let j := (clusterEnds k).2
  have hkey : s(i, j) = k := clusterEnds_spec k
  have hij : i ≠ j := fun e ↦ hk (hkey ▸ Sym2.mk_isDiag_iff.mpr e)
  rw [coloredSupply_card ap col h k]
  rcases ap.allOrRich i j hij with rich | hall
  · exact (min_le_left ..).trans (hrich i j hij h rich)
  · have hreq := requestEdges_le_monoLinks F i j (!h) hall
    rw [hkey] at hreq
    exact (min_le_min_left n hreq).trans (hbalance i j hij h)

open scoped Classical in
/-- Construct the supplies for allocating bridges. Capacity is needed only off the
diagonal (no jump of a cluster word can be a loop). The incidence bound counts the
union over *all* halves and cluster pairs, as needed for the subsequent visit loads. -/
theorem make_supplies (G : SimpleGraph V) (cl : V → K) (col : V → Cell) {n : ℕ}
    (F : MonoFamily G col n) (link : K → K → Finset (V × V)) {s L M T : ℕ}
    (ap : ClusterApprox G cl s L M T link)
    (hbalance : ∀ i j h, min n ((link i j).filter (MonoLinkColor col (!h))).card ≤
      ((link i j).filter (BridgeLinkColor col h)).card)
    (hrich : ∀ i j h, M ≤ (link i j).card → n ≤ ((link i j).filter (BridgeLinkColor col h)).card) :
    ∃ S : Bool → Sym2 K → Finset (Sym2 V),
      (∀ h k e, e ∈ S h k → ∃ x y, e = s(x, y) ∧ G.Adj x y ∧ Sym2.map cl e = k ∧
        (col x).1 = h ∧ (col y).1 = h ∧ (col x).2 ≠ (col y).2) ∧
      (∀ h (k : Sym2 K), ¬ k.IsDiag → min n (requestEdges F cl (!h) k).card ≤ (S h k).card) ∧
      ∀ v, ((allSupply S).filter fun e ↦ v ∈ e).card ≤ Fintype.card K * L :=
  ⟨coloredSupply link col, coloredSupply_valid ap col,
    coloredSupply_capacity ap F (fun i j _ ↦ hbalance i j) (fun i j _ ↦ hrich i j),
    coloredSupply_incidence ap col⟩

end Erdos184
