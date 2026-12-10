import Submission.Statements
import Submission.ClosingRouting

/-! # Closing boundary cherries and internal matching packets

Both estimates use `Closing.close_packets`. The cherry pairing is the one used by
`oddLabel`: outside vertices can have arbitrarily many neighbors, but at most one
of their incidences is omitted, and it is exactly the labelled odd incidence. -/

namespace EG
open Finset

namespace Closing
open Packets

/-- The two packet counts have the same coarse bound. The division term costs
at most one cluster size since the capacity is at least the endpoint load. -/
private theorem five_sizes {A H : Vert} {D B t m : ℕ} {a : ℝ}
    (budget : ClusterBudget A H a D B) (ht : t ≤ (A \ H).card * D)
    (hm : m ≤ 2 * D + (A \ H).card / 2 + 1 + t / B) : m ≤ 5 * A.card := by
  have hs : (A \ H).card ≤ A.card := card_le_card sdiff_subset
  have div : t / B ≤ A.card := Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm]; exact ht.trans (Nat.mul_le_mul hs budget.degB))
  have pos : 0 < A.card := by
    by_contra! hz
    have h := budget.power
    simp [show A.card = 0 by omega] at h
    norm_num at h
  have := budget.degS
  omega

private noncomputable def edgeLink (e : Sym2 ℕ) : Link := ⟨e.out.1, e.out.2, none⟩

private theorem edge_eq (e : Sym2 ℕ) : s((edgeLink e).left, (edgeLink e).right) = e := e.out_eq

private theorem edge_edges (e : Sym2 ℕ) : (edgeLink e).edges = {e} := congrArg singleton (edge_eq e)

/-- At a fixed endpoint, recovering the other endpoint identifies the fiber
of undirected edges with the image of the ordinary neighborhood. -/
private theorem incident_image {L : Vert} {E : Edges} (hOn : On L E) (x : ℕ) :
    (E.filter fun e => x ∈ e) = (nb E L x).image (fun y => s(x,y)) := by
  ext e
  simp only [nb, mem_filter, mem_image]
  constructor
  · rintro ⟨he, hx⟩
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
    exact ⟨y, ⟨(hOn _ he).2 y (Sym2.mem_mk_right ..), he⟩, rfl⟩
  · rintro ⟨y, ⟨_, he⟩, rfl⟩
    exact ⟨he, Sym2.mem_mk_left ..⟩

private def cherryLink (c : Cherry ℕ) : Link := ⟨c.left, c.right, some c.center⟩

private theorem cherry_foot (c : Cherry ℕ) :
    (cherryLink c).foot = cherryFootprint Cherry.left Cherry.center Cherry.right c := by
  ext x; simp [Link.foot, cherryLink, cherryFootprint, or_comm]

private theorem cherry_sides {O L : Vert} {E : Edges} {q : ∀ b, NeighborPairing (nb E L b)}
    {c : Cherry ℕ} (hc : c ∈ pairedCherries O q) {e : Sym2 ℕ} (he : e ∈ c.edges) :
    ∃ b ∈ O, ∃ x ∈ L, e = s(b,x) := by
  obtain ⟨hl, hb, hr, _⟩ := pairedCherries_spec O q hc
  rcases mem_insert.mp he with h | h
  · exact ⟨_, hb, _, (mem_filter.mp hl).1, h⟩
  · exact ⟨_, hb, _, (mem_filter.mp hr).1, mem_singleton.mp h⟩

/-- The orientation of a cut edge is forced by disjointness of its two sides.
The `min'` chosen by `oddLabel` is the unique unpaired neighbor when there is one. -/
private theorem mem_odd_star {E : Edges} {O L : Vert} (hd : Disjoint O L)
    {b x : ℕ} (hb : b ∈ O) (hx : x ∈ L) :
    s(b,x) ∈ starEdges (oddCenters E O L) (oddLabel E L) ↔ x ∈ (pair_neighbors E L b).single := by
  classical
  have label {z} (hn : (singlesAt E L z).Nonempty) : oddLabel E L z ∈ (pair_neighbors E L z).single := by
    rw [oddLabel, dif_pos hn]
    exact min'_mem _ _
  constructor
  · intro he
    obtain ⟨z, hz, he⟩ := mem_image.mp he
    obtain ⟨hzO, hn⟩ := mem_filter.mp hz
    rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨rfl,_⟩
    · exact h ▸ label hn
    · exact (Finset.disjoint_left.mp hd hzO hx).elim
  · intro h
    have hn : (singlesAt E L b).Nonempty := ⟨x,h⟩
    have heq := card_le_one_iff.mp (pair_neighbors E L b).single_le_one (label hn) h
    exact mem_image.mpr ⟨b, mem_filter.mpr ⟨hb,hn⟩, by rw [heq]⟩

/-- Counting representations gives both the precise boundary remainder and
edge disjointness, even for cherries lying in different packets. -/
private theorem paired_cut {E : Edges} {O L : Vert} (hd : Disjoint O L) :
    let q := pair_neighbors E L
    let I := pairedCherries O q
    I.biUnion Cherry.edges = boundary E O L \ starEdges (oddCenters E O L) (oddLabel E L) ∧
      (I : Set (Cherry ℕ)).PairwiseDisjoint Cherry.edges := by
  classical
  intro q I
  let hits (b x : ℕ) := I.filter (fun c => s(b,x) ∈ c.edges)
  have count {b x} (hb : b ∈ O) (hx : x ∈ L) : (hits b x).card + (if x ∈ (q b).single then 1 else 0) =
      (if s(b,x) ∈ E then 1 else 0) := cut_edge_representations q hd.symm hb hx
  have represented {b x} (hb : b ∈ O) (hx : x ∈ L) : s(b,x) ∈ I.biUnion Cherry.edges ↔
      s(b,x) ∈ E ∧ x ∉ (q b).single := by
    have pos : s(b,x) ∈ I.biUnion Cherry.edges ↔ 0 < (hits b x).card := by
      simp [hits, card_pos, Finset.Nonempty]
    rw [pos]
    have h := count hb hx
    split_ifs at h <;> simp_all
  constructor
  · ext e
    constructor
    · intro he
      obtain ⟨c, hc, hc'⟩ := mem_biUnion.mp he
      obtain ⟨b, hb, x, hx, rfl⟩ := cherry_sides hc hc'
      obtain ⟨hE, hs⟩ := (represented hb hx).mp he
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_image.mpr ⟨(b,x), mem_product.mpr ⟨hb,hx⟩, rfl⟩,hE⟩,
        fun h => hs ((mem_odd_star hd hb hx).mp h)⟩
    · intro he
      obtain ⟨hbd, hn⟩ := mem_sdiff.mp he
      obtain ⟨hs,hE⟩ := mem_inter.mp hbd
      obtain ⟨⟨b,x⟩, hbx, rfl⟩ := mem_image.mp hs
      obtain ⟨hb,hx⟩ := mem_product.mp hbx
      exact (represented hb hx).mpr ⟨hE, fun h => hn ((mem_odd_star hd hb hx).mpr h)⟩
  · intro c hc d hd' hne
    apply Finset.disjoint_left.mpr
    intro e hce hde
    obtain ⟨b, hb, x, hx, rfl⟩ := cherry_sides hc hce
    have h := count hb hx
    have once : (hits b x).card ≤ 1 := by split_ifs at h <;> omega
    exact hne (card_le_one_iff.mp once (mem_filter.mpr ⟨hc,hce⟩) (mem_filter.mpr ⟨hd',hde⟩))

end Closing

open Closing Packets

/-- Close the internal edge packets, orienting each edge only to prescribe its
position in the cyclic traversal. -/
theorem matching_proved : MatchingLemma := by
  classical
  intro A H E J D B a budget dense hOn fresh deg
  let L := A \ H
  have ends (e) (he : e ∈ E) : (edgeLink e).left ∈ L ∧ (edgeLink e).right ∈ L ∧
      (edgeLink e).left ≠ (edgeLink e).right := by
    obtain ⟨hnd, hv⟩ := hOn e he
    refine ⟨hv _ (Sym2.out_fst_mem e), hv _ (Sym2.out_snd_mem e), fun h => hnd ?_⟩
    rw [← edge_eq e]
    exact Sym2.mk_isDiag_iff.mpr h
  have load (x) : endLoad E (fun e => (edgeLink e).left) (fun e => (edgeLink e).right) x ≤ D := by
    have sub : (E.filter fun e => (edgeLink e).left = x ∨ (edgeLink e).right = x) ⊆ E.filter (fun e => x ∈ e) := by
      apply monotone_filter_right
      intro e _ h
      exact h.elim (fun h => h ▸ Sym2.out_fst_mem e) (fun h => h ▸ Sym2.out_snd_mem e)
    apply (card_le_card sub).trans
    by_cases hx : x ∈ L
    · rw [incident_image hOn]; exact card_image_le.trans (deg x hx)
    · have hz : (E.filter fun e => x ∈ e) = ∅ := eq_empty_iff_forall_notMem.mpr
        fun e he => hx ((hOn e (mem_filter.mp he).1).2 x (mem_filter.mp he).2)
      simp [hz]
  obtain ⟨P, pack, count⟩ := indexed_edge_packets E (fun e => (edgeLink e).left)
    (fun e => (edgeLink e).right) budget.posB load
  have cap : IsPacketting P (fun e => (edgeLink e).foot) B := by simpa [Link.foot, edgeLink] using pack
  have old : (E : Set (Sym2 ℕ)).PairwiseDisjoint (fun e => (edgeLink e).edges) := by
    intro i _ j _ ne
    simp [edge_edges, ne]
  obtain ⟨U, hu, hcost⟩ := close_packets budget dense edgeLink P cap ends (by simp [edgeLink])
    (fun x _ => load x) old (fun e he => (edge_edges e).symm ▸ fresh.mono_left (singleton_subset_iff.mpr he))
  have allEdges : E.biUnion (fun e => (edgeLink e).edges) = E := by ext; simp [edge_edges]
  rw [allEdges] at hcost
  exact ⟨U, hu, hcost.trans (five_sizes budget (card_links_le edgeLink (fun i hi => (ends i hi).1)
    (fun x _ => load x)) (by omega))⟩

/-- Close the paired boundary incidences, leaving just the labelled odd star. -/
theorem cherry_proved : CherryLemma := by
  classical
  intro A H O E J D B a budget dense hdis deg
  let L := A \ H
  let q := pair_neighbors E L
  let I := pairedCherries O q
  have ends (c) (hc : c ∈ I) : (cherryLink c).left ∈ L ∧ (cherryLink c).right ∈ L ∧
      (cherryLink c).left ≠ (cherryLink c).right := by
    obtain ⟨hl, _, hr, hd⟩ := pairedCherries_spec O q hc
    exact ⟨(mem_filter.mp hl).1, (mem_filter.mp hr).1, hd⟩
  have outside (c) (hc : c ∈ I) (x) (hx : x ∈ (cherryLink c).center.toList) : x ∉ L := by
    obtain rfl : x = c.center := by simpa [cherryLink] using hx
    exact Finset.disjoint_left.mp hdis ((mem_pairedCherries O q).mp hc).1
  have load (x) (hx : x ∈ L) : endLoad I (fun c => (cherryLink c).left) (fun c => (cherryLink c).right) x ≤ D := by
    exact (Nat.le_add_right _ _).trans ((cut_endLoad (C := O) q hx).le.trans (deg x hx))
  obtain ⟨P, pack, count⟩ := cluster_packets q budget.posB hdis.symm deg
  have cap : IsPacketting P (fun c => (cherryLink c).foot) B := by simpa only [cherry_foot] using pack
  obtain ⟨total, uniqueEdges⟩ := paired_cut (E := E) hdis
  have fresh (c) (hc : c ∈ I) : Disjoint (cherryLink c).edges (inside J L) := by
    apply Finset.disjoint_left.mpr
    intro e he hj
    obtain ⟨b, hb, x, _, rfl⟩ := cherry_sides hc he
    exact Finset.disjoint_left.mp hdis hb ((mem_filter.mp hj).2 b (Sym2.mem_mk_left ..))
  obtain ⟨U, hu, hcost⟩ := close_packets budget dense cherryLink P cap ends outside load uniqueEdges fresh
  change cost (I.biUnion Cherry.edges ∪ U) ≤ _ at hcost
  rw [total] at hcost
  exact ⟨U, hu, hcost.trans (five_sizes budget (card_links_le cherryLink (fun c hc => (ends c hc).1) load) count)⟩

end EG
