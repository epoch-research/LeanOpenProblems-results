import Submission.PathOn

/-! A short-path partition. First peel off paths of exactly length `L` until
none remains; then the linear path partition of the residue is already short.
The full-length pieces charge their cost to disjoint sets of `L` edges. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG.Twins
variable {V : Type*} {G : SimpleGraph V}

abbrev Separated (P : Finset (PathPiece G)) := (P : Set (PathPiece G)).PairwiseDisjoint PathE

open Classical in
lemma card_pathE (p : PathPiece G) : (PathE p).card = p.walk.length :=
  (List.toFinset_card_of_nodup p.isPath.edges_nodup).trans p.walk.length_edges

open Classical in
lemma pathE_sub {p q : PathPiece G} (h : p.walk.IsSubwalk q.walk) : PathE p ⊆ PathE q :=
  fun _ he => List.mem_toFinset.mpr (h.edges_subset (List.mem_toFinset.mp he))

open Classical in
lemma incident {p : PathPiece G} (hne : p.src ≠ p.dst) {v : V} (hv : v ∈ p.walk.support) :
    ∃ e ∈ PathE p, v ∈ e := by
  obtain ⟨e, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (fun h => hne (p.isPath.nil_iff_eq.mp h))).mp hv
  exact ⟨e, List.mem_toFinset.mpr he, hve⟩

open Classical in
lemma short_partition [Fintype V] (L : ℕ) (hL : 0 < L) (E : ES V)
    (he : ∀ e ∈ E, e ∈ G.edgeSet) :
    ∃ P : Finset (PathPiece G), Separated P ∧ P.biUnion PathE = E ∧
      (∀ p ∈ P, p.walk.length ≤ L) ∧ P.card * L ≤ 2 * Fintype.card V * L + E.card := by
  induction E using Finset.strongInductionOn with | _ E ih =>
  by_cases hex : ∃ p : PathPiece G, PathE p ⊆ E ∧ p.walk.length = L
  · obtain ⟨p, hp, hlen⟩ := hex
    have hc : (PathE p).card = L := (card_pathE p).trans hlen
    have hcount := card_sdiff_add_card_eq_card hp
    have hsmall : E \ PathE p ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,
      fun h => by have := congrArg card h; omega⟩
    obtain ⟨P, hd, hu, hshort, hcost⟩ := ih _ hsmall fun e h => he e (sdiff_subset h)
    have hsep : Disjoint (PathE p) (P.biUnion PathE) := hu ▸ disjoint_sdiff
    refine ⟨insert p P, ?_, ?_, ?_, ?_⟩
    · rw [Separated, coe_insert]
      exact hd.insert (fun j hj _ => hsep.mono_right (subset_biUnion_of_mem PathE hj))
    · rw [biUnion_insert, hu, union_comm, sdiff_union_of_subset hp]
    · intro q hq
      obtain rfl | h := mem_insert.mp hq
      · exact hlen.le
      · exact hshort q h
    · calc
        _ ≤ (P.card + 1) * L := Nat.mul_le_mul_right _ (card_insert_le ..)
        _ = P.card * L + L := Nat.succ_mul ..
        _ ≤ _ := by omega
  · obtain ⟨P, _, hd, hu, _, hcard⟩ := paths_on G univ E he (by simp)
    refine ⟨P, ?_, hu, ?_, ?_⟩
    · intro p hp q hq hpq
      exact disjoint_left.mpr fun _ h h' => Set.disjoint_left.mp (hd hp hq hpq)
        (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
    · intro p hp
      by_contra! h
      let q : PathPiece G := ⟨_, _, p.walk.take L, p.isPath.take L⟩
      have hsub : PathE q ⊆ PathE p := pathE_sub (p.walk.isSubwalk_take L)
      exact hex ⟨q, hsub.trans (hu ▸ subset_biUnion_of_mem PathE hp),
        (p.walk.take_length L).trans (min_eq_left h.le)⟩
    · rw [card_univ] at hcard
      exact (Nat.mul_le_mul_right L hcard).trans (Nat.le_add_right ..)

end EG.Twins
