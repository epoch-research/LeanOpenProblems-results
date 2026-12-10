import Submission.Interfaces
import Submission.CircPartitionPosa

/-! # Edge partition for graphs of bounded circumference

Peel all edges incident to the reachable ends of a longest path. Its closed
neighbourhood bounds the order of the piece; only the ends themselves need to
be removed from the ambient set for the recursive call. -/
namespace EG184.CircSep

open Finset

private lemma ends_in_hull {E : ES} {S : Block} {e : Sym2 ℕ} (he : e ∈ E) (hm : Meets S e)
    {v : ℕ} (hv : v ∈ e) : v ∈ hull E S := by
  induction e using Sym2.ind with | _ x y =>
    obtain ⟨z, hz, hze⟩ := hm
    rcases Sym2.mem_iff.mp hze with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact mem_union_left _ hz
    · exact mem_hull_of_edge hz he
    · exact mem_hull_of_edge hz (Kernel.swap_mem.mp he)
    · exact mem_union_left _ hz

private theorem partition (E : ES) (A : Block) (L : ℕ) (hA : verts E ⊆ A) (hL : 2 ≤ L)
    (hc : ∀ C ⊆ E, Circ C → C.card ≤ L) :
    ∃ J : Finset ES, J.biUnion id = E ∧ (J : Set ES).PairwiseDisjoint id ∧
      (∀ F ∈ J, (verts F).card ≤ 3*L) ∧ (∑ F ∈ J, (verts F).card) ≤ 3*A.card := by
  classical
  by_cases hsmall : A.card ≤ 3*L
  · have hv := card_le_card hA
    refine ⟨{E}, by simp, by simp, ?_, ?_⟩
    · simpa using hv.trans hsmall
    · simpa using (show (verts E).card ≤ 3*A.card by omega)
  · obtain ⟨S, hne, hSA, hpart, hcost⟩ := separator E A L (card_pos.mp (by omega)) hA hL hc
    let R := E.filter (fun e => ¬ Meets S e)
    have hR : R ⊆ E := filter_subset ..
    have hRA : verts R ⊆ A \ S := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
      exact mem_sdiff.mpr ⟨hA (verts_mono hR hx), fun hxs => (mem_filter.mp he).2 ⟨x, hxs, hxe⟩⟩
    let P := E \ R
    have hP : verts P ⊆ hull E S := by
      intro x hx
      obtain ⟨e, he, hxe⟩ := mem_verts.mp hx
      obtain ⟨heE, heR⟩ := mem_sdiff.mp he
      apply ends_in_hull heE _ hxe
      by_contra hmiss
      exact heR (mem_filter.mpr ⟨heE, hmiss⟩)
    obtain ⟨J, hJ, hd, hparts, hsum⟩ := partition R (A \ S) L hRA hL
      (fun C hsub hC => hc C (hsub.trans hR) hC)
    have hdis (F : ES) (hF : F ∈ J) : Disjoint P F := by
      have hFR : F ⊆ R := hJ ▸ subset_biUnion_of_mem id hF
      exact disjoint_left.mpr fun e he heF => (mem_sdiff.mp he).2 (hFR heF)
    refine ⟨insert P J, ?_, ?_, ?_, ?_⟩
    · rw [biUnion_insert, hJ]; exact sdiff_union_of_subset hR
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hd, fun F hF _ => hdis F hF⟩
    · intro F hF
      rcases mem_insert.mp hF with rfl | hF
      · exact (card_le_card hP).trans hpart
      · exact hparts _ hF
    · have howned := (card_le_card hP).trans hcost
      have hsizes := card_sdiff_add_card_eq_card hSA
      by_cases hPJ : P ∈ J
      · rw [insert_eq_of_mem hPJ]; omega
      · rw [sum_insert hPJ]; omega
termination_by A.card
decreasing_by
  have := card_sdiff_add_card_eq_card hSA
  have := card_pos.mpr hne
  omega

end EG184.CircSep

namespace EG184

theorem circPartition : CircPartition := by
  intro E A L _ hA hL hc
  obtain ⟨J, hJ, hd, hparts, hsum⟩ := CircSep.partition E A L hA hL hc
  exact ⟨J, hJ, hd, fun F hF => (hparts F hF).trans (by omega), hsum.trans (by omega)⟩

end EG184
