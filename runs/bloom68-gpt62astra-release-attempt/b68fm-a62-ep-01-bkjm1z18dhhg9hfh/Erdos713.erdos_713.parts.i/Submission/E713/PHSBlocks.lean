import Submission.E713.PrismUpperDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Partition the vertices into short intervals. If `U` covers all missed
edges, the `L` subgraphs induced on `U` together with each successive interval
cover those edges. This only uses extremal numbers at the smaller orders. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PHS

theorem cover_bound {n k L : ℕ} (hk : 0 < k) (hn : n ≤ L*k)
    {G H : SimpleGraph (Fin n)} (hG : J.Free G) {U : Finset (Fin n)} (hU : U.card ≤ k)
    (meet : ∀ ⦃x y⦄, G.Adj x y → ¬H.Adj x y → x ∈ U ∨ y ∈ U)
    {B : ℝ} (bound : ∀ m ≤ 2*k, (extremalNumber m J : ℝ) ≤ B) :
    (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + (L : ℝ)*B := by
  let block (j : ℕ) := univ.filter (fun v : Fin n ↦ v.val / k = j)
  have bsize (j : ℕ) : (block j).card ≤ k := by
    rw [← card_range k]
    apply card_le_card_of_injOn (fun v : Fin n ↦ v.val % k)
    · intro v _; exact mem_range.mpr (Nat.mod_lt _ hk)
    · intro x hx y hy he
      change x.val % k = y.val % k at he
      have dx : x.val / k = j := (mem_filter.mp hx).2
      have dy : y.val / k = j := (mem_filter.mp hy).2
      exact Fin.ext <| calc
        x.val = k*(x.val/k) + x.val%k := (Nat.div_add_mod _ _).symm
        _ = k*(y.val/k) + y.val%k := by rw [dx, dy, he]
        _ = y.val := Nat.div_add_mod _ _
  have slot (x : Fin n) : x.val/k ∈ range L ∧ x ∈ block (x.val/k) :=
    ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).mpr (x.isLt.trans_le hn)),
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let S j := U ∪ block j
  let F j := G.edgeFinset ∩ (S j).sym2
  have cover : G.edgeFinset ⊆ H.edgeFinset ∪ (range L).biUnion F := by
    intro e he
    obtain ⟨x,y⟩ := e
    have adj : G.Adj x y := mem_edgeFinset.mp he
    by_cases h : H.Adj x y
    · exact mem_union_left _ (mem_edgeFinset.mpr h)
    apply mem_union_right
    rcases meet adj h with hx | hy
    · exact mem_biUnion.mpr ⟨_, (slot y).1, mem_inter.mpr ⟨he, mk_mem_sym2_iff.mpr
        ⟨mem_union_left _ hx, mem_union_right _ (slot y).2⟩⟩⟩
    · exact mem_biUnion.mpr ⟨_, (slot x).1, mem_inter.mpr ⟨he, mk_mem_sym2_iff.mpr
        ⟨mem_union_right _ (slot x).2, mem_union_left _ hy⟩⟩⟩
  have small (j : ℕ) : ((F j).card : ℝ) ≤ B := by
    have free : J.Free (G.induce (S j : Set (Fin n))) :=
      fun h ↦ hG (h.trans ⟨Copy.induce G _⟩)
    have hc := card_edgeFinset_le_extremalNumber free
    have hs : (S j).card ≤ 2*k :=
      (card_union_le ..).trans (by have := bsize j; omega)
    apply le_trans _ (bound _ hs)
    dsimp only [F]
    rw [← filter_edgeFinset_toFinset_subset, card_filter_edgeFinset_toFinset_subset]
    exact_mod_cast (show (G.induce (S j : Set (Fin n))).edgeFinset.card ≤ _ from
      (by simpa using hc : _ ≤ extremalNumber (S j).card J))
  have total : G.edgeFinset.card ≤ H.edgeFinset.card + ∑ j ∈ range L, (F j).card :=
    (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))
  calc
    (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + ∑ j ∈ range L, ((F j).card : ℝ) := by
      exact_mod_cast total
    _ ≤ H.edgeFinset.card + ∑ _j ∈ range L, B := by
      exact add_le_add_right (sum_le_sum fun j _ ↦ small j) _
    _ = _ := by simp

end Erdos713Partial.Prism.PHS
