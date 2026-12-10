import Mathlib

namespace Erdos184

open Finset SimpleGraph Submodule Module

/-- A binary column sum on `V` coordinates has a subrepresentation with at most `card V` columns. -/
theorem sparse_mod_two_sum {E V : Type*} [Fintype V]
    (s : Finset E) (b : E → V → ZMod 2) :
    ∃ t ⊆ s, t.card ≤ Fintype.card V ∧ (∑ x ∈ t, b x) = ∑ x ∈ s, b x := by
  classical
  let S := b '' (s : Set E)
  have ht : (∑ x ∈ s, b x) ∈ span (ZMod 2) S :=
    Submodule.sum_mem _ fun e he => Submodule.subset_span ⟨e,he,rfl⟩
  obtain ⟨c,hc,hcs,hs⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp ht
  choose g hg1 hg2 using (fun v : c.support => (hcs v.property : v.val ∈ b '' (s : Set E)))
  let f : c.support ↪ E := ⟨g, fun x y h => Subtype.ext (by rw [← hg2 x, h, hg2 y])⟩
  refine ⟨univ.map f, ?_, ?_, ?_⟩
  · intro e he; obtain ⟨u,hu,rfl⟩ := mem_map.mp he; exact hg1 u
  · simpa [finrank_pi] using hc.trans (Submodule.finrank_le (span (ZMod 2) S))
  · rw [sum_map]
    calc
      ∑ x : c.support, b (f x) = ∑ x : c.support, x.val := by
        exact sum_congr rfl (fun e _ => hg2 e)
      _ = ∑ v ∈ c.support, v := sum_coe_sort c.support id
      _ = c.sum (fun v z => z • v) := by
        apply sum_congr rfl
        intro v hv
        have hn : c v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have h1 : c v = 1 := by
          have : ∀ n : ZMod 2, n ≠ 0 → n = 1 := by decide
          exact this _ hn
        simp [h1]
      _ = _ := hs

set_option backward.isDefEq.respectTransparency false in
open scoped Classical in
/-- Remove a set of at most `card V` edges to leave an even-degree spanning graph. -/
theorem exists_parity_correction {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.edgeFinset.card ≤ Fintype.card V ∧
      ∀ v, Even ((G \ F).degree v) := by
  classical
  let b : Sym2 V → V → ZMod 2 := fun e v => if v ∈ e then 1 else 0
  obtain ⟨t,ht,hcard,hs⟩ := sparse_mod_two_sum G.edgeFinset b
  let F := fromEdgeSet (t : Set (Sym2 V))
  have hF : F.edgeFinset = t := by
    ext e
    rw [mem_edgeFinset]
    change e ∈ (fromEdgeSet _).edgeSet ↔ e ∈ t
    rw [edgeSet_fromEdgeSet]
    exact ⟨And.left,fun he => ⟨he,G.not_isDiag_of_mem_edgeFinset (ht he)⟩⟩
  have hle : F ≤ G := by
    rw [← edgeSet_subset_edgeSet]
    intro e he
    exact mem_edgeFinset.mp (ht (hF ▸ mem_edgeFinset.mpr he))
  refine ⟨F,hle,?_,fun v => ?_⟩
  · convert! le_trans (Finset.card_le_card hF.le) hcard using 1; congr 2; exact Subsingleton.elim _ _
  have h0 : (∑ x ∈ (G \ F).edgeFinset, b x) = 0 := by
    rw [edgeFinset_sdiff,hF,sum_sdiff_eq_sub ht,hs,sub_self]
  have hv := congrFun h0 v
  change (∑ x ∈ (G \ F).edgeFinset, b x) v = 0 at hv
  rw [Finset.sum_apply] at hv
  simp only [b,sum_boole,← incidenceFinset_eq_filter,card_incidenceFinset_eq_degree] at hv
  apply even_iff_two_dvd.mpr
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  convert! hv using 2
  congr 1
  exact Subsingleton.elim _ _

end Erdos184
