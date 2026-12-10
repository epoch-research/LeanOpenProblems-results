import Submission.TerminalClose

/-! # Two-pool terminal reduction with parametric budgets -/

namespace EG184.Terminal
open Finset SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Bool → Finset V}

open scoped Classical in
private theorem misses_pool {e : Sym2 V} (hd : Disjoint (U false) (U true))
    (he : e ∉ (U false ∪ U true).sym2) : e ∈ (U false)ᶜ.sym2 ∨ e ∈ (U true)ᶜ.sym2 := by
  induction e using Sym2.inductionOn with | _ x y =>
    simp only [mk_mem_sym2_iff, mem_union, mem_compl] at he ⊢
    have hx : x ∈ U false → x ∉ U true := fun hm => Finset.disjoint_left.mp hd hm
    have hy : y ∈ U false → y ∉ U true := fun hm => Finset.disjoint_left.mp hd hm
    tauto

open scoped Classical in
/-- Set internal edges and reservations aside *before* forming either payload.
Every non-internal edge misses at least one pool. Both paid columns are
pairwise disjoint and the only edges left unpaid are real edges on the union. -/
theorem reduce_of_pools {q L l b : ℕ} (hd : Disjoint (U false) (U true))
    (pool : ∀ j, Pools.IsPool G (U j) q L) (h : Budget (Fintype.card V) q L l b) :
    ∃ S : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ S ⊆ (U false ∪ U true).sym2 ∧
      Packs (G.edgeFinset \ S) (12 * Fintype.card V) := by
  classical
  obtain ⟨a,A⟩ := exists_reservation (fun j => (pool j).access) h.reserve
  let W := U false ∪ U true
  let R := reservedEdges U a
  let rest := G.edgeFinset \ (W.sym2 ∪ (R false ∪ R true))
  let E₀ := rest ∩ (U false)ᶜ.sym2
  let E₁ := rest \ E₀
  have sub₀ : E₀ ⊆ rest := inter_subset_left
  have sub₁ : E₁ ⊆ rest := sdiff_subset
  have host : rest ⊆ G.edgeFinset := sdiff_subset
  have sepR (j) : Disjoint rest (R j) := by
    apply disjoint_sdiff_self_left.mono_right
    exact subset_trans (by cases j <;> first | exact subset_union_left | exact subset_union_right :
      R j ⊆ R false ∪ R true) subset_union_right
  have sepW : Disjoint rest W.sym2 := disjoint_sdiff_self_left.mono_right subset_union_left
  have miss₁ : E₁ ⊆ (U true)ᶜ.sym2 := by
    intro e he
    have hr := sub₁ he
    apply (misses_pool hd (Finset.disjoint_left.mp sepW hr)).resolve_left
    exact fun hm => (mem_sdiff.mp he).2 (mem_inter.mpr ⟨hr,hm⟩)
  obtain ⟨I₀,real₀,sup₀,pack₀⟩ := close_payload hd (pool false) A h (E := E₀) inter_subset_right
    (sub₀.trans host) ((sepR false).mono_left sub₀)
  obtain ⟨I₁,real₁,sup₁,pack₁⟩ := close_payload hd (pool true) A h miss₁
    (sub₁.trans host) ((sepR true).mono_left sub₁)
  let C₀ := E₀ ∪ R false ∪ I₀
  let C₁ := E₁ ∪ R true ∪ I₁
  have separate : Disjoint C₀ C₁ := by
    have row {X : Finset (Sym2 V)} (hE : Disjoint X E₁) (hR : Disjoint X (R true))
        (hI : Disjoint X I₁) : Disjoint X C₁ :=
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hE,hR⟩,hI⟩
    apply disjoint_union_left.mpr
    refine ⟨disjoint_union_left.mpr ⟨?_,?_⟩,?_⟩
    · exact row disjoint_sdiff_self_right ((sepR true).mono_left sub₀)
        (sepW.mono sub₀ (sup₁.trans (sym2_mono subset_union_right)))
    · exact row ((sepR false).mono_left sub₁).symm A.disjoint ((A.external hd false true).mono_right sup₁)
    · exact row (sepW.mono sub₁ (sup₀.trans (sym2_mono subset_union_left))).symm
        ((A.external hd true false).mono_right sup₀).symm ((disjoint_sym2 hd).mono sup₀ sup₁)
  have paid : C₀ ∪ C₁ ⊆ G.edgeFinset := union_subset
    (union_subset (union_subset (sub₀.trans host) (A.real false)) real₀)
    (union_subset (union_subset (sub₁.trans host) (A.real true)) real₁)
  refine ⟨G.edgeFinset \ (C₀ ∪ C₁), sdiff_subset, ?_, ?_⟩
  · intro e he
    obtain ⟨hg, hnot⟩ := mem_sdiff.mp he
    simp only [C₀,C₁,mem_union,not_or] at hnot
    by_contra hw
    have hr : e ∈ rest := mem_sdiff.mpr ⟨hg, by simp only [mem_union]; tauto⟩
    exact hnot.2.1.1 (mem_sdiff.mpr ⟨hr,hnot.1.1.1⟩)
  · rw [Finset.sdiff_sdiff_eq_self paid]
    exact (pack₀.union pack₁ separate).mono (by omega)

end EG184.Terminal
