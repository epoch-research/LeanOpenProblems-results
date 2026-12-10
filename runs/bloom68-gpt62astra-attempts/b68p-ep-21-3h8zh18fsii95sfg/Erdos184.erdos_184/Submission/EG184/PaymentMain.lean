import Submission.EG184.Paths
import Submission.EG184.Cost

/-! # Main edge classes and restriction of the unpaid graph -/

open SimpleGraph Finset
namespace EG184.Payment
variable {V : Type*} [Fintype V]

/-- Restrict by *edges*, without changing the vertex type. -/
def edgesOn (J : SimpleGraph V) (S : Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := J.Adj x y ∧ s(x,y) ∈ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

omit [Fintype V] in
theorem edgesOn_eq (J : SimpleGraph V) (S : Finset (Sym2 V)) [Fintype J.edgeSet]
    [Fintype (edgesOn J S).edgeSet] (hs : S ⊆ J.edgeFinset) :
    (edgesOn J S).edgeFinset = S := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    rw [mem_edgeFinset]
    exact ⟨And.right, fun h ↦ ⟨mem_edgeFinset.mp (hs h),h⟩⟩

open Classical in
/-- Reserve all internal and spoke edges. The first main graph gets all
remaining edges missing bin zero; every other main edge misses bin one. -/
theorem main_classes (J : SimpleGraph V) (B₀ B₁ : Finset V) (R : Finset (Sym2 V))
    (hd : Disjoint B₀ B₁) :
    ∃ G₀ G₁ : SimpleGraph V,
      G₀.edgeFinset ⊆ B₀ᶜ.sym2 ∧ G₁.edgeFinset ⊆ B₁ᶜ.sym2 ∧
      Disjoint G₀.edgeFinset G₁.edgeFinset ∧
      G₀.edgeFinset ∪ G₁.edgeFinset = J.edgeFinset \ ((B₀ ∪ B₁).sym2 ∪ R) := by
  classical
  let E := J.edgeFinset \ ((B₀ ∪ B₁).sym2 ∪ R)
  let S := E ∩ B₀ᶜ.sym2
  let T := E \ S
  have hE : E ⊆ J.edgeFinset := sdiff_subset
  have hS : S ⊆ E := inter_subset_left
  have hT : T ⊆ E := sdiff_subset
  refine ⟨edgesOn J S,edgesOn J T, ?_⟩
  rw [edgesOn_eq _ _ (hS.trans hE), edgesOn_eq _ _ (hT.trans hE)]
  refine ⟨inter_subset_right,?_,disjoint_sdiff_self_right,?_⟩
  · intro e
    induction e using Sym2.ind with
    | h x y =>
      simp only [T,S,E,mem_sdiff,mem_union,mem_inter,mk_mem_sym2_iff,mem_compl]
      have hx : x ∈ B₀ → x ∉ B₁ := fun h ↦ Finset.disjoint_left.mp hd h
      have hy : y ∈ B₀ → y ∉ B₁ := fun h ↦ Finset.disjoint_left.mp hd h
      tauto
  · exact (union_comm ..).trans (sdiff_union_of_subset hS)

open Classical in
/-- On a nonempty main path the isolated bin vertices cannot even occur in the support. -/
theorem path_misses {G : SimpleGraph V} {B : Finset V} (h : G.edgeFinset ⊆ Bᶜ.sym2)
    (P : Research184.PathPartition.Piece G) (hne : P.start ≠ P.finish) :
    ∀ z ∈ P.walk.support, z ∉ B := by
  classical
  intro z hz
  obtain ⟨e,he,hm⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil (Walk.not_nil_of_ne hne)).mp hz
  exact mem_compl.mp (mem_sym2_iff.mp (h (mem_edgeFinset.mpr (P.walk.edges_subset_edgeSet he))) z hm)

open Classical in
/-- Restrict the *actual* residual edges to `A`. Only leftover exterior
edges are paid by cardinality. -/
theorem residual_cost (J : SimpleGraph V) (A : Finset V) (L : Finset (Sym2 V))
    (hL : L ⊆ J.edgeFinset) : ∃ H : SimpleGraph A,
    cost L.val ≤ q H + (L \ A.sym2).card := by
  classical
  let G := edgesOn J L
  let H := shoreLeft G A
  refine ⟨H,?_⟩
  have hlift : H.edgeFinset.val.map (Sym2.map (Subtype.val : A → V)) = (L ∩ A.sym2).val := by
    rw [edgeFinset_induce_lift,edgesOn_eq _ _ hL]
  have hq : cost (L ∩ A.sym2).val ≤ q H := by
    rw [← hlift,q_eq_cost_edgeFinset H]
    exact cost_map_le _ Subtype.val_injective _
  have hsplit : L.val = (L \ A.sym2).val + (L ∩ A.sym2).val :=
    congrArg Finset.val ((disjUnion_eq_union _ _ (disjoint_sdiff_inter L A.sym2)).trans
      (sdiff_union_inter ..)).symm
  rw [hsplit]
  have hc := cost_add_le (L \ A.sym2).val (L ∩ A.sym2).val
  have hs := cost_le_card (L \ A.sym2).val
  simp only [card_val] at hs
  omega

end EG184.Payment
