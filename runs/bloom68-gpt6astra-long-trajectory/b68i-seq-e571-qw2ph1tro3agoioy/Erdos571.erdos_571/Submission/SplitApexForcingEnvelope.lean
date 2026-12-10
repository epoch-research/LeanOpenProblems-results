import Submission.SplitApexForcingEmbedding

/-! # Lifting the dense common-prefix relation to the exact whole envelope -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Forcing
open Finset SimpleGraph OrientedTheta Rich
variable {V W : Type*} [Fintype V] [Fintype W]
variable {B : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
variable {F : ℕ → ℕ} {a K R S A d M r : ℕ}
variable {H : RichFamily G F a (K*d) R S A d} {Z : Fan H M r}

/-- Dense finite `K_(m,m)` contains every properly coloured coarse graph on
`m` vertices, including disconnected graphs and isolated coarse vertices.
The globally selected physical paths give an ordinary copy of the exact
whole envelope, with two distinct apices. -/
theorem relation_contains (σ : B.Coloring Bool) (n Λ D : ℕ)
    (hm : 0 < Fintype.card V) (hD : 0 < D)
    (C : FanRelation Z (n+1) Λ D)
    (hM : 2*D*Fintype.card V ≤ M)
    (hX : 2*D*Fintype.card V*2^M ≤ Z.right.card)
    (hΛ : (Fintype.card V)^2*n < Λ) :
    Nonempty (Copy (envelope σ n) G) := by
  let rel (p : Z.children) (x : W) := x ∈ C.neighbors p
  have hrow (p : Z.children) (_hp : p ∈ (univ : Finset Z.children)) :
      Z.right.card ≤ D*(Z.right.filter (rel p)).card := by
    have hf : Z.right.filter (rel p) = C.neighbors p := by
      ext x
      simp only [mem_filter,rel]
      exact and_iff_right_of_imp (fun hx => C.subset_right p hx)
    rw [hf]
    exact C.dense p
  obtain ⟨L,hL,Y,hY,hLc,hYc,hcomplete⟩ := dense_complete_bipartite
    (univ : Finset Z.children) Z.right rel D (Fintype.card V) (Fintype.card V) hD hm hm
    (by simpa only [card_univ,Fintype.card_coe,Z.card_children] using hM)
    (by simpa only [card_univ,Fintype.card_coe,Z.card_children] using hX)
    (by
      intro p hp
      convert hrow p hp using 1
      congr 2
      ext x; simp)
  obtain ⟨left,hleft⟩ := Function.Embedding.exists_of_card_le_finset (α := V) (s := L) (by omega)
  obtain ⟨right,hright⟩ := Function.Embedding.exists_of_card_le_finset (α := V) (s := Y) (by omega)
  have hl (v : V) : left v ∈ L := hleft ⟨v,rfl⟩
  have hr (v : V) : right v ∈ Z.right := hY (hright ⟨v,rfl⟩)
  let oldFn (v : V) : W := if σ v = false then (left v).val else right v
  have holdinj : Function.Injective oldFn := by
    intro u v he
    by_cases hu : σ u = false <;> by_cases hv : σ v = false
    · simp only [oldFn,hu,hv,if_true] at he
      exact left.injective (Subtype.ext he)
    · simp only [oldFn,hu,hv,if_true,if_false] at he
      exact (Finset.disjoint_left.mp Z.children_disjoint_right (left u).property (he.symm ▸ hr v)).elim
    · simp only [oldFn,hu,hv,if_true,if_false] at he
      exact (Finset.disjoint_left.mp Z.children_disjoint_right (left v).property (he ▸ hr u)).elim
    · simp only [oldFn,hu,hv,if_false] at he
      exact right.injective he
  let old : V ↪ W := ⟨oldFn,holdinj⟩
  let apexFn (b : Bool) : W := if b then H.reference else Z.apex
  have hapexinj : Function.Injective apexFn := by
    intro b c he
    cases b <;> cases c
    · rfl
    · exact (Z.apex_ne_reference he).elim
    · exact (Z.apex_ne_reference he.symm).elim
    · rfl
  let apex : Bool ↪ W := ⟨apexFn,hapexinj⟩
  have hsep (b : Bool) (v : V) : apex b ≠ old v := by
    cases b <;> by_cases hv : σ v = false
    · change Z.apex ≠ oldFn v
      simp only [oldFn,if_pos hv]
      exact (Z.child_adj _ (left v).property).ne
    · change Z.apex ≠ oldFn v
      simp only [oldFn,if_neg hv]
      exact fun he => Z.apex_not_right (he.symm ▸ hr v)
    · change H.reference ≠ oldFn v
      simp only [oldFn,if_pos hv]
      exact (Z.child_ne_reference _ (left v).property).symm
    · change H.reference ≠ oldFn v
      simp only [oldFn,if_neg hv]
      exact fun he => Z.right_not_reference (he.symm ▸ hr v)
  have harms (v : V) : G.Adj (apex (σ v)) (old v) := by
    cases hv : σ v
    · change G.Adj Z.apex (oldFn v)
      simp only [oldFn,if_pos hv]
      exact Z.child_adj _ (left v).property
    · change G.Adj H.reference (oldFn v)
      simp only [oldFn,hv,Bool.true_eq_false,if_false]
      exact H.X_adj _ (Z.right_subset_X (hr v))
  let ledger := Z.ledger ∪ Z.right
  have hold (v : V) : old v ∈ ledger := by
    by_cases hv : σ v = false
    · change oldFn v ∈ ledger
      simp only [oldFn,if_pos hv]
      exact mem_union_left _ (Z.children_subset_ledger (left v).property)
    · change oldFn v ∈ ledger
      simp only [oldFn,if_neg hv]
      exact mem_union_right _ (hr v)
  have hroot (b : Bool) : apex b ∈ ledger := by
    cases b
    · exact mem_union_left _ Z.apex_mem_ledger
    · exact mem_union_left _ Z.reference_mem_ledger
  have hpack (e : OEdge B σ) : SafePacking (G := G) (n+1) Λ
      (old (OEdge.left σ e)) (old (OEdge.right σ e)) ledger := by
    have hrel : right (OEdge.right σ e) ∈ C.neighbors (left (OEdge.left σ e)) :=
      hcomplete _ (hl _) _ (hright ⟨_,rfl⟩)
    have hc := C.packing (left (OEdge.left σ e)) (right (OEdge.right σ e)) hrel
    simpa only [old,Function.Embedding.coeFn_mk,oldFn,OEdge.left_color,OEdge.right_color,
      Bool.true_eq_false,if_false,if_true] using hc
  exact copy_of_safe_packings σ n Λ old apex hsep harms ledger hold hroot hpack
    ((Nat.mul_le_mul_right n (oriented_edges_le_square σ)).trans_lt hΛ)

end Erdos571.SplitApex.Forcing
