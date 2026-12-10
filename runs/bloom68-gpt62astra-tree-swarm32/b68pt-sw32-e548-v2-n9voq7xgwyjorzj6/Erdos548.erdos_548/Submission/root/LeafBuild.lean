import FormalConjecturesUtil
/-! Induction on a finite tree, retaining the ambient vertex names. -/
open SimpleGraph
namespace Erdos548
universe u w
private lemma leafBuildImage {U : Type u} [DecidableEq U] (T : SimpleGraph U) (P : Finset U → Prop)
    (Pone : ∀ z, P {z})
    (Pstep : ∀ (s : Finset U) (x y : U), x ∈ s → y ∉ s → T.Adj y x →
      (∀ z ∈ s, T.Adj y z → z = x) → P s → P (insert y s))
    {V : Type w} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree) (f : G ↪g T) : P (Finset.univ.image f) := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl h =>
    let z := hG.connected.nonempty.some
    have he : Finset.univ.image f = {f z} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i,rfl⟩; exact congrArg f (h.elim i z)
      · rintro rfl; exact ⟨z,rfl⟩
    rw [he]; exact Pone _
  | inr h =>
    obtain ⟨y,hy⟩ := hG.exists_vert_degree_one_of_nontrivial
    obtain ⟨x,hadj,hx⟩ := degree_eq_one_iff_existsUnique_adj.mp hy
    let S : Set V := ({y} : Set V)ᶜ
    let E : G.induce S ↪g T := (Embedding.induce S).trans f
    have hS : (G.induce S).IsTree :=
      ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hy,hG.isAcyclic.induce S⟩
    have hE (z : S) : E z = f z.1 := rfl
    let s : Finset U := Finset.univ.image E
    have hsin (z : U) : z ∈ s ↔ ∃ i : S, f i.1 = z := by simp [s,hE]
    have hyin (i : V) : f i ∈ s ↔ i ≠ y := by
      rw [hsin]
      exact ⟨fun ⟨v,h⟩ => (f.injective h) ▸ v.prop, fun h => ⟨⟨i,h⟩,rfl⟩⟩
    have he : insert (f y) s = Finset.univ.image f := by
      ext z
      rw [Finset.mem_insert, hsin, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨w,rfl⟩)
        · exact ⟨_, Finset.mem_univ _, rfl⟩
        · exact ⟨_, Finset.mem_univ _, rfl⟩
      · rintro ⟨i,-,rfl⟩
        by_cases h : i = y
        · exact Or.inl (congrArg f h)
        · exact Or.inr ⟨⟨i,h⟩,rfl⟩
    rw [← he]
    apply Pstep s (f x) (f y) ((hyin x).2 hadj.ne.symm) (by simp [hyin]) (f.map_adj_iff.mpr hadj)
    · intro z hz hzy
      obtain ⟨i, rfl⟩ := (hsin z).mp hz
      exact congrArg f (hx _ (f.map_adj_iff.mp hzy))
    · exact leafBuildImage T P Pone Pstep (G.induce S) hS E
termination_by Nat.card V
decreasing_by exact Finite.card_subtype_lt (p := fun i : V ↦ i ≠ y) (x := y) (fun h ↦ h rfl)

theorem tree_leaf_induction {U : Type*} [Fintype U] [DecidableEq U] (T : SimpleGraph U) (hT : T.IsTree)
    (P : Finset U → Prop) (Pone : ∀ u, P {u})
    (Pstep : ∀ (s : Finset U) (x y : U), x ∈ s → y ∉ s → T.Adj y x →
      (∀ z ∈ s, T.Adj y z → z = x) → P s → P (insert y s)) : P Finset.univ := by
  classical
  have h := leafBuildImage T P Pone Pstep T hT (Embedding.refl (G := T))
  change P (Finset.univ.image (id : U → U)) at h
  simpa using h
end Erdos548
