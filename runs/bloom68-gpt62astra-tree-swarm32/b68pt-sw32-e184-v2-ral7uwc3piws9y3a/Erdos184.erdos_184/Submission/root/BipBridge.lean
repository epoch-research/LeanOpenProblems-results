import Submission.OrbitGraph

/-! # Translating alternating edge successor orbits of a bipartite graph into cycle subgraphs -/

namespace Erdos184

open SimpleGraph
open scoped Classical

variable {A B E : Type*}

/-- Edges written in left-to-right order. -/
abbrev BipEdge (G : SimpleGraph (A ⊕ B)) := {e : A × B // G.Adj (.inl e.1) (.inr e.2)}

/-- Head of the orientation selected by `R`, with red (`true`) going left to right. -/
def bipHead (a : E → A) (b : E → B) (R : E → Bool) (e : E) : A ⊕ B :=
  if R e then .inr (b e) else .inl (a e)

private theorem bipSym_inj :
    Function.Injective (fun x : A × B => s((Sum.inl x.1 : A ⊕ B), Sum.inr x.2)) := by
  intro x y h
  simpa only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, false_and,
    or_false, ← Prod.ext_iff] using h

/-- Abstract endpoint version of the bridge, for any finite type of edges parametrizing the graph. -/
theorem bipOrbitDecomp [Fintype A] [Fintype B] [Fintype E]
    (G : SimpleGraph (A ⊕ B)) (a : E → A) (b : E → B)
    (hinj : Function.Injective fun e => (a e, b e))
    (hrange : Set.range (fun e => s((Sum.inl (a e) : A ⊕ B), Sum.inr (b e))) = G.edgeSet)
    (R : E → Bool) (p : Equiv.Perm E) (hR : ∀ e, R (p e) = !R e)
    (hP : ∀ e, if R e then b (p e) = b e else a (p e) = a e)
    (hsim : ∀ e f, p.SameCycle e f → bipHead a b R e = bipHead a b R f → e = f)
    (S : Finset E) (hs : ∀ e, ∃ c ∈ S, p.SameCycle c e) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ S.card := by
  let g := fun e : E => s((Sum.inl (a e) : A ⊕ B), Sum.inr (b e))
  have hmap : (fun e => s(bipHead a b R e, bipHead a b R (p e))) = g ∘ p := by
    funext e
    have hi := hP e
    cases h : R e <;> simp_all [bipHead, g, Function.comp_apply]
  apply orbitGraphDecomp G p (bipHead a b R) _ _ hsim S hs
  · rw [hmap]
    exact (bipSym_inj.comp hinj).comp p.injective
  · rw [hmap, Set.range_comp, p.surjective.range_eq, Set.image_univ]
    exact hrange

/-- Edges joining unlike summands parametrize all edges of a graph below the complete bipartite
one. -/
theorem bipEdge_range (G : SimpleGraph (A ⊕ B)) (hG : G ≤ completeBipartiteGraph A B) :
    Set.range (fun e : BipEdge G => s((Sum.inl e.1.1 : A ⊕ B), Sum.inr e.1.2)) = G.edgeSet := by
  apply Set.Subset.antisymm
  · rintro d ⟨e, rfl⟩
    exact e.2
  · intro d
    induction d using Sym2.ind with
    | h x y =>
      rintro hxy
      obtain hxy' := hG (G.mem_edgeSet.mp hxy)
      cases x with
      | inl a =>
        cases y with
        | inl b => simp [completeBipartiteGraph] at hxy'
        | inr b => exact ⟨⟨(a, b), hxy⟩, rfl⟩
      | inr b =>
        cases y with
        | inr a => simp [completeBipartiteGraph] at hxy'
        | inl a => exact ⟨⟨(a,b), (G.mem_edgeSet.mp hxy).symm⟩, Sym2.eq_swap⟩

/-- The degree of a left-hand vertex in edge coordinates. -/
theorem bipEdge_left_card [Fintype A] [Fintype B] (G : SimpleGraph (A ⊕ B))
    (hG : G ≤ completeBipartiteGraph A B) (a : A) :
    Fintype.card {e : BipEdge G // e.1.1 = a} = G.degree (.inl a) := by
  classical
  rw [← G.card_neighborSet_eq_degree]
  apply Fintype.card_of_bijective (f := fun e : {e : BipEdge G // e.1.1 = a} =>
    (⟨Sum.inr e.1.1.2, by simp only [G.mem_neighborSet]; simpa only [e.2] using e.1.2⟩ : G.neighborSet (.inl a)))
  constructor
  · intro u v huv
    exact Subtype.ext (Subtype.ext (Prod.ext (u.2.trans v.2.symm) (Sum.inr.inj (congrArg Subtype.val huv))))
  · rintro ⟨y, hy⟩
    cases y with
    | inl x => have := hG hy; simp [completeBipartiteGraph] at this
    | inr b => exact ⟨⟨⟨(a, b), hy⟩, rfl⟩, rfl⟩

/-- The degree of a right-hand vertex in edge coordinates. -/
theorem bipEdge_right_card [Fintype A] [Fintype B] (G : SimpleGraph (A ⊕ B))
    (hG : G ≤ completeBipartiteGraph A B) (b : B) :
    Fintype.card {e : BipEdge G // e.1.2 = b} = G.degree (.inr b) := by
  classical
  rw [← G.card_neighborSet_eq_degree]
  apply Fintype.card_of_bijective (f := fun e : {e : BipEdge G // e.1.2 = b} =>
    (⟨Sum.inl e.1.1.1, by simp only [G.mem_neighborSet]; simpa only [e.2] using e.1.2.symm⟩ : G.neighborSet (.inr b)))
  constructor
  · intro u v huv
    exact Subtype.ext (Subtype.ext (Prod.ext (Sum.inl.inj (congrArg Subtype.val huv)) (u.2.trans v.2.symm)))
  · rintro ⟨y, hy⟩
    cases y with
    | inr x => have := hG hy; simp [completeBipartiteGraph] at this
    | inl a => exact ⟨⟨⟨(a, b), hy.symm⟩, rfl⟩, rfl⟩

end Erdos184
