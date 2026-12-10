import Submission.Core

/-! Every finite tree admits a labelling in the growth order used by `Shape`. -/

namespace Erdos548.Counting

private def snocShape {s : ℕ} (P : Shape s) (p : Fin (s+2)) : Shape (s+1) :=
  Fin.snoc (α := fun i : Fin (s+1) => Fin (i.val + 2)) P p

private theorem link_snocShape {s : ℕ} {P : Shape s} (p : Fin (s+2)) {u v : Fin (s+2)}
    (h : Link P u v) : Link (snocShape P p) u.castSucc v.castSucc := by
  have hp (i : Fin s) : par (snocShape P p) i.castSucc = (par P i).castSucc := by
    apply Fin.ext
    simp [snocShape, par]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨i.castSucc, Or.inl ⟨(hp i).symm, rfl⟩⟩)
  · exact Or.inr (Or.inr ⟨i.castSucc, Or.inr ⟨(hp i).symm, rfl⟩⟩)

-- Generalize the vertex type so that the induction applies to the complement of a leaf.
private theorem exists_shape_of_card {s : ℕ} {V : Type*} [Fintype V]
    (hcard : Fintype.card V = s + 2) (T : SimpleGraph V) (hT : T.IsTree) :
    ∃ (P : Shape s) (e : V ≃ Fin (s+2)), ∀ {u v}, T.Adj u v → Link P (e u) (e v) := by
  classical
  induction s generalizing V with
  | zero =>
    let e := Fintype.equivFinOfCardEq hcard
    refine ⟨fun i => i.elim0, e, ?_⟩
    intro u v huv
    have h₂ : ∀ a b : Fin 2, a ≠ b → Link (s := 0) (fun i => i.elim0) a b := by
      unfold Link
      decide
    exact h₂ (e u) (e v) (e.injective.ne huv.ne)
  | succ s ih =>
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hx⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨y, hxy, hy⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
    have hdel : (T.induce {x}ᶜ).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hx, hT.isAcyclic.induce _⟩
    have hc : Fintype.card (↥({x}ᶜ : Set V)) = s + 2 := by
      rw [Fintype.card_compl_set, Set.card_singleton, hcard]
      omega
    obtain ⟨P, f, hf⟩ := ih hc (T.induce {x}ᶜ) hdel
    -- Give the removed leaf the last label and preserve the labels of all other vertices.
    let e : V ≃ Fin ((s+2)+1) :=
      (Equiv.optionSubtypeNe x).symm.trans (f.optionCongr.trans finSuccEquivLast.symm)
    have e_old (v : V) (hv : v ≠ x) : e v = (f ⟨v, hv⟩).castSucc := by
      change finSuccEquivLast.symm (Option.map f ((Equiv.optionSubtypeNe x).symm v)) = _
      rw [Equiv.optionSubtypeNe_symm_of_ne hv]
      exact finSuccEquivLast_symm_some _
    have ex : e x = kid (Fin.last s) := by
      change finSuccEquivLast.symm (Option.map f ((Equiv.optionSubtypeNe x).symm x)) = Fin.last (s+2)
      rw [Equiv.optionSubtypeNe_symm_self]
      exact finSuccEquivLast_symm_none
    let p := f ⟨y, hxy.ne'⟩
    have ey : e y = par (snocShape P p) (Fin.last s) := by
      rw [e_old y hxy.ne']
      apply Fin.ext
      simp [snocShape, par, p]
    refine ⟨snocShape P p, e, ?_⟩
    intro u v huv
    by_cases hu : u = x
    · subst u
      obtain rfl : v = y := hy v huv
      exact Or.inr (Or.inr ⟨Fin.last s, Or.inr ⟨ey, ex⟩⟩)
    by_cases hv : v = x
    · subst v
      obtain rfl : u = y := hy u huv.symm
      exact Or.inr (Or.inr ⟨Fin.last s, Or.inl ⟨ey, ex⟩⟩)
    rw [e_old u hu, e_old v hv]
    exact link_snocShape p (hf (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv)

/-- A tree on `s+2` vertices can be relabelled to follow a parent-before-child shape. -/
theorem exists_shape {s : ℕ} (T : SimpleGraph (Fin (s+2))) (hT : T.IsTree) :
    ∃ (P : Shape s) (e : Fin (s+2) ≃ Fin (s+2)), ∀ {u v}, T.Adj u v → Link P (e u) (e v) :=
  exists_shape_of_card (Fintype.card_fin _) T hT

end Erdos548.Counting
