import Submission.Incidence

/-! Sizes of finite affine incidence graphs and embeddings in the ambient graph. -/
namespace TurEx.FiniteHost
open SimpleGraph

section Count
variable {K : Type} [Field K] {b a : ℕ} (f : Polys K b a)

/-- An edge is parametrized by the free coordinates `(x,z)`; its right-hand
output coordinates are forced by the polynomial equations. -/
private noncomputable def edgeOf (p : (Fin b → K) × (Fin (b-a) → K)) : (incGraph f).edgeSet :=
  ⟨s((.inl p.1 : IncV K b a), .inr (p.2, fun i ↦ MvPolynomial.eval (Sum.elim p.1 p.2) (f i))),
    fun _ ↦ rfl⟩

private theorem edgeOf_bijective : Function.Bijective (edgeOf f) := by
  constructor
  · rintro ⟨x,z⟩ ⟨y,z'⟩ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨hx, hz⟩ | ⟨h', _⟩
    · exact Prod.ext (Sum.inl.inj hx) (congrArg Prod.fst (Sum.inr.inj hz))
    · cases h'
  · rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases u with x|⟨z,w⟩ <;> rcases v with y|⟨z',w'⟩
      · exact False.elim he
      · have hw : w' = fun i ↦ MvPolynomial.eval (Sum.elim x z') (f i) := funext he
        subst w'
        exact ⟨(x,z'), rfl⟩
      · have hw : w = fun i ↦ MvPolynomial.eval (Sum.elim y z) (f i) := funext he
        subst w
        exact ⟨(y,z), Subtype.ext (Sym2.eq_swap ..)⟩
      · exact False.elim he

variable [Fintype K]

theorem card_edges [DecidableRel (incGraph f).Adj] :
    (incGraph f).edgeFinset.card = Fintype.card K ^ (b + (b-a)) := by
  rw [edgeFinset_card, ← Fintype.card_congr (Equiv.ofBijective (edgeOf f) (edgeOf_bijective f))]
  simp [pow_add]

omit [Field K] in
theorem card_verts (hab : a ≤ b) : Fintype.card (IncV K b a) = 2 * Fintype.card K ^ b := by
  simp [IncV, ← pow_add, Nat.sub_add_cancel hab, two_mul]
end Count

/-- Extend scalars in all coordinates simultaneously. -/
def vertexEmbedding {K K' : Type} {b a : ℕ} (j : K ↪ K') : IncV K b a ↪ IncV K' b a :=
  j.arrowCongrRight.sumMap (j.arrowCongrRight.prodMap j.arrowCongrRight)

theorem maps_adj {K K' : Type} [Field K] [Field K'] {b a : ℕ} (j : K →+* K')
    {g : Polys K b a} {f : Polys K' b a} (hf : ∀ i, MvPolynomial.map j (g i) = f i)
    {u v : IncV K b a} (h : (incGraph g).Adj u v) :
    (incGraph f).Adj (vertexEmbedding ⟨j, j.injective⟩ u) (vertexEmbedding ⟨j, j.injective⟩ v) := by
  have eqs {x : Fin b → K} {z : Fin (b-a) → K} {w : Fin a → K}
      (hw : ∀ i, w i = MvPolynomial.eval (Sum.elim x z) (g i)) (i) :
      j (w i) = MvPolynomial.eval (Sum.elim (j ∘ x) (j ∘ z)) (f i) := by
    rw [hw, MvPolynomial.map_eval, hf]
    congr 2
    funext s
    cases s <;> rfl
  rcases u with x|⟨z,w⟩ <;> rcases v with x'|⟨z',w'⟩
  · exact False.elim h
  · exact eqs h
  · exact eqs h
  · exact False.elim h

/-- Avoidance pulls back along an injective edge-preserving map. Injectivity is
needed on every vertex, including any isolated vertices of the pattern. -/
theorem avoids_of_maps_adj {P : Pat} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (avoid : ¬ P.Occ H) (j : V ↪ W) (h : ∀ ⦃u v⦄, G.Adj u v → H.Adj (j u) (j v)) :
    ¬ P.Occ G := by
  rintro ⟨p, hp⟩
  exact avoid ⟨p.trans j, fun e ↦ h (hp e)⟩

end TurEx.FiniteHost
