import Submission.Marks
import Submission.LowerPowers

/-!
# The algebraic lower bound for marked models

Restrict the model graph to its marked vertices. The marked edges give distinct *unordered*
edges on these petals: the model's side function rules out a reversal of their ordered endpoints.
-/

namespace Erdos571.Template.Marks
open AlgebraicLower Filter Fintype SimpleGraph

/-- The graph pulled back to the indexed marked vertices has the edge certificates needed by
`AlgebraicLower.power_lower`, even when the model has other edges or vertices. -/
theorem exists_petal_embedding {V E R A B : Type} [Fintype R] [Fintype A] [Fintype B]
    {F : Model V E} {t : ℕ} (M : Marks F R A B t) :
    ∃ v : Vertices (card A) (card R) t ↪ V, EdgesOnPetals (F.graph.comap v) (card B) := by
  let label := (equivFin R).sumCongr (equivFin A)
  let unlabel := (equivFin R).symm.sumCongr ((Equiv.refl (Fin t)).prodCongr (equivFin A).symm)
  let v := unlabel.toEmbedding.trans M.vertex
  have hp (j : Fin t) (p : R ⊕ A) :
      v (petal j (label p)) = M.vertex (Sum.map id (Prod.mk j) p) := by
    cases p <;> simp [v, petal, label, unlabel]
  let edge := ((Equiv.refl (Fin t)).prodCongr (equivFin B).symm).toEmbedding.trans M.edge
  choose l hl using M.left_on
  choose r hr using M.right_on
  let tail (i : Fin t × Fin (card B)) := label (l i.1 ((equivFin B).symm i.2))
  let head (i : Fin t × Fin (card B)) := label (r i.1 ((equivFin B).symm i.2))
  have htail (i : Fin t × Fin (card B)) : v (petal i.1 (tail i)) = F.left (edge i) :=
    (hp _ _).trans (hl _ _).symm
  have hhead (i : Fin t × Fin (card B)) : v (petal i.1 (head i)) = F.right (edge i) :=
    (hp _ _).trans (hr _ _).symm
  refine ⟨v, tail, head, ?_, ?_⟩
  · intro i
    exact comap_adj.mpr (htail i ▸ hhead i ▸ F.adj_lr (edge i))
  · intro i j hij
    have h := congrArg (Sym2.map v) hij
    simp only [Sym2.map_mk, htail, hhead] at h
    apply edge.injective
    rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact F.simple (Prod.ext h₁ h₂)
    · have bad := congrArg F.side h₁
      simp [F.side_left, F.side_right] at bad

/-- A single threshold works for all multiplicities above it and for *all* models with these
marks. No finiteness hypothesis is needed on the ambient model's vertex or edge type. -/
theorem uniform_lower (R A B : Type) [Fintype R] [Fintype A] [Fintype B]
    (ha : 0 < card A) (hab : card A ≤ card B) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ {V E : Type} (F : Model V E), Marks F R A B t →
      Asymptotics.IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (2 - (card A : ℝ) / (card B : ℝ)))
        (fun n : ℕ => (extremalNumber n F.graph : ℝ)) := by
  obtain ⟨t₀, lower⟩ := AlgebraicLower.power_lower (r := card R) ha hab
  refine ⟨t₀, ?_⟩
  intro t ht V E F M
  obtain ⟨v, hv⟩ := M.exists_petal_embedding
  have hc : F.graph.comap v ⊑ F.graph := isContained_iff_exists_le_comap.mpr ⟨v, le_rfl⟩
  apply (lower t ht _ hv).trans_le
  intro n
  simpa only [Real.norm_natCast, Nat.cast_le] using (hc.extremalNumber_le (n := n))

end Erdos571.Template.Marks
