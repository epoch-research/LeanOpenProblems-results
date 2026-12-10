import Submission.RootTemplate
import Submission.Densification
import Submission.LowerGraph
import Submission.AlgebraicColor

/-! Bipartition and extremal lower bound for powers of a rooted template. -/

namespace Erdos571.RootTemplate

open Function SimpleGraph Filter Asymptotics

private theorem color_ne_of_adj (P : RootTemplate) {t : ℕ} {v w : P.V t}
    (h : (P.graph t).Adj v w) : P.color v ≠ P.color w := by
  rcases h.2 with ⟨i, e, rfl, rfl⟩ | ⟨i, e, rfl, rfl⟩ <;> simp [P.side_l, P.side_h]

/-- Forgetting the side tags identifies the bipartite relation graph with the power. -/
noncomputable def relGraphIso (P : RootTemplate) (t : ℕ) :
    Densification.relGraph (P.rel t) ≃g P.graph t where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if h : P.color v = false then .inl ⟨v, h⟩ else .inr ⟨v, Bool.ne_false_iff.mp h⟩
  left_inv := by
    rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> simp [hv]
  right_inv v := by by_cases hv : P.color v = false <;> simp [hv]
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · exact iff_false_intro (fun h => color_ne_of_adj P h (x.2.trans y.2.symm))
    · rfl
    · exact (P.graph t).adj_comm x.val y.val
    · exact iff_false_intro (fun h => color_ne_of_adj P h (x.2.trans y.2.symm))

/-- The template's two colors give a proper coloring of every power. -/
theorem isBipartite (P : RootTemplate) (t : ℕ) : (P.graph t).IsBipartite := by
  let c : (P.graph t).Coloring Bool := Coloring.mk P.color (fun h => color_ne_of_adj P h)
  simpa only [Fintype.card_bool] using c.colorable

/-- Relabelling both vertex sorts and the edge labels leaves each power unchanged up to iso. -/
private def relabelIso (P : RootTemplate) {r a b : ℕ}
    (R : P.R ≃ Fin r) (U : P.U ≃ Fin a) (E : P.E ≃ Fin b) (t : ℕ) :
    P.graph t ≃g powerGraph (fun d => (R.sumCongr U) (P.l (E.symm d)))
      (fun d => (R.sumCongr U) (P.h (E.symm d))) t := by
  let f := R.sumCongr ((Equiv.refl (Fin t)).prodCongr U)
  have hw (i : Fin t) (v : P.R ⊕ P.U) : f (wing i v) = wing i ((R.sumCongr U) v) := by
    cases v <;> rfl
  refine ⟨f, ?_⟩
  intro v w
  simp only [powerGraph, graph, fromRel_adj, ← hw, ne_eq, f.injective.eq_iff,
    E.surjective.exists, E.symm_apply_apply]

/-- Every sufficiently large power has the lower bound with deficit `card U / card E`. -/
theorem lower (P : RootTemplate) (ha : 0 < Fintype.card P.U)
    (hab : Fintype.card P.U < Fintype.card P.E) :
    ∃ t0 : ℕ, ∀ t ≥ t0,
      (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card P.U : ℝ) / (Fintype.card P.E : ℝ))) =O[atTop]
        (fun n : ℕ => (extremalNumber n (P.graph t) : ℝ)) := by
  let R := Fintype.equivFin P.R
  let U := Fintype.equivFin P.U
  let E := Fintype.equivFin P.E
  let V := R.sumCongr U
  let l (d : Fin (Fintype.card P.E)) := V (P.l (E.symm d))
  let h (d : Fin (Fintype.card P.E)) := V (P.h (E.symm d))
  have opposite (e d : P.E) : P.l e ≠ P.h d := by
    intro heq
    simpa [P.side_l, P.side_h] using congrArg P.side heq
  have hne (d) : l d ≠ h d := V.injective.ne (opposite _ _)
  have hsimple : Injective (fun d => s(l d, h d)) := by
    intro e d hed
    rcases Sym2.eq_iff.mp hed with ⟨hl, hh⟩ | ⟨hl, _⟩
    · exact E.symm.injective (P.inj (Prod.ext (V.injective hl) (V.injective hh)))
    · exact (opposite _ _ (V.injective hl)).elim
  have hnr (d) : (∃ u, l d = .inr u) ∨ (∃ u, h d = .inr u) := by
    rcases P.nonroot (E.symm d) with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact Or.inl ⟨U u, congrArg V hu⟩
    · exact Or.inr ⟨U u, congrArg V hu⟩
  obtain ⟨t0, ht0⟩ := powerGraph_lower_of_colorings ha hab l h hne hsimple hnr
    (hasWingColorings (Fintype.card P.R) _ _ ha)
  refine ⟨t0, fun t ht => ?_⟩
  have iso : P.graph t ≃g powerGraph l h t := relabelIso P R U E t
  simpa only [extremalNumber_congr_right iso] using ht0 t ht

end Erdos571.RootTemplate
