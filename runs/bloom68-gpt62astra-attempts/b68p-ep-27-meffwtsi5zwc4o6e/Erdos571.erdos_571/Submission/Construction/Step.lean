import Submission.Construction.StepFit

/-! # The template step and its flower embedding -/
namespace TuranLift
namespace Step

open SimpleGraph

/-- Flowering after the step gives precisely the vertices of the expansion:
roots (including both pivots) are shared, and midpoint `i` in petal `j` on
edge `e` is midpoint `i` of the flower edge with ID `(j,e)`. -/
private def flowerEquiv (R A E : Type) (h L : ℕ) :
    (RootTy R ⊕ Fin L × FreeTy A E h) ≃ EV (R ⊕ Fin L × A) (Fin L × E) h where
  toFun
    | .inl (.inl b) => .inl b
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (j, .inl a) => .inr (.inl (.inr (j,a)))
    | .inr (j, .inr (e,i)) => .inr (.inr ((j,e),i))
  invFun
    | .inl b => .inl (.inl b)
    | .inr (.inl (.inl r)) => .inl (.inr r)
    | .inr (.inl (.inr (j,a))) => .inr (j, .inl a)
    | .inr (.inr ((j,e),i)) => .inr (j, .inr (e,i))
  left_inv := by rintro ((b | r) | ⟨j, a | ⟨e,i⟩⟩) <;> rfl
  right_inv := by rintro (b | ((r | ⟨j,a⟩) | ⟨⟨j,e⟩,i⟩)) <;> rfl

variable {R A E : Type} {h L : ℕ}

private theorem map_old (j : Fin L) (w : R ⊕ A) :
    flowerEquiv R A E h L (onPetal j (old w)) = .inr (.inl (onPetal j w)) := by
  cases w <;> rfl

private theorem map_strand (T : Template R A E) (j : Fin L) (e : E) : ∀ k,
    flowerEquiv R A E h L (onPetal j (strand T h e k)) = (flower T L).strand h (j,e) k := by
  apply positions
  · simpa only [strand_zero, Pattern.strand, chain, Fin.cons_zero, flower] using
      map_old (E := E) (h := h) j (T.lo e)
  · simpa only [strand_last, Pattern.strand, chain, Fin.cons_last, Fin.snoc_last, flower] using
      map_old (E := E) (h := h) j (T.hi e)
  · intro i
    simp only [strand_mid, Pattern.strand, chain, Fin.cons_succ, Fin.snoc_castSucc]
    rfl

/-- All strand generators are retained. The only omitted generators of the
expansion are spokes to old roots, so the copy needs no hypotheses on `L`. -/
theorem flower_subgraph (T : Template R A E) (h L : ℕ) :
    (flower (liftTemplate T h) L).graph ⊑ (flower T L).expanded h := by
  let F := flowerEquiv R A E h L
  refine ⟨⟨⟨F, ?_⟩, F.injective⟩⟩
  intro v w hvw
  obtain ⟨⟨⟨j,z⟩, he⟩, hne⟩ := hvw
  refine ⟨?_, F.injective.ne hne⟩
  rw [Sym2.toRel_prop, ← Sym2.map_mk F v w, ← he]
  rcases z with a | ⟨e,i⟩
  · left; exact ⟨.inr (j,a), rfl⟩
  · right; use ((j,e),i)
    change s((flower T L).strand h (j,e) i.castSucc, (flower T L).strand h (j,e) i.succ) =
      s(flowerEquiv R A E h L (onPetal j (strand T h e i.castSucc)),
        flowerEquiv R A E h L (onPetal j (strand T h e i.succ)))
    rw [map_strand, map_strand]

end Step

theorem stepTemplate : StepTemplate := by
  intro R A E _ _ _ T H h
  exact ⟨Step.RootTy R, Step.FreeTy A E h, Step.EdgeTy A E h, inferInstance, inferInstance,
    inferInstance, Step.liftTemplate T h, Step.lift_fit H h, Step.card_free A E h,
    Step.card_edges A E h, Step.flower_subgraph T h⟩

end TuranLift
