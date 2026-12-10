import Submission.Child

/-!
# Tracking edge witnesses on petals under subdivision

Only an injection is needed: unused vertices and extra edges in the model do not affect the
lower bound. This allows both new hubs to be connected to all original vertices, even roots.
-/

namespace Erdos571.Template
open Function SimpleGraph

/-- Vertices and edge indices certified for individual petals. -/
structure Marks {V E : Type} (F : Model V E) (R A B : Type) (t : ℕ) where
  vertex : (R ⊕ Fin t × A) ↪ V
  edge : (Fin t × B) ↪ E
  left_on : ∀ (j : Fin t) (i : B), ∃ p : R ⊕ A,
    F.left (edge (j,i)) = vertex (Sum.map id (Prod.mk j) p)
  right_on : ∀ (j : Fin t) (i : B), ∃ p : R ⊕ A,
    F.right (edge (j,i)) = vertex (Sum.map id (Prod.mk j) p)

namespace Marks
variable {V E R A B : Type} {F : Model V E} {t : ℕ} (M : Marks F R A B t)

private def cVertex (h : ℕ) : (Bool ⊕ R) ⊕ Fin t × (A ⊕ B × Fin h) → ChildV V E h
  | .inl (.inl q) => .inl q
  | .inl (.inr r) => .inr (.inl (M.vertex (.inl r)))
  | .inr (j, .inl a) => .inr (.inl (M.vertex (.inr (j,a))))
  | .inr (j, .inr (b,i)) => .inr (.inr (M.edge (j,b),i))

private lemma cVertex_inj (h : ℕ) : Injective (M.cVertex h) := by
  rintro ((q|r)|⟨j, a|⟨b,i⟩⟩) u huv <;> cases u with
  | inl z => cases z <;> simp_all [cVertex, EmbeddingLike.apply_eq_iff_eq]
  | inr z => rcases z with ⟨j', a'|⟨b',i'⟩⟩ <;> simp_all [cVertex, EmbeddingLike.apply_eq_iff_eq]

private def cEdge (h : ℕ) : Fin t × ((B × Fin (h+1)) ⊕ A) → ChildE V E h
  | (j,.inl (b,i)) => .inr (M.edge (j,b),i)
  | (j,.inr a) => .inl (M.vertex (.inr (j,a)))

private lemma cEdge_inj (h : ℕ) : Injective (M.cEdge h) := by
  rintro ⟨j,⟨b,i⟩|a⟩ ⟨j',⟨b',i'⟩|a'⟩ huv <;> simp_all [cEdge, EmbeddingLike.apply_eq_iff_eq]

private def cOld (h : ℕ) : R ⊕ A → (Bool ⊕ R) ⊕ (A ⊕ B × Fin h) := Sum.map Sum.inr Sum.inl

private lemma cOld_on (h : ℕ) (p : R ⊕ A) (j : Fin t) :
    M.cVertex h (Sum.map id (Prod.mk j) (cOld h p)) =
    .inr (.inl (M.vertex (Sum.map id (Prod.mk j) p))) := by cases p <;> rfl

private lemma pt_on (h : ℕ) (j : Fin t) (b : B) (i : Fin (h+2)) :
    ∃ p : (Bool ⊕ R) ⊕ (A ⊕ B × Fin h), F.point h (M.edge (j,b)) i =
      M.cVertex h (Sum.map id (Prod.mk j) p) := by
  unfold Model.point
  split
  · obtain ⟨p,hp⟩ := M.left_on j b
    exact ⟨cOld h p, by rw [cOld_on, hp]⟩
  split
  · obtain ⟨p,hp⟩ := M.right_on j b
    exact ⟨cOld h p, by rw [cOld_on, hp]⟩
  · exact ⟨.inr (.inr (b,⟨i.val-1,by omega⟩)),rfl⟩

private lemma raw_on (h : ℕ) (j : Fin t) (i : (B × Fin (h+1)) ⊕ A) :
    (∃ p : (Bool ⊕ R) ⊕ (A ⊕ B × Fin h), F.rawL h (M.cEdge h (j,i)) =
        M.cVertex h (Sum.map id (Prod.mk j) p)) ∧
      (∃ p : (Bool ⊕ R) ⊕ (A ⊕ B × Fin h), F.rawR h (M.cEdge h (j,i)) =
        M.cVertex h (Sum.map id (Prod.mk j) p)) := by
  rcases i with ⟨b,l⟩ | a
  · exact ⟨M.pt_on h j b l.castSucc,M.pt_on h j b l.succ⟩
  · exact ⟨⟨.inl (.inl (F.side (M.vertex (.inr (j,a))))),rfl⟩,⟨.inr (.inl a),rfl⟩⟩

/-- Preserve the marked petals, adding the interior subdivision vertices and the short edges. -/
def child (h : ℕ) : Marks (F.child h) (Bool ⊕ R) (A ⊕ B × Fin h) ((B × Fin (h+1)) ⊕ A) t where
  vertex := ⟨M.cVertex h,M.cVertex_inj h⟩
  edge := ⟨M.cEdge h,M.cEdge_inj h⟩
  left_on j i := by
    rcases F.child_lr h (M.cEdge h (j,i)) with ⟨l,r⟩ | ⟨l,r⟩
    · simpa only [Function.Embedding.coeFn_mk, l] using (M.raw_on h j i).1
    · simpa only [Function.Embedding.coeFn_mk, l] using (M.raw_on h j i).2
  right_on j i := by
    rcases F.child_lr h (M.cEdge h (j,i)) with ⟨l,r⟩ | ⟨l,r⟩
    · simpa only [Function.Embedding.coeFn_mk, r] using (M.raw_on h j i).2
    · simpa only [Function.Embedding.coeFn_mk, r] using (M.raw_on h j i).1

end Marks
end Erdos571.Template
