import Submission.CKOE
/-! # Models of a subdivided bipartite graph with two anchors -/
open SimpleGraph
namespace Erdos571.CK
universe u v
variable {U : Type u} {V : Type v}

/-- Labels of old vertices, two anchors, and interior vertices of subdivided old edges. -/
abbrev AnchorV (H : SimpleGraph U) (c : U → Bool) (l : ℕ) := U ⊕ (Bool ⊕ (OE H c × Fin l))

/-- The path for `e`, including both old endpoints and `l` many intermediate vertices. -/
def apos {H : SimpleGraph U} {c : U → Bool} {l : ℕ} (e : OE H c) : Fin (l+2) → AnchorV H c l :=
  Fin.cases (.inl e.val.1) (Fin.lastCases (.inl e.val.2) (fun h ↦ .inr (.inr (e,h))))

@[simp] theorem apos_zero {H : SimpleGraph U} {c : U → Bool} {l} (e : OE H c) :
    apos (l:=l) e 0 = .inl e.val.1 := rfl
@[simp] theorem apos_last {H : SimpleGraph U} {c : U → Bool} {l} (e : OE H c) :
    apos e (Fin.last (l+1)) = .inl e.val.2 := by simp [apos, ← Fin.succ_last]
@[simp] theorem apos_interior {H : SimpleGraph U} {c : U → Bool} {l} (e : OE H c) (h : Fin l) :
    apos e h.castSucc.succ = .inr (.inr (e,h)) := by simp [apos]

structure AnchorModel (H : SimpleGraph U) (c : U → Bool) (l : ℕ) (G : SimpleGraph V) where
  emb : AnchorV H c l ↪ V
  cap_adj : ∀ u : U, G.Adj (emb (.inl u)) (emb (.inr (.inl (c u))))
  seg_adj : ∀ (e : OE H c) (i : Fin (l+1)), G.Adj (emb (apos e i.castSucc)) (emb (apos e i.succ))

namespace AnchorModel
variable {H : SimpleGraph U} {c : U → Bool} {l : ℕ} {G : SimpleGraph V}

/-- An anchored model can be specified by complete edge paths and a jointly injective
    enumeration of all labels extracted from those paths. -/
def ofPaths' (old : U → V) (cap : Bool → V) (p : OE H c → Fin (l+2) → V)
    (hinj : Function.Injective (Sum.elim old (Sum.elim cap (fun t : OE H c × Fin l ↦ p t.1 t.2.castSucc.succ))))
    (hcap : ∀ u, G.Adj (old u) (cap (c u)))
    (hstart : ∀ e, p e 0 = old e.val.1) (hend : ∀ e, p e (Fin.last (l+1)) = old e.val.2)
    (hstep : ∀ (e : OE H c) (i : Fin (l+1)), G.Adj (p e i.castSucc) (p e i.succ)) :
    AnchorModel H c l G := by
  let f : AnchorV H c l → V := Sum.elim old (Sum.elim cap (fun t ↦ p t.1 t.2.castSucc.succ))
  refine ⟨⟨f, hinj⟩, hcap, ?_⟩
  have he (e : OE H c) (i : Fin (l+2)) : f (apos e i) = p e i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (hstart e).symm
    · refine Fin.lastCases ?_ (fun t ↦ ?_) j
      · rw [Fin.succ_last, apos_last]; exact (hend e).symm
      · rw [apos_interior]; rfl
  intro e i
  change G.Adj (f _) (f _)
  simpa only [he] using hstep e i

/-- Constructor using disjoint interiors, old vertices, and anchors, stated without any
    finite-set machinery. `hinner` permits deriving the injectivity of names from disjoint
    path footprints. -/
def ofPaths (old : U ↪ V) (cap : Bool ↪ V) (p : OE H c → Fin (l+2) → V)
    (hoc : ∀ u b, old u ≠ cap b)
    (hio : ∀ e (i:Fin l) u, p e i.castSucc.succ ≠ old u)
    (hic : ∀ e (i:Fin l) b, p e i.castSucc.succ ≠ cap b)
    (hinner : Function.Injective (fun t : OE H c × Fin l ↦ p t.1 t.2.castSucc.succ))
    (hcap : ∀ u, G.Adj (old u) (cap (c u)))
    (hstart : ∀ e, p e 0 = old e.val.1) (hend : ∀ e, p e (Fin.last (l+1)) = old e.val.2)
    (hstep : ∀ (e : OE H c) (i : Fin (l+1)), G.Adj (p e i.castSucc) (p e i.succ)) :
    AnchorModel H c l G := by
  refine ofPaths' old cap p ?_ hcap hstart hend hstep
  intro a b he
  rcases a with a | a | ⟨e,i⟩ <;> rcases b with b | b | ⟨g,j⟩
  · exact congrArg Sum.inl (old.injective he)
  · exact False.elim (hoc a b he)
  · exact False.elim (hio g j a he.symm)
  · exact False.elim (hoc b a he.symm)
  · exact congrArg (Sum.inr ∘ Sum.inl) (cap.injective he)
  · exact False.elim (hic g j a he.symm)
  · exact False.elim (hio e i b he)
  · exact False.elim (hic e i b he)
  · exact congrArg (Sum.inr ∘ Sum.inr) (hinner he)
end AnchorModel
end Erdos571.CK
