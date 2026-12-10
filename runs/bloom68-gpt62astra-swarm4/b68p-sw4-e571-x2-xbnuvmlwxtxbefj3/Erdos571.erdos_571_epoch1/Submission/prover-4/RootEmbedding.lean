import Submission.RootTemplate
import Submission.CorridorLayout

/-! Place the power of a grown rooted template in the guarded subdivision of its old power. -/

namespace Erdos571.RootTemplate

open Function SimpleGraph Corridor

variable (P : RootTemplate)

/-- Keep the old vertex, tagged with its side. -/
private def onSide {t : ℕ} (v : P.V t) : P.Side t false ⊕ P.Side t true :=
  if h : P.color v = false then .inl ⟨v, h⟩ else .inr ⟨v, Bool.ne_false_iff.mp h⟩

private theorem onSide_injective {t : ℕ} : Injective (onSide P (t := t)) := by
  apply LeftInverse.injective (g := Sum.elim Subtype.val Subtype.val)
  intro v
  unfold onSide
  split <;> rfl

/-- The oriented edge of the old power represented by edge `e` in wing `i`. -/
private def wingEdge {t : ℕ} (i : Fin t) (e : P.E) : EdgeIdx (P.rel t) :=
  ⟨(⟨wing i (P.l e), by simp [P.side_l]⟩, ⟨wing i (P.h e), by simp [P.side_h]⟩), by
    change (P.graph t).Adj (wing i (P.l e)) (wing i (P.h e))
    refine ⟨?_, Or.inl ⟨i, e, rfl, rfl⟩⟩
    intro heq
    simpa [P.side_l, P.side_h] using congrArg (P.color (t := t)) heq⟩

private theorem wingEdge_eq_iff {t : ℕ} (i i' : Fin t) (e e' : P.E) :
    wingEdge P i e = wingEdge P i' e' ↔ i = i' ∧ e = e' := by
  constructor
  · intro h
    have hl : wing i (P.l e) = wing i' (P.l e') :=
      congrArg (fun a : EdgeIdx (P.rel t) => a.val.1.val) h
    have hh : wing i (P.h e) = wing i' (P.h e') :=
      congrArg (fun a : EdgeIdx (P.rel t) => a.val.2.val) h
    have he : e = e' := P.inj (Prod.ext
      (by simpa using congrArg (P.forget (t := t)) hl)
      (by simpa using congrArg (P.forget (t := t)) hh))
    subst e'
    refine ⟨?_, rfl⟩
    rcases P.nonroot e with ⟨u, hu⟩ | ⟨u, hu⟩
    · simpa [hu] using hl
    · simpa [hu] using hh
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Map both sorts of old vertices by color and give each wing edge its own model path. -/
private def placeVertex (k t : ℕ) : P.NextR ⊕ Fin t × P.NextU k → ModelVerts k (P.rel t)
  | .inl (.inl s) => .inl s
  | .inl (.inr r) => .inr (.inl (onSide P (.inl r)))
  | .inr (i, .inl u) => .inr (.inl (onSide P (.inr (i, u))))
  | .inr (i, .inr (e, j)) => .middle (wingEdge P i e) j

private theorem placeVertex_injective (k t : ℕ) : Injective (placeVertex P k t) := by
  rintro ((s | r) | ⟨i, u | ⟨e, j⟩⟩) ((s' | r') | ⟨i', u' | ⟨e', j'⟩⟩) h
  all_goals
    simp [placeVertex, ModelVerts.middle, (onSide_injective P).eq_iff,
      wingEdge_eq_iff, and_assoc] at h ⊢ <;> exact h

private theorem place_old {k t : ℕ} (i : Fin t) (v : P.R ⊕ P.U) :
    placeVertex P k t (wing i (P.old v)) = .inr (.inl (onSide P (wing i v))) := by
  cases v <;> rfl

private theorem place_segVert {k t : ℕ} (hk : 1 ≤ k) (i : Fin t) (e : P.E) (j : Fin (k+1)) :
    placeVertex P k t (wing i (P.segVert e j)) = pathVert (wingEdge P i e) j := by
  by_cases h0 : j.val = 0
  · rw [show j = 0 from Fin.ext h0, pathVert_zero]
    simp [segVert, place_old, onSide, P.side_l, ModelVerts.left, wingEdge]
  by_cases he : j.val = k
  · rw [show j = Fin.last k from Fin.ext he, pathVert_last hk]
    simp [segVert, Nat.ne_of_gt hk, place_old, onSide, P.side_h, ModelVerts.right, wingEdge]
  · simp only [segVert, pathVert, h0, he, ↓reduceDIte]
    rfl

private theorem place_guard_adj {k t : ℕ} (v : P.V t) :
    (guardGraph k (P.rel t)).Adj (.inl (P.color v)) (.inr (.inl (onSide P v))) := by
  cases h : P.color v with
  | false => simpa [onSide, h] using (guardGraph_hubL (k := k) (R := P.rel t) ⟨v, h⟩)
  | true => simpa [onSide, h] using (guardGraph_hubR (k := k) (R := P.rel t) ⟨v, h⟩)

private theorem place_ends_adj {k t : ℕ} (hk : 1 ≤ k) (i : Fin t) (d : P.NextE k) :
    (guardGraph k (P.rel t)).Adj (placeVertex P k t (wing i (P.fstEnd d)))
      (placeVertex P k t (wing i (P.sndEnd d))) := by
  rcases d with u | ⟨e, j⟩
  · exact place_guard_adj P (wing i (.inr u))
  · change (guardGraph k (P.rel t)).Adj (placeVertex P k t (wing i (P.segVert e j.castSucc)))
      (placeVertex P k t (wing i (P.segVert e j.succ)))
    rw [place_segVert P hk, place_segVert P hk]
    exact guardGraph_step (wingEdge P i e) j

/-- The grown power has an ordinary copy in the guarded length-`k` subdivision of its
old power viewed as a relation between its color classes. -/
theorem grow_contained (P : RootTemplate) (k : ℕ) (hk : 1 ≤ k) (law : P.NextLaws k) (t : ℕ) :
    (P.grow k law).graph t ⊑ Erdos571.Corridor.guardGraph k (P.rel t) := by
  have oriented (i : Fin t) (d : P.NextE k) :
      (guardGraph k (P.rel t)).Adj (placeVertex P k t (wing i (P.nextL k d)))
        (placeVertex P k t (wing i (P.nextH k d))) := by
    have h := place_ends_adj P hk i d
    cases hs : P.nextSide k (P.fstEnd d) with
    | false => simpa [nextL, nextH, hs] using h
    | true => simpa [nextL, nextH, hs] using h.symm
  refine ⟨⟨⟨placeVertex P k t, ?_⟩, placeVertex_injective P k t⟩⟩
  intro v w hvw
  rcases hvw.2 with ⟨i, d, rfl, rfl⟩ | ⟨i, d, rfl, rfl⟩
  · exact oriented i d
  · exact (oriented i d).symm

end Erdos571.RootTemplate
