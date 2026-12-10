import Submission.Erdos571Orient
import Submission.AnchorGraph

/-! # Connectivity under subdivision and anchoring

A connected diagram stays connected when each edge is replaced by a path and
new vertices are attached to the result. Only the existence of the steps and
vertex cover are needed here, so the lemmas do not depend on the particular
indexing of oriented edges used by the diagram constructor.
-/

open SimpleGraph
namespace Erdos571.Connect

/-- A vertex at any index of a finite path is reachable from the first vertex. -/
theorem along {W : Type*} {G : SimpleGraph W} (k : ℕ) (p : Fin (k+1) → W)
    (h : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)) (i : Fin (k+1)) :
    G.Reachable (p 0) (p i) := by
  refine Fin.induction ?_ ?_ i
  · exact Reachable.refl _
  · intro t ih; exact ih.trans (h t).reachable

/-- A vertex map taking every edge to a reachable pair preserves reachability. -/
theorem image_reachable {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W} (f : V → W)
    (h : ∀ ⦃u v⦄, H.Adj u v → G.Reachable (f u) (f v)) {u v : V}
    (huv : H.Reachable u v) : G.Reachable (f u) (f v) := by
  obtain ⟨w⟩ := huv
  induction w with
  | nil => exact Reachable.refl _
  | cons a _ ih => exact (h a).trans ih

/-- A preconnected diagram plus pendant paths covers one connected component. -/
theorem preconnected_of_cover {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (f : V → W) (hH : H.Preconnected)
    (edges : ∀ ⦃v w⦄, H.Adj v w → G.Reachable (f v) (f w))
    (cover : ∀ z, ∃ v, G.Reachable (f v) z) : G.Preconnected := by
  intro x y
  obtain ⟨u,hu⟩ := cover x
  obtain ⟨v,hv⟩ := cover y
  exact (hu.symm.trans (image_reachable f edges (hH u v))).trans hv

/-- Two adjacent free vertices ensure each color appears on a free vertex. -/
theorem free_each_color {R A : Type*} {T : SimpleGraph (R ⊕ A)} {c : R ⊕ A → Bool}
    (hc : ∀ ⦃u v⦄, T.Adj u v → c u ≠ c v) (he : ∃ a b : A, T.Adj (.inr a) (.inr b))
    (q : Bool) : ∃ a : A, c (.inr a) = q := by
  obtain ⟨a,b,h⟩ := he
  have hn := hc h
  by_cases ha : c (.inr a) = q
  · exact ⟨a,ha⟩
  · refine ⟨b,?_⟩; revert hn ha; cases q <;> cases c (.inr a) <;> cases c (.inr b) <;> decide

/-- Connectivity criterion for a subdivision.  The only extra vertices allowed
are additional vertices directly attached to at least one old vertex. -/
theorem routed_preconnected {V E W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (k : ℕ) (src dst : E → V) (f : V → W) (p : E → Fin (k+1) → W)
    (hH : H.Preconnected)
    (hp0 : ∀ e, p e 0 = f (src e)) (hp1 : ∀ e, p e (Fin.last k) = f (dst e))
    (steps : ∀ e, ∀ i : Fin k, G.Adj (p e i.castSucc) (p e i.succ))
    (edges : ∀ ⦃u v⦄, H.Adj u v → ∃ e,
      (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u))
    (cover : ∀ w, (∃ v, f v = w) ∨ (∃ e i, p e i = w) ∨ (∃ v, G.Adj (f v) w)) :
    G.Preconnected := by
  apply preconnected_of_cover f hH
  · intro u v huv
    obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := edges huv
    · simpa only [hp0,hp1] using along k (p e) (steps e) (Fin.last k)
    · simpa only [hp0,hp1] using (along k (p e) (steps e) (Fin.last k)).symm
  · intro w
    rcases cover w with ⟨v, rfl⟩ | ⟨e,i,rfl⟩ | ⟨v,h⟩
    · exact ⟨v,Reachable.refl _⟩
    · exact ⟨src e, hp0 e ▸ along k (p e) (steps e) i⟩
    · exact ⟨v,h.reachable⟩

open AnchorGraph
variable {R A : Type*} (T : SimpleGraph (R ⊕ A)) (c : R ⊕ A → Bool) (k : ℕ)

/-- Every old edge is represented by a correctly oriented label. -/
theorem exists_oriented (hc : Proper T c) {u v : R ⊕ A} (huv : T.Adj u v) :
    ∃ e : OE T c, (e.val.1 = u ∧ e.val.2 = v) ∨ (e.val.1 = v ∧ e.val.2 = u) := by
  by_cases h : c u = false
  · exact ⟨⟨(u,v),huv,h⟩,Or.inl ⟨rfl,rfl⟩⟩
  · have hv : c v = false := by
      have hn := hc huv
      revert h hn; cases c u <;> cases c v <;> decide
    exact ⟨⟨(v,u),huv.symm,hv⟩,Or.inr ⟨rfl,rfl⟩⟩

/-- Subdividing old edges preserves connectivity, and both new apexes meet the
old diagram because both colors are represented by old nonroots. -/
theorem anchored_preconnected (hc : Proper T c) (hT : T.Preconnected)
    (he : ∃ a b : A, T.Adj (.inr a) (.inr b)) : (graph T c k).Preconnected := by
  apply routed_preconnected (k+1) (fun e : OE T c => e.val.1) (fun e => e.val.2) (old T c k)
    (atStep T c k) hT (atStep_zero T c k) (atStep_last T c k) (adj_step T c k) (fun {_ _} hh => exists_oriented T c hc hh)
  rintro ((b|r)|(a|⟨e,i⟩))
  · obtain ⟨a,h⟩ := free_each_color hc he b
    refine Or.inr (Or.inr ⟨.inr a,?_⟩)
    exact h ▸ (adj_spoke T c k a).symm
  · exact Or.inl ⟨.inl r,rfl⟩
  · exact Or.inl ⟨.inr a,rfl⟩
  · exact Or.inr (Or.inl ⟨e,i.succ.castSucc,atStep_inner ..⟩)

/-- A free--free edge of the old graph yields a free--free edge after subdivision. -/
theorem anchored_free_edge (hc : Proper T c) (he : ∃ a b : A, T.Adj (.inr a) (.inr b)) :
    ∃ a b : NewFree T c k, (graph T c k).Adj (.inr a) (.inr b) := by
  obtain ⟨a,b,h⟩ := he
  obtain ⟨e,i,j,hi,hj⟩ : ∃ (e : OE T c) (i j : A), e.val.1 = .inr i ∧ e.val.2 = .inr j := by
    obtain ⟨e,hw|hw⟩ := exists_oriented T c hc h
    · exact ⟨e,a,b,hw⟩
    · exact ⟨e,b,a,hw⟩
  cases k with
  | zero =>
    refine ⟨.inl i,.inl j,?_⟩
    have hh := adj_step T c 0 e 0
    change (graph T c 0).Adj (old T c 0 e.val.1) (old T c 0 e.val.2) at hh
    simpa only [hi,hj,old] using hh
  | succ k =>
    refine ⟨.inl i,.inr (e,0),?_⟩
    have hh := adj_step T c (k+1) e 0
    change (graph T c (k+1)).Adj (old T c (k+1) e.val.1) (atStep T c (k+1) e (0 : Fin (k+1)).succ.castSucc) at hh
    simpa only [hi,old,atStep_inner,mid] using hh

private lemma atStep_eq_root {e : OE T c} {i : Fin (k+2)} {z : NewRoot R}
    (h : atStep T c k e i = .inl z) :
    (i.val = 0 ∧ ∃ r : R, e.val.1 = .inl r) ∨ (i.val = k+1 ∧ ∃ r : R, e.val.2 = .inl r) := by
  unfold atStep at h
  split_ifs at h with hz hl
  · left; refine ⟨hz,?_⟩
    cases he : e.val.1 with
    | inl r => exact ⟨r,rfl⟩
    | inr a => simp [he,old] at h
  · right; refine ⟨hl,?_⟩
    cases he : e.val.2 with
    | inl r => exact ⟨r,rfl⟩
    | inr a => simp [he,old] at h
  · cases h

/-- The two-apex operation preserves independence of the root set, including
in the length-one case in which a path has no internal subdivision vertices. -/
theorem anchored_independent (hr : ∀ u v : R, ¬T.Adj (.inl u) (.inl v))
    (u v : NewRoot R) : ¬(graph T c k).Adj (.inl u) (.inl v) := by
  have no_step (e : OE T c) (i : Fin (k+1)) (u v : NewRoot R)
      (hu : atStep T c k e i.castSucc = .inl u) (hv : atStep T c k e i.succ = .inl v) : False := by
    rcases atStep_eq_root T c k hu with h|h <;> rcases atStep_eq_root T c k hv with g|g
    · have := g.1; simp at this
    · obtain ⟨a,ha⟩ := h.2
      obtain ⟨b,hb⟩ := g.2
      exact hr a b (ha ▸ hb ▸ e.property.1)
    · have := g.1; simp at this
    · have hz := h.1; have hw := g.1; simp at hz hw; omega
  intro h
  rcases (adj_iff T c k).mp h with ⟨a|⟨e,i⟩,hs⟩
  · rcases Sym2.eq_iff.mp hs with ⟨_,z⟩|⟨_,z⟩ <;> cases z
  · rcases Sym2.eq_iff.mp hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> exact no_step e i _ _ h₁ h₂

end Erdos571.Connect
