import Submission.AnchoredScaffold

/-! # Elementary containment and realization maps for the upper transfer -/

namespace Erdos571Proof
namespace AnchoredUpper

open SimpleGraph

variable {A B V : Type*}

/-- Color-preserving ordinary copies lift functorially to anchored subdivisions. -/
theorem q_mono {J : SimpleGraph A} {H : SimpleGraph B}
    (c : J.Coloring Bool) (d : H.Coloring Bool) (e : Copy J H)
    (hc : ∀ v, d (e v) = c v) (k : ℕ) :
    AnchoredGraph.Q J c k ⊑ AnchoredGraph.Q H d k := by
  let f : AnchoredGraph.QVertex J c k → AnchoredGraph.QVertex H d k :=
    Sum.map id (Subdivision.mapVertex J c d e.toHom hc k)
  refine ⟨⟨⟨f, ?_⟩, Sum.map_injective.mpr ⟨Function.injective_id,
    Subdivision.mapVertex_injective J c d e.toHom hc e.injective k⟩⟩⟩
  rintro (a | x) (b | y) h
  · exact h.elim
  · cases y with
    | inl v => exact (hc v).trans h
    | inr z => exact h.elim
  · cases x with
    | inl v => exact (hc v).trans h
    | inr z => exact h.elim
  · exact (Subdivision.mapHom J c d e.toHom hc k).map_adj h

/-- Every finite colored graph is contained, color-preservingly, in a fixed
complete bipartite graph. Using `card A + 1` avoids degenerate part sizes. -/
theorem q_in_complete [Fintype A] (J : SimpleGraph A) (c : J.Coloring Bool) (k : ℕ) :
    AnchoredGraph.Q J c k ⊑
      AnchoredGraph.Q (completeBipartiteGraph (Fin (Fintype.card A + 1))
        (Fin (Fintype.card A + 1)))
        (CompleteBipartiteGraph.bicoloring _ _) k := by
  classical
  let num : A → Fin (Fintype.card A + 1) := fun a => (Fintype.equivFin A a).castSucc
  have hnum : Function.Injective num := (Fin.castSucc_injective _).comp (Fintype.equivFin A).injective
  let e : A → Fin (Fintype.card A + 1) ⊕ Fin (Fintype.card A + 1) := fun a =>
    if c a then .inr (num a) else .inl (num a)
  have he : Function.Injective e := by
    intro a b hab
    have h : num a = num b := by
      have hh := congrArg (Sum.elim id id) hab
      simpa only [e, apply_ite, Sum.elim_inl, Sum.elim_inr, ite_self, id_eq] using hh
    exact hnum h
  let E : Copy J (completeBipartiteGraph (Fin (Fintype.card A + 1))
      (Fin (Fintype.card A + 1))) :=
    ⟨⟨e, by
      intro a b hab
      have hn := c.valid hab
      cases ha : c a <;> cases hb : c b <;> simp_all [e]⟩, he⟩
  apply q_mono c (CompleteBipartiteGraph.bicoloring _ _) E _ k
  intro a
  change (e a).isRight = c a
  cases ha : c a <;> simp [e, ha]

/-- Realize Q using two anchors, injective branch vertices, and globally private
replacement paths. No compatibility with nonedges is required. -/
theorem q_of_private_paths (J : SimpleGraph A) (c : J.Coloring Bool) {k : ℕ}
    (hk : 0 < k) (G : SimpleGraph V) (anchor : Bool → V) (branch : A → V)
    (paths : Subdivision.OrientedEdge J c → Path G k)
    (ha : Function.Injective anchor) (hb : Function.Injective branch)
    (hab : ∀ a b, anchor a ≠ branch b)
    (hanchor : ∀ a, G.Adj (anchor (c a)) (branch a))
    (hfirst : ∀ e, (paths e).initial = branch e.val.1)
    (hlast : ∀ e, (paths e).terminal = branch e.val.2)
    (hia : ∀ e (i : Fin (k - 1)) a, paths e ⟨i.val + 1, by omega⟩ ≠ anchor a)
    (hib : ∀ e (i : Fin (k - 1)) b, paths e ⟨i.val + 1, by omega⟩ ≠ branch b)
    (hprivate : ∀ e e', e ≠ e' → ∀ i j : Fin (k - 1),
      paths e ⟨i.val + 1, by omega⟩ ≠ paths e' ⟨j.val + 1, by omega⟩) :
    AnchoredGraph.Q J c k ⊑ G := by
  let f : AnchoredGraph.QVertex J c k → V
    | .inl a => anchor a
    | .inr (.inl b) => branch b
    | .inr (.inr (e, i)) => paths e ⟨i.val + 1, by omega⟩
  have hf : Function.Injective f := by
    rintro (a | (b | ⟨e, i⟩)) (a' | (b' | ⟨e', j⟩)) h
    · exact congrArg Sum.inl (ha h)
    · exact (hab a b' h).elim
    · exact (hia e' j a h.symm).elim
    · exact (hab a' b h.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (hb h)
    · exact (hib e' j b h.symm).elim
    · exact (hia e i a' h).elim
    · exact (hib e i b' h).elim
    · by_cases he : e = e'
      · subst e'
        have hi : i = j := by
          apply Fin.ext
          have hh := congrArg Fin.val ((paths e).injective h)
          dsimp at hh
          omega
        subst j
        rfl
      · exact (hprivate e e' he i j h).elim
  have hpath (e : Subdivision.OrientedEdge J c) (i : Fin (k + 1)) :
      f (AnchoredGraph.Q.pathVertex J c k e i) = paths e i := by
    by_cases hi : i.val = 0
    · have he : i = 0 := Fin.ext hi
      subst i
      rw [AnchoredGraph.Q.pathVertex_zero]
      exact (hfirst e).symm
    · by_cases hil : i.val = k
      · have he : i = Fin.last k := Fin.ext hil
        subst i
        rw [AnchoredGraph.Q.pathVertex_last J c k hk]
        exact (hlast e).symm
      · let j : Fin (k - 1) := ⟨i.val - 1, by omega⟩
        have he : i = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [he, AnchoredGraph.Q.pathVertex_inner]
  apply AnchoredScaffold.isContained_of_pathVertex J c k G f hf
  · exact hanchor
  · intro e i
    rw [hpath, hpath]
    exact (paths e).adj i

end AnchoredUpper
end Erdos571Proof
