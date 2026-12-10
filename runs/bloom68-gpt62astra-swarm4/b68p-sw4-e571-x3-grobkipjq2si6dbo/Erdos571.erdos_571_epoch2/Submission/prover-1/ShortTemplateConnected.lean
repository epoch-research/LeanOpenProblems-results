import Submission.ShortTemplateCount

/-!
# Connectivity of short templates and their rooted powers

Old walks lift by following the replacement chain of each edge. Every wire is
on such a chain, and each pole is attached to an old private of its color.
In a positive rooted power, a walk from a common root can be mapped into any petal.
-/

namespace Erdos571

open SimpleGraph

namespace ShortTemplate

variable {r a : ℕ} (T : SimpleGraph (Vtx r a)) (L : ℕ) (side : Vtx r a → Bool)

/-- Every position on a replacement chain is reachable from its left end. -/
private theorem reachable_chain (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (e : T.edgeSet) (j : Fin (L+1)) :
    (graph T L side).Reachable (old (rlLeft T side e)) (chain T L side e j) := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih => exact ih.trans (chain_step_adj T L side hside e i).reachable

/-- The old endpoints of an edge are joined by its chain, in either orientation. -/
private theorem old_reachable_of_adj (hL : 0 < L)
    (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) {u v : Vtx r a} (huv : T.Adj u v) :
    (graph T L side).Reachable (old u) (old v) := by
  let e : T.edgeSet := ⟨s(u, v), huv⟩
  have hc := reachable_chain T L side hside e (Fin.last L)
  rw [chain_last T L side hL] at hc
  have he : s(rlLeft T side e, rlRight T side e) = s(u, v) := by
    have hp : s(e.val.out.1, e.val.out.2) = s(u, v) := e.val.out_eq
    by_cases hb : side e.val.out.1 = true
    · simpa only [rlLeft, rlRight, if_pos hb] using Sym2.eq_swap.trans hp
    · simpa only [rlLeft, rlRight, if_neg hb] using hp
  rcases Sym2.eq_iff.mp he with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · simpa only [hl, hr] using hc
  · simpa only [hl, hr] using hc.symm

private theorem old_reachable (hL : 0 < L)
    (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v) {u v : Vtx r a} (h : T.Reachable u v) :
    (graph T L side).Reachable (old u) (old v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons hadj _ ih => exact (old_reachable_of_adj T L side hL hside hadj).trans ih

/-- Old vertices are mutually reachable; the spokes and chains attach all remaining vertices. -/
theorem graph_preconnected (hL : 0 < L) (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (hT : T.Preconnected) (hpriv : Function.Surjective (fun v : Fin a => side (.inr v))) :
    (graph T L side).Preconnected := by
  have attach (x : Raw T L) : ∃ u : Vtx r a, (graph T L side).Reachable (old u) x := by
    rcases x with (u | b) | (v | ⟨e, i⟩)
    · exact ⟨.inl u, .rfl⟩
    · obtain ⟨v, rfl⟩ := hpriv b
      exact ⟨.inr v, (ends_adj T L side hside (.inr v)).reachable.symm⟩
    · exact ⟨.inr v, .rfl⟩
    · refine ⟨rlLeft T side e, ?_⟩
      change (graph T L side).Reachable _ (wire e i)
      rw [← chain_middle T L side e i]
      exact reachable_chain T L side hside e _
  intro x y
  obtain ⟨u, hu⟩ := attach x
  obtain ⟨v, hv⟩ := attach y
  exact hu.symm.trans ((old_reachable T L side hL hside (hT u v)).trans hv)

/-- Renumbering the roots and privates preserves preconnectedness of the short template. -/
theorem normGraph_preconnected (hL : 0 < L) (hside : ∀ ⦃u v⦄, T.Adj u v → side u ≠ side v)
    (hT : T.Preconnected) (hpriv : Function.Surjective (fun v : Fin a => side (.inr v))) :
    (normGraph T L side).Preconnected :=
  (Iso.map (normEq T L) (graph T L side)).preconnected_iff.mp
    (graph_preconnected T L side hL hside hT hpriv)

end ShortTemplate

/-- Nonempty petals of a preconnected template with a common root form a preconnected power. -/
theorem rootedPower_preconnected {r a : ℕ} (T : SimpleGraph (Fin r ⊕ Fin a)) (t : ℕ)
    (hT : T.Preconnected) (hr : 0 < r) (ht : 0 < t) : (rootedPower T t).Preconnected := by
  let root : Fin r := ⟨0, hr⟩
  have reach (x : PetalV r a t) : (rootedPower T t).Reachable (.inl root) x := by
    rcases x with u | ⟨i, v⟩
    · exact (hT (.inl root) (.inl u)).map (petalInclCopy T (⟨0, ht⟩ : Fin t)).toHom
    · exact (hT (.inl root) (.inr v)).map (petalInclCopy T i).toHom
  exact fun x y => (reach x).symm.trans (reach y)

end Erdos571
