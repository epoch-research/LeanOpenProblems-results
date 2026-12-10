import FormalConjecturesUtil

/-!
# Matching colors on partial transversals

A maximal set of pairwise compatible points yields a digit for which every point
in the domain has a color match on a transversal.
-/

namespace Erdos595.Mask

/-- A partial transversal omitting a digit can be chosen so that each point of `D`
at that digit matches one of its points in some transversal of `D`. -/
theorem transversal_match {X A C : Type*} (D : Set X) (digit : X → A)
    (color : Set X → X → C) (big : ∀ f : A → C, ¬ Function.Injective f) :
    ∃ (P : Set X) (a : A), P ⊆ D ∧ Set.InjOn digit P ∧
      (∀ x ∈ P, digit x ≠ a) ∧ ∀ z ∈ D, digit z = a →
        ∃ q ∈ P, ∃ U : Set X, U ⊆ D ∧ Set.InjOn digit U ∧ q ∈ U ∧ z ∈ U ∧
          color U q = color U z := by
  classical
  -- Compatible points have distinct digits and never match in a common transversal.
  let R (x y : X) : Prop := digit x ≠ digit y ∧
    ∀ U : Set X, U ⊆ D → Set.InjOn digit U → x ∈ U → y ∈ U → color U x ≠ color U y
  let S : Set (Set X) := {s | s ⊆ D ∧ s.Pairwise R}
  obtain ⟨P, hP⟩ : ∃ P, Maximal (· ∈ S) P := by
    apply zorn_subset S
    intro c hc hchain
    exact ⟨⋃₀ c, ⟨Set.sUnion_subset (fun s hs => (hc hs).1),
      hchain.pairwise_sUnion.mpr (fun s hs => (hc hs).2)⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨hPD, hR⟩ : P ⊆ D ∧ P.Pairwise R := hP.prop
  have hd : Set.InjOn digit P := by
    apply Set.injOn_iff_pairwise_ne.mpr
    intro x hx y hy hxy
    exact (hR hx hy hxy).1
  -- In particular, `P` itself witnesses that its points have distinct colors.
  have hC : Set.InjOn (color P) P := by
    apply Set.injOn_iff_pairwise_ne.mpr
    intro x hx y hy hxy
    exact (hR hx hy hxy).2 P hPD hd hx hy
  obtain ⟨a, ha⟩ : ∃ a : A, ∀ x ∈ P, digit x ≠ a := by
    by_contra! hall
    choose f hfP hf using hall
    apply big (fun b => color P (f b))
    intro b b' hbb'
    exact (hf b).symm.trans ((congrArg digit (hC (hfP b) (hfP b') hbb')).trans (hf b'))
  refine ⟨P, a, hPD, hd, ha, ?_⟩
  intro z hz hza
  -- Without a match we could insert `z` into the maximal compatible set.
  by_contra hn
  have hinsert : insert z P ∈ S := by
    refine ⟨Set.insert_subset hz hPD, hR.insert ?_⟩
    intro q hq _
    have hqz : R q z :=
      ⟨fun h => ha q hq (h.trans hza), fun U hUD hi hqU hzU he =>
        hn ⟨q, hq, U, hUD, hi, hqU, hzU, he⟩⟩
    exact ⟨⟨hqz.1.symm, fun U hUD hi hzU hqU => (hqz.2 U hUD hi hqU hzU).symm⟩, hqz⟩
  exact ha z (hP.mem_of_prop_insert hinsert) hza

end Erdos595.Mask
