import Submission.Framework

/-! # Selection of one cone-enriching child in a well-ordered layer -/

namespace Erdos595.Solution
universe u x

/-- A copy with fixed vertex report and forward edge color.  Its points come
from a single section of the fibers: child equality is allowed, but forces
representative equality. -/
structure LayerCopySpec {U D C : Type u} (R : SimpleGraph U) (lay : Layer R D C)
    (X : Type x) (S : lay.L → Set X) (v : X → D) (col : X → X → C)
    (d : D) (m : C) (l : U → lay.L) (w : U → X) : Prop where
  mem : ∀ a, w a ∈ S (l a)
  profile : ∀ a, v (w a) = d
  adj : ∀ a b, lay.G.Adj (l a) (l b) ↔ R.Adj a b
  consistent : ∀ a b, l a = l b → w a = w b
  mono : ∀ a b, R.Adj a b → lay.ord.lt (l a) (l b) → col (w a) (w b) = m
  factors : ∃ h : lay.L → X, (∀ i, h i ∈ S i) ∧ ∀ a, w a = h (l a)

/-- The main child, earlier representatives, and catalog of copies used at
one layer of the cone construction. Unused catalog entries are unrestricted. -/
structure LayerSelection {U D C : Type u} (R : SimpleGraph U) (lay : Layer R D C)
    (X : Type x) (S : lay.L → Set X) (v : X → D) (col : X → X → C) where
  r : lay.L
  y : lay.L → X
  y_mem : ∀ i, y i ∈ S i
  w : D → C → U → X
  l : D → C → U → lay.L
  good : ∀ z ∈ S r, ∃ s : lay.L,
    lay.ord.lt s r ∧ lay.G.Adj s r ∧ v (y s) = v z ∧
    LayerCopySpec R lay X S v col (v z) (col (y s) z)
      (l (v z) (col (y s) z)) (w (v z) (col (y s) z))

/-- Choose a section by well-founded recursion. Whenever a point satisfying
`P` relative to the actual earlier choices is available, choose such a point. -/
private theorem priorSection {I : Type u} [LT I] [WellFoundedLT I] {X : Type x}
    (S : I → Set X) (hS : ∀ i, (S i).Nonempty)
    (P : (i : I) → ((j : I) → j < i → X) → X → Prop) :
    ∃ y : I → X, (∀ i, y i ∈ S i) ∧ ∀ i,
      (∃ z ∈ S i, P i (fun j _ => y j) z) → P i (fun j _ => y j) (y i) := by
  classical
  have pick (i : I) (p : (j : I) → j < i → X) :
      ∃ z ∈ S i, (∃ t ∈ S i, P i p t) → P i p z := by
    by_cases h : ∃ t ∈ S i, P i p t
    · obtain ⟨t, ht, hP⟩ := h
      exact ⟨t, ht, fun _ => hP⟩
    · obtain ⟨t, ht⟩ := hS i
      exact ⟨t, ht, fun h' => (h h').elim⟩
  let step (i : I) (p : (j : I) → j < i → X) : X := (pick i p).choose
  let y : I → X := wellFounded_lt.fix (C := fun _ : I => X) step
  have eqn (i : I) : y i = step i (fun j _ => y j) := wellFounded_lt.fix_eq step i
  refine ⟨y, ?_, ?_⟩
  · intro i
    rw [eqn i]
    exact (pick i _).choose_spec.1
  · intro i h
    rw [eqn i]
    exact (pick i _).choose_spec.2 h

/-- Choose the main child, a representative in every fiber, and a catalog
of copies with the required profiles and forward colors. -/
noncomputable def selectLayer {U D C : Type u} (R : SimpleGraph U)
    (hR : ∃ a b, R.Adj a b) (lay : Layer R D C) (X : Type x)
    (S : lay.L → Set X) (hS : ∀ i, (S i).Nonempty)
    (v : X → D) (col : X → X → C) : LayerSelection R lay X S v col := by
  classical
  apply Classical.choice
  let _ : LinearOrder lay.L := lay.ord
  let _ : WellFoundedLT lay.L := lay.wf
  -- Availability depends on the entire fibers, not on the section about to be chosen.
  let A (d : D) (m : C) : Prop := ∃ (k : U → lay.L) (w : U → X),
    LayerCopySpec R lay X S v col d m k w
  let hits (i : lay.L) (p : (j : lay.L) → j < i → X) (z : X) : Prop :=
    ∃ s, ∃ hs : s < i, lay.G.Adj s i ∧ v (p s hs) = v z ∧ A (v z) (col (p s hs) z)
  obtain ⟨y, hy, hfail⟩ := priorSection S hS (fun i p z => ¬ hits i p z)
  obtain ⟨k, d, m, hk, hd, hm⟩ := lay.rich (fun i => v (y i)) (fun i j => col (y i) (y j))
  have hav : A d m := by
    refine ⟨k, fun a => y (k a), ?_⟩
    exact { mem := fun a => hy (k a), profile := hd, adj := hk,
            consistent := fun _ _ e => congrArg y e, mono := hm,
            factors := ⟨y, hy, fun _ => rfl⟩ }
  -- If there is no main child then every chosen representative failed. But
  -- an actual edge of this copy gives a successful match at its later end.
  have hmain : ∃ i, ∀ z ∈ S i, hits i (fun j _ => y j) z := by
    by_contra hn
    have allfail (i : lay.L) : ¬ hits i (fun j _ => y j) (y i) := by
      apply hfail i
      by_contra hnobad
      apply hn
      refine ⟨i, fun z hz => ?_⟩
      by_contra hbad
      exact hnobad ⟨z, hz, hbad⟩
    have edge (a b : U) (hab : R.Adj a b) (hlt : k a < k b) : False := by
      apply allfail (k b)
      refine ⟨k a, hlt, (hk a b).2 hab, (hd a).trans (hd b).symm, ?_⟩
      simpa only [hd b, hm a b hab hlt] using hav
    obtain ⟨a, b, hab⟩ := hR
    rcases lt_trichotomy (k a) (k b) with hlt | heq | hgt
    · exact edge a b hab hlt
    · exact ((hk a b).2 hab).ne heq
    · exact edge b a hab.symm hgt
  -- `k` and `y ∘ k` are also harmless total defaults, so the construction
  -- needs no inhabitance hypotheses on the report and color types.
  have catalog (d' : D) (m' : C) : ∃ (l : U → lay.L) (w : U → X),
      A d' m' → LayerCopySpec R lay X S v col d' m' l w := by
    by_cases h : A d' m'
    · obtain ⟨l, w, hcopy⟩ := h
      exact ⟨l, w, fun _ => hcopy⟩
    · exact ⟨k, fun a => y (k a), fun h' => (h h').elim⟩
  choose l w hcopy using catalog
  obtain ⟨r, hr⟩ := hmain
  refine ⟨{ r := r, y := y, y_mem := hy, w := w, l := l, good := ?_ }⟩
  intro z hz
  obtain ⟨s, hlt, hsr, hprof, ha⟩ := hr z hz
  exact ⟨s, hlt, hsr, hprof, hcopy (v z) (col (y s) z) ha⟩

end Erdos595.Solution
