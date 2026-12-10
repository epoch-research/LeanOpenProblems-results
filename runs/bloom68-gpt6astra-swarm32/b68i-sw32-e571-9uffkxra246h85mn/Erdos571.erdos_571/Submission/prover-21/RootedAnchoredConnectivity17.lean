import Submission.RootedAnchored
import Submission.AnchoredConnectivity

/-!
# Connectivity and surviving colors for the rooted anchored operation

The graph and roots are the canonical `RootedAnchored.graph` and
`RootedAnchored.rootSet`; this file does not introduce another graph definition.
The subdivision reachability argument is reused from `AnchoredConnectivity`.
No finiteness, root-independence, or positivity assumption on `k` is needed.
-/

open SimpleGraph
open scoped Fin.NatCast

namespace Erdos571.RootedAnchored

variable {A B : Type*}

/-- The canonical rooted operation contains every replacement-path segment. -/
theorem hasCoreEdges (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    AnchoredPaths.HasCoreEdges F k (graph F R k) where
  direct := by
    intro hk a b hab
    exact ⟨by simp, Or.inl ⟨hk, hab⟩⟩
  first := by
    intro e i hi
    exact ⟨by simp, Or.inl ⟨rfl, hi⟩⟩
  last := by
    intro e i hi
    exact ⟨by simp, Or.inl ⟨rfl, hi⟩⟩
  middle := by
    intro e i j hij
    refine ⟨?_, Or.inl ⟨rfl, hij⟩⟩
    intro h
    have hi : i = j := (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2
    have := congrArg Fin.val hi
    omega

/-- An old left nonroot is still attached to the left anchor. -/
theorem adj_left_anchor (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (a : A) (ha : Sum.inl a ∉ R) :
    (graph F R k).Adj (.inl (.inl a)) (.inr (.inl false)) :=
  ⟨by simp, Or.inl ha⟩

/-- An old right nonroot is still attached to the right anchor. -/
theorem adj_right_anchor (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (b : B) (hb : Sum.inr b ∉ R) :
    (graph F R k).Adj (.inl (.inr b)) (.inr (.inl true)) :=
  ⟨by simp, Or.inl hb⟩

/-- Connectivity with explicit choices of an old nonroot on each side. -/
theorem connected_of_nonroots (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (hF : F.Preconnected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (a : A) (b : B) (ha : Sum.inl a ∉ R) (hb : Sum.inr b ∉ R) :
    (graph F R k).Connected :=
  (hasCoreEdges F R k).connected hF hA hB a b
    (adj_left_anchor F R k a ha) (adj_right_anchor F R k b hb)

/-- The root-aware anchored graph is connected for every `k`, including zero. -/
theorem connected (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hleft : ∃ a : A, Sum.inl a ∉ R) (hright : ∃ b : B, Sum.inr b ∉ R) :
    (graph F R k).Connected := by
  obtain ⟨a, ha⟩ := hleft
  obtain ⟨b, hb⟩ := hright
  exact connected_of_nonroots F R k hF.preconnected hA hB a b ha hb

/-- The graph module's roots agree with the compatibility module's roots. -/
theorem rootSet_eq_roots (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    rootSet F R k = roots F R k := rfl

/-- Both colors occur among new nonroots; connectivity supplies a cross-edge. -/
theorem nonroots_both_colors_of_nonroots
    (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (hF : F.Preconnected) (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (a : A) (b : B) (ha : Sum.inl a ∉ R) (hb : Sum.inr b ∉ R) :
    (∃ u : AnchoredPaths.Vertex F k,
      u ∉ rootSet F R k ∧ AnchoredPaths.color F k u = 0) ∧
    (∃ v : AnchoredPaths.Vertex F k,
      v ∉ rootSet F R k ∧ AnchoredPaths.color F k v = 1) := by
  let : Nonempty (AnchoredPaths.Edge F) :=
    AnchoredPaths.edge_nonempty_of_preconnected hF hA a b
  exact AnchoredPaths.nonroots_both_colors F R k a b ha hb

/-- The nonroot-on-each-color iteration invariant is preserved for every `k`. -/
theorem nonroots_both_colors
    (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (hF : F.Connected) (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hleft : ∃ a : A, Sum.inl a ∉ R) (hright : ∃ b : B, Sum.inr b ∉ R) :
    (∃ u : AnchoredPaths.Vertex F k,
      u ∉ rootSet F R k ∧ AnchoredPaths.color F k u = 0) ∧
    (∃ v : AnchoredPaths.Vertex F k,
      v ∉ rootSet F R k ∧ AnchoredPaths.color F k v = 1) := by
  obtain ⟨a, ha⟩ := hleft
  obtain ⟨b, hb⟩ := hright
  exact nonroots_both_colors_of_nonroots F R k hF.preconnected hA a b ha hb

/-- Bundled all-length preservation theorem for rooted anchored iteration. -/
theorem connected_and_nonroots_both_colors
    (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ)
    (hF : F.Connected)
    (hA : ∀ a a', ¬ F.Adj (.inl a) (.inl a'))
    (hB : ∀ b b', ¬ F.Adj (.inr b) (.inr b'))
    (hleft : ∃ a : A, Sum.inl a ∉ R) (hright : ∃ b : B, Sum.inr b ∉ R) :
    (graph F R k).Connected ∧
    (∃ u : AnchoredPaths.Vertex F k,
      u ∉ rootSet F R k ∧ AnchoredPaths.color F k u = 0) ∧
    (∃ v : AnchoredPaths.Vertex F k,
      v ∉ rootSet F R k ∧ AnchoredPaths.color F k v = 1) :=
  ⟨connected F R k hF hA hB hleft hright,
    nonroots_both_colors F R k hF hA hleft hright⟩

end Erdos571.RootedAnchored
