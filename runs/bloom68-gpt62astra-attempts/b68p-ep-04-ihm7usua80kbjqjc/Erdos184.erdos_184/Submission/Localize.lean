import Submission.Interface
import Submission.LocalizeCycle
import Submission.LocalizeNeighborhood

/-! Conditional localization by fixed-end Pósa rotations of a longest path.
The instances for vertex equality and the edge finset are parameters so that
`localize` works with either computable instances or those supplied by `classical`. -/

namespace EG
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Support formulation of localization. Weights at isolated vertices need not
obey any bounds, and nonnegativity suffices for the lower bound. -/
theorem localize_of_support (G : SimpleGraph V) [Fintype G.edgeSet] (U : Finset V) (w : V → ℝ)
    (hE : G.edgeFinset.Nonempty) (hU : G.support ⊆ U)
    (hw : ∀ a ∈ G.support, 0 ≤ w a ∧ w a < 1) :
    (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 1 ≤ ∑ x ∈ p.support.toFinset, w x) ∨
    ∃ S W : Finset V, S.Nonempty ∧ S ⊆ W ∧ W ⊆ U ∧
      (∀ a ∈ S, ∀ b, G.Adj a b → b ∈ W) ∧ W.card ≤ 3 * S.card ∧ (∑ x ∈ S, w x) < 1 := by
  obtain ⟨P, hp⟩ := Localization.exists_longest hE
  rcases hp.heavy_or_light w (fun a ha => hw a (G.mem_support.mpr ha)) with cycle | light
  · exact Or.inl cycle
  · obtain ⟨W, hSW, hWU, hN, hcard⟩ := hp.small_neighborhood U hU
    exact Or.inr ⟨Localization.ends G P, W, hp.ends_nonempty, hSW, hWU, hN, hcard, light⟩

/-- Either a simple cycle has weight at least one, or some nonempty set of
weight less than one has its entire closed neighborhood in a set at most
three times its size, inside `U`. -/
theorem localize (G : SimpleGraph V) [Fintype G.edgeSet] (U : Finset V) (w : V → ℝ)
    (hE : G.edgeFinset.Nonempty) (hU : ∀ e ∈ G.edgeFinset, ∀ v ∈ e, v ∈ U)
    (hpos : ∀ v, 0 < w v) (hlt : ∀ v, (∃ b, G.Adj v b) → w v < 1) :
    (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 1 ≤ ∑ x ∈ p.support.toFinset, w x) ∨
    ∃ S W : Finset V, S.Nonempty ∧ S ⊆ W ∧ W ⊆ U ∧
      (∀ a ∈ S, ∀ b, G.Adj a b → b ∈ W) ∧ W.card ≤ 3 * S.card ∧ (∑ x ∈ S, w x) < 1 := by
  apply localize_of_support G U w hE
  · intro a ha
    obtain ⟨b, hab⟩ := G.mem_support.mp ha
    exact hU s(a,b) (mem_edgeFinset.mpr (G.mem_edgeSet.mpr hab)) a (Sym2.mem_mk_left a b)
  · intro a ha; exact ⟨(hpos a).le, hlt a (G.mem_support.mp ha)⟩

end EG
