import Submission.Graph.PathCounting
import Submission.Graph.Constructions

namespace Erdos571Proof

open Finset SimpleGraph

noncomputable def Path.interior {V : Type*} {G : SimpleGraph V} {j : ℕ}
    (p : Path G j) : Finset V := by
  classical
  exact p.support \ {p.start, p.finish}

/-- A packing of many paths with common endpoints and disjoint interiors. -/
def Rich {V : Type*} (G : SimpleGraph V) (j M : ℕ) (x y : V) : Prop :=
  ∃ P : Finset (Path G j), M ≤ P.card ∧
    (∀ p ∈ P, p.start = x ∧ p.finish = y) ∧
    (P : Set (Path G j)).Pairwise (fun p q => Disjoint p.interior q.interior)

/-- Only subpaths actually occurring in the reservoir are counted. -/
def ShortBounded {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : Finset (Path G (k + 2))) (M : ℕ) : Prop := by
  classical
  exact ∀ len, 1 ≤ len → len ≤ k → ∀ offset (h : offset + len ≤ k + 2), ∀ x y,
    ((P.image (fun p => p.subpath offset len h)).filter
      (fun p => p.start = x ∧ p.finish = y)).card ≤ M

/-- A positive-density family with uniformly bounded short endpoint multiplicities. -/
def HasCleanPaths {V : Type*} [Fintype V] (G : SimpleGraph V) (k d : ℕ)
    (ε : ℝ) (M : ℕ) : Prop :=
  ∃ P : Finset (Path G (k + 2)),
    ε * (Fintype.card V : ℝ) * (d : ℝ) ^ (k + 2) ≤ (P.card : ℝ) ∧ ShortBounded P M

/-- Canonical specified coloring of a complete bipartite graph. -/
def completeColoring (s t : ℕ) :
    (completeBipartiteGraph (Fin s) (Fin t)).Coloring (Fin 2) :=
  Coloring.mk (Sum.elim (fun _ => 0) (fun _ => 1)) (by
    intro u v h
    cases u <;> cases v <;> simp_all)

abbrev TwoHubComplete (s t k : ℕ) :=
  B (completeBipartiteGraph (Fin s) (Fin t)) (completeColoring s t) k

open scoped Classical in
/-- The precise rich-pair forcing contract needed by recursive path cleaning.
All density comparisons are integral. -/
def RichForcing {U : Type*} (H : SimpleGraph U) (k K : ℕ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ f : ℕ, 2 ≤ f →
    ∃ M A : ℕ, 1 ≤ M ∧
      ∀ n d : ℕ, 1 ≤ d → ∀ G : SimpleGraph (Fin n), ∀ _ : DecidableRel G.Adj,
        (∀ v, G.degree v ≤ K * d) →
        ∀ (v : Fin n) (X Y : Finset (Fin n)),
          X ⊆ G.neighborFinset v → A ≤ X.card →
          d ^ (j - 1) ≤ f ^ 2 * Y.card →
          (∀ x ∈ X, Y.card ≤ f ^ 2 * (Y.filter (Rich G j M x)).card) →
          H.IsContained G

/-- Uniform positive-density clean reservoirs in forbidden almost-regular hosts. -/
def CleanForcing {U : Type*} (H : SimpleGraph U) (k : ℕ) : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ (M d₀ : ℕ) (ε : ℝ), 1 ≤ M ∧ 1 ≤ d₀ ∧ 0 < ε ∧
    ∀ n d : ℕ, d₀ ≤ d → ∀ G : SimpleGraph (Fin n), ∀ _ : DecidableRel G.Adj,
      (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K * d) →
      H.Free G → HasCleanPaths G k d ε M

end Erdos571Proof
