import Submission.Graphs

/-! The mean and multiplicity estimates needed after grouping neighboring blocks. -/
namespace Erdos66.Book
open Finset Real Filter
noncomputable section

variable (B : Book)

def Near (q : Params) (b : ℕ) (I : Finset ℕ) : Prop :=
  I ⊆ neighborhood q b ∧ ∀ a ∈ I, b - a ≤ q.R

def Middle (q : Params) (b : ℕ) (I : Finset ℕ) : Prop :=
  I ⊆ neighborhood q b ∧ ∀ a ∈ I, q.R < b - a ∧ (b:ℝ)-a ≤ q.c*b

def Outer (q : Params) (b : ℕ) (I : Finset ℕ) : Prop :=
  I ⊆ neighborhood q b ∧ ∀ a ∈ I, q.R < b - a ∧ q.c*b < (b:ℝ)-a

def Thin (τ u : Table) (q : Params) (b W : ℕ) : Prop :=
  ∀ a, q.Close a b → ∀ n ∈ targets b, ∀ (s : Finset ℤ) i j,
    (∀ x ∈ s, B.pair τ a b n x ∧ B.key τ u a x = i ∧ B.key τ u b (n-x) = j) → s.card ≤ W

def Weight (g : Key → Key → ℕ) (W : ℕ) : Prop := ∀ i j, g i j ≤ W

structure MeanOK (q : Params) (b : ℕ) (A : ℝ) : Prop where
  near : ∀ τ u p I n, Near q b I →
    |B.estimate τ u q p none I b n B.prob - b * ∑ a ∈ I, ideal a b n| ≤ q.ε*b
  good : ∀ τ u p I n, Near q b I →
    B.estimate τ u q p (some false) I b n B.prob ≤ 200*b
  bad : ∀ τ u p I n, Near q b I →
    B.estimate τ u q p (some true) I b n B.prob ≤ q.U*b
  middle : ∀ τ u I n, Middle q b I →
    B.estimate τ u q none none I b n B.prob ≤ q.V*b
  outer : ∀ τ u I n, Outer q b I →
    B.estimate τ u q none none I b n B.prob ≤ A*b

structure WeightsOK (q : Params) (b : ℕ) : Prop where
  graph : ∀ τ u p f I n, I ⊆ neighborhood q b → ∀ W, Weight (B.graph τ u q p f I b n) W →
    GraphOK b q.β W (B.verts q b) (B.verts q b) B.prob (strip (B.graph τ u q p f I b n))
  loops : ∀ τ u p f I n, I ⊆ neighborhood q b →
    ∑ i ∈ B.verts q b, B.graph τ u q p f I b n i i ≤ q.G
  good : ∀ τ u p I n, Near q b I → Weight (B.graph τ u q p (some false) I b n) 4
  bad : ∀ τ u p I n, Near q b I → Weight (B.graph τ u q p (some true) I b n) (4*2^q.L)
  middle : ∀ τ u I n, Middle q b I → Weight (B.graph τ u q none none I b n) (4*2^q.L)
  outer : ∀ τ u W I, B.Thin τ u q b W → ∀ n ∈ targets b, Outer q b I →
    Weight (B.graph τ u q none none I b n) (4*W)

open scoped Classical in
/-- Number of graphs for the union bound. -/
def Few (q : Params) (b : ℕ) : Prop := ∀ τ u (p f : Bool) I, Near q b I →
  (((targets b).image (B.graph τ u q (some p) (some f) I b)).card : ℝ) ≤ exp (50*q.β*b)

/-- Conditional (on the two auxiliary tables) concentration guarantee. -/
structure Tested (τ u : Table) (q : Params) (b : ℕ) (μ : Law (Key → Bool)) : Prop where
  near : ∀ (p f : Bool) I, Near q b I → μ.prob (fun ω ↦ ∃ n ∈ targets b,
    ¬ B.Accurate τ u ω q (some p) (some f) I b n) ≤ 1 / (b:ℝ)^3
  middle : ∀ I, Middle q b I → μ.prob (fun ω ↦ ∃ n ∈ targets b,
    ¬ B.Accurate τ u ω q none none I b n) ≤ 1 / (b:ℝ)^3
  outer : ∀ I, Outer q b I → μ.prob (fun ω ↦ ∃ n ∈ targets b,
    ¬ B.Accurate τ u ω q none none I b n) ≤ 1 / (b:ℝ)^3

def TestLemma : Prop := ∀ (q : Params) (W : ℕ), 0 < W →
  ∀ᶠ b : ℕ in atTop, ∀ (B : Book) (τ u : Table) (μ : Law (Key → Bool)),
    B.Valid q b → B.Few q b → B.Thin τ u q b W →
    μ.Indep (B.verts q b) (Law.bern B.prob) → B.Tested τ u q b μ

end
end Erdos66.Book
