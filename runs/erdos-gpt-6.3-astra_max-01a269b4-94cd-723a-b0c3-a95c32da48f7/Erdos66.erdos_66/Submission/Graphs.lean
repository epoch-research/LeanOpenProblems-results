import Submission.TreeBase
import Submission.Upper

/-! Pair graphs, before and after restricting to ordinary or exceptional edges. -/
namespace Erdos66
open Finset Real Filter
noncomputable section

open scoped Classical in
/-- We count loops directly and only use concentration for the off-diagonal part. -/
def strip (g : Key → Key → ℕ) (i j : Key) : ℕ := if i = j then 0 else g i j

namespace Book
variable (B : Book)

/-- `none` is the actual block, `some v` its enlargement (`true`) or
contraction (`false`). -/
def gate (q : Params) (p : Option Bool) (a : ℕ) : Finset ℤ :=
  match p with
  | none => block a
  | some v => pad a q.δ (B.rounded a) v

/-- With no flag take all edges, otherwise take the exceptional ones for
`true`, the ordinary ones for `false`. -/
def test (τ : Table) (f : Option Bool) (a b : ℕ) (n x : ℤ) : Prop :=
  B.pair τ a b n x ∧ match f with
    | none => True
    | some true => B.exceptional τ a b n x
    | some false => ¬B.exceptional τ a b n x

open scoped Classical in
def edges (τ : Table) (q : Params) (p f : Option Bool) (a b : ℕ) (n : ℤ) : Finset ℤ :=
  (cells n (B.gate q p a) (B.gate q p b)).filter (B.test τ f a b n)

open scoped Classical in
def line (τ u : Table) (q : Params) (p f : Option Bool) (a b : ℕ) (n : ℤ) (i j : Key) : ℕ :=
  ords a b * #((B.edges τ q p f a b n).filter fun x ↦
    B.key τ u a x = i ∧ B.key τ u b (n-x) = j)

def graph (τ u : Table) (q : Params) (p f : Option Bool) (I : Finset ℕ) (b : ℕ)
    (n : ℤ) (i j : Key) : ℕ := ∑ a ∈ I, B.line τ u q p f a b n i j

def mean (τ : Table) (q : Params) (p f : Option Bool) (a b : ℕ) (n : ℤ) : ℝ :=
  rect a b n (B.gate q p a) (B.gate q p b) (B.test τ f a b n) (B.rounded a)
    (B.rounded b) (B.θ a) (B.θ b)

def estimate (τ u : Table) (q : Params) (p f : Option Bool) (I : Finset ℕ)
    (b : ℕ) (n : ℤ) (x : Key → ℝ) : ℝ :=
  quadSum (B.verts q b) (B.verts q b) (B.graph τ u q p f I b n) x

/-- The common high-probability conclusion about one graph. -/
def Accurate (τ u : Table) (ω : Key → Bool) (q : Params) (p f : Option Bool) (I : Finset ℕ)
    (b : ℕ) (n : ℤ) : Prop :=
  |B.estimate τ u q p f I b n (draw ω) - B.estimate τ u q p f I b n B.prob| ≤ 2 * q.ε * b

/-- Auxiliaries for the uniform estimates. -/
structure Sites (q : Params) (b : ℕ) : Prop where
  zone : ∀ a, q.Close a b → ∀ p, Zone a q.δ (B.rounded a) (B.gate q p a)
  sand : ∀ a, q.Close a b → B.gate q (some false) a ⊆ block a ∧ block a ⊆ B.gate q (some true) a
  member : ∀ a, q.Close a b → ∀ (p : Option Bool) (τ u : Table) (x : ℤ),
    x ∈ B.gate q p a → B.eligible τ a x → B.key τ u a x ∈ B.vertices a
  bound : ∀ k ∈ B.verts q b, B.prob k ∈ Set.Icc 0 (exp (-(q.β*b)/3))
  last : ∀ k ∈ B.vertices b, B.prob k ≤ 2 * √(b:ℝ) / √(B.C b : ℝ)
  card : ((B.verts q b).card : ℝ) ≤ exp (10*q.β*b)

/-- Uniform bounds on individual edges, row and column counts. -/
structure PairCounts (q : Params) (a b : ℕ) : Prop where
  left : ∀ τ u n (s : Finset ℤ) (i : Key),
    (∀ x ∈ s, B.pair τ a b n x ∧ B.key τ u a x = i) →
      s.card ≤ B.moduli (B.band a b \ B.common a b) * q.G
  right : ∀ τ u n (s : Finset ℤ) (j : Key),
    (∀ x ∈ s, B.pair τ a b n x ∧ B.key τ u b (n-x) = j) →
      s.card ≤ B.moduli (B.band a b \ B.common a b) * q.G
  diag : a = b → ∀ τ u n (s : Finset ℤ),
    (∀ x ∈ s, B.pair τ a b n x ∧ B.key τ u a x = B.key τ u b (n-x)) → s.card ≤ q.G
  mult : B.Aligned a b → ∀ τ u n (s : Finset ℤ) i j,
    (∀ x ∈ s, B.pair τ a b n x ∧ B.key τ u a x = i ∧ B.key τ u b (n-x) = j) →
      s.card ≤ 2^q.L
  uniq : B.Aligned a b → ∀ τ u n (s : Finset ℤ) i j,
    (∀ x ∈ s, B.pair τ a b n x ∧ B.key τ u a x = i ∧ B.key τ u b (n-x) = j ∧
      ¬ B.exceptional τ a b n x) → s.card ≤ 1

/-- Translation periodicity estimates. -/
structure Periods (q : Params) (a b : ℕ) : Prop where
  flat : ∀ τ n x, (pcount (B.P b) (B.test τ none a b n) x : ℝ) ∈ Set.Icc
    ((1-q.δ)*B.P b*B.θ a*B.θ b) ((1+q.δ)*B.P b*B.θ a*B.θ b)
  exc : ∀ τ n x, (pcount (B.P b) (B.test τ (some true) a b n) x : ℝ) ≤
    (2*(q.L:ℝ)*q.ρ)*B.P b*B.θ a*B.θ b

end Book
end
end Erdos66
