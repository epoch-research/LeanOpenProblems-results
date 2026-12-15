import Submission.MomentBase

/-! A reflected copy of all much earlier blocks, to be tested against the
current block. Sparsity in arithmetic progressions suffices. -/
namespace Erdos66
open Filter Real Finset
noncomputable section

def reach (q : Params) (b : ℕ) := exp ((b:ℝ) + 1 - 3/2*q.α*b)

structure Sparse (q : Params) (b : ℕ) (s : Finset ℤ) : Prop where
  span : ∀ x ∈ s, ∀ y ∈ s, |(x:ℝ)-y| ≤ reach q b
  prog : ∀ (J : ℕ), 0 < J → ∀ r : ℤ,
    (((s.filter fun x ↦ x % J = r).card) : ℝ) ≤
      100 * (b+1:ℝ)^2 * √(1 + reach q b / J)

def Past (A : ℕ → Finset ℤ) (b₀ b : ℕ) : Prop :=
  ∀ a ∈ Ico b₀ b, ∀ n : ℤ, ((cells n (A a) (A a)).card : ℝ) ≤ 1000*(b+1:ℝ)

open scoped Classical in
def farSet (q : Params) (b₀ b : ℕ) := (Icc b₀ b).filter (fun a ↦ ¬q.Close a b)

def pool (A : ℕ → Finset ℤ) (q : Params) (b₀ b : ℕ) (n : ℤ) : Finset ℤ :=
  (block b).filter fun y ↦ ∃ a ∈ farSet q b₀ b, n-y ∈ A a

def poolGoal (A : ℕ → Finset ℤ) (q : Params) (b₀ b : ℕ) : Prop :=
  ∀ n ∈ targets b, (∑ a ∈ farSet q b₀ b, actual A a b n) ≤ q.ε*b

namespace Book
variable (B : Book)

/-- The gain in the distance estimate. The `base` argument is zero for
the whole set, and `lo b` for candidates having the same low key. -/
def farCost (q : Params) (b j : ℕ) := √((B.C b : ℝ) / B.base j) * exp (-(q.α*b)/6)

def FarStep : Prop := ∀ (q : Params) (t : ℕ), ∀ᶠ b : ℕ in atTop,
  ∀ (B : Book), B.Valid q b → Set.InjOn B.rank (B.live b) →
    ∀ (s : Finset ℤ), Sparse q b s → ∀ j ≤ B.lo b,
    (∀ x ∈ s, ∀ y ∈ s, B.Same (range j) x y) →
      B.StepOK b s t (B.farCost q b j)

def light (q : Params) (b t : ℕ) (T : Finset ℤ) : Prop :=
  (T.card:ℝ) ≤ √(B.C b : ℝ) * exp (-(q.α*b)/10) ∧
    ∀ l ∈ range (B.C b), (T.filter fun y ↦ B.low b y = l).card ≤ 2*t

def ready (τ u : Table) (ω : Key → Bool) (q : Params) (b₀ b t : ℕ) : Prop :=
  ∀ n ∈ targets b,
    B.light q b t (B.survivors τ b (pool (B.chosen τ u ω) q b₀ b n))

/-- The two exceptional probabilities for distant blocks, before and after
testing the final coins. Each bound is uniform in the other two tables. -/
def FarLaws : Prop := ∀ q : Params, ∃ t : ℕ, ∀ᶠ b : ℕ in atTop,
  ∀ (B : Book), B.Valid q b → Set.InjOn B.rank (B.live b) → ∀ b₀ : ℕ,
    (∀ (u : Table) (ω : Key → Bool) (μ : Law Table), μ.Indep (B.nodes b) B.shifts →
      μ.prob (fun τ ↦ Past (B.chosen τ u ω) b₀ b ∧ ¬B.ready τ u ω q b₀ b t) ≤ 1/(b:ℝ)^3) ∧
    (∀ (τ u : Table) (ν : Law (Key → Bool)), ν.Indep (B.vertices b) (Law.bern B.prob) →
      ν.prob (fun ω ↦ B.ready τ u ω q b₀ b t ∧ ¬poolGoal (B.chosen τ u ω) q b₀ b) ≤ 1/(b:ℝ)^3)

end Book
end
end Erdos66
