import Submission.DistantBase
import Submission.BlockTarget

/-! The joint sampling space. Each of the three tables only needs finitely
many independent entries to handle a finite interval of blocks. -/
namespace Erdos66
open Filter
noncomputable section

abbrev Trial := Table × Table × (Key → Bool)

def trialLaw (μ ν : Law Table) (π : Law (Key → Bool)) : Law Trial :=
  Law.combine μ (Law.combine ν π Prod.mk) Prod.mk

namespace Book

def sample (B : Book) (x : Trial) : ℕ → Finset ℤ := B.chosen x.1 x.2.1 x.2.2

/-- The graph tests control the whole block except for the distant contribution. -/
def FinishTests : Prop := ∀ {B : Book} {q : Params} {b : ℕ} {τ u : Table}
    {π : Law (Key → Bool)}, (q.R : ℝ) ≤ 3/2*q.α*b → B.Sites q b → B.MeanOK q b q.ε →
    B.Tested τ u q b π → ∀ b₀ : ℕ, π.prob (fun ω ↦ poolGoal (B.chosen τ u ω) q b₀ b ∧
      ¬BlockOK (B.chosen τ u ω) b₀ b (12*q.ε)) ≤ 6/(b:ℝ)^3

/-- A failure probability that is summable *uniformly* in the parameters,
when we only count failures after a successful past. -/
def OneBlock : Prop := ∀ q : Params, ∀ᶠ b : ℕ in atTop,
    ∀ (B : Book), B.Valid q b → Set.InjOn B.rank (B.live b) →
    ∀ (b₀ : ℕ) (μ ν : Law Table) (π : Law (Key → Bool)),
    μ.Indep (B.nodes b) B.shifts → ν.Indep (B.urns b) B.colors →
    π.Indep (B.verts q b) (Law.bern B.prob) →
    (trialLaw μ ν π).prob (fun x ↦ Past (B.sample x) b₀ b ∧
      ¬BlockOK (B.sample x) b₀ b (12*q.ε)) ≤ 10/(b:ℝ)^3

end Book
end
end Erdos66
