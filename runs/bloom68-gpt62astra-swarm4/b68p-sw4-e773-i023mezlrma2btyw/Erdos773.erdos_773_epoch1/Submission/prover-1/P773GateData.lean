import Submission.P773Fold
/-! # Integer hypotheses for finite native peak extraction -/
namespace P773Gate
open P773Native Finset
noncomputable section
structure Family {α : Type*} (E : Finset α) (c : α → Dirs) (P N K : ℕ) : Prop where
  scale : N = P^32
  bigK : 65536 ≤ K
  short : K^4 ≤ P
  dens : P^2 ≤ E.card*K
  proper : ∀ i ∈ E, (c i).Proper
  heights : ∀ i ∈ E, P^2 ≤ (c i).q ∧ (c i).q ≤ 16*P^2
  angle : ∀ i ∈ E, (c i).q ≤ K*(c i).u ∧ (c i).q ≤ K*(c i).v
  fiber : ∀ r ∈ ({Dirs.q, Dirs.u, Dirs.v} : Set (Dirs → ℕ)), ∀ j : ℕ, (E.filter (fun i => r (c i) = j)).card ≤ K
  divisors : ∀ j : ℕ, 0 < j → j ≤ 4096*P^6 → j.divisors.card ≤ K

def goodRecords {α : Type*} (E : Finset α) (c : α → Dirs) (N : ℕ) (f g w : ℤ → ℂ) (b : ℝ) : Finset (α × ℤ) := by
  classical
  exact (E ×ˢ MidpointCombGram773.box (2*N)).filter fun p => p.2 ∈ times N (c p.1).q ∧ P773Fold.HighSite N (c p.1) f g w p.2 b
end
end P773Gate
