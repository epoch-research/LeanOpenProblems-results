import FormalConjecturesUtil

/-! # The uniform interval bound

These definitions unfold to the ones in `Submission.Spec`. This module is
independent of both theorem declarations there.
-/

namespace Erdos970.Research

def IntervalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

noncomputable def uniformLength (k : ℕ) : ℕ :=
  sInf {m : ℕ | IntervalBound k m}

abbrev QuadraticBound : Prop :=
  ∃ C > (0 : ℝ), ∀ k : ℕ, 0 < k → (uniformLength k : ℝ) ≤ C * k ^ 2

end Erdos970.Research
