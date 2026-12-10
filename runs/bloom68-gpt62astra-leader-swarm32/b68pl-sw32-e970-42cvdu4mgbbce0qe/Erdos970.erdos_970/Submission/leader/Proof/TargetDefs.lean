module
public import FormalConjecturesUtil

@[expose] public section
namespace Erdos970

def PackedIsJacobsthalBound (k m : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n.primeFactors.card ≤ k →
    ∀ a : ℤ, ∃ i : ℕ, i < m ∧ (a + i).natAbs.Coprime n

noncomputable def packedJacobsthalFunction (k : ℕ) : ℕ :=
  sInf {m : ℕ | PackedIsJacobsthalBound k m}

end Erdos970
end
