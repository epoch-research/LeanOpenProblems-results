import Submission.Proof.FullPrefix27
import Submission.Proof.Supply126

/-! # Full official squares and genuinely private owners

`SharpRow` uses the signed physical sites of the *given* modulus and translate.
No independent residue word is part of the input. -/
namespace Erdos970.Research.Owners128
open Finset Real Filter Brun.Edge.Buffer.Joint.PrivateIndices27
open scoped Topology
noncomputable section

structure Full (x n : ℕ) (a : ℤ) : Prop where
  pos : 0 < n
  installed : Nat.primesLE x ⊆ n.primeFactors
  cost : n.primeFactors.card ≤ x
  covered : Brun.Sharp.Covered n a (x^2)

/-- Negating the official statement, not a separate cover axiom. -/
theorem exists_full (hneg : ¬ (Erdos970.Research.QuadraticBound)) (B : ℕ) :
    ∃ x ≥ B, ∃ n a, Full x n a := by
  obtain ⟨x,hx,n,hn,all,cost,a,cov⟩ := FullPrefix27.exists_full_prefix_cover hneg 1 (by decide) B
  exact ⟨x,hx,n,a,hn,all,by simpa using cost,cov⟩

/-- Secondary precision, with the loss measured at the owner's own length. -/
def SharpRow (x n : ℕ) (a : ℤ) (K : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ let N := ((x^2 : ℕ) : ℝ); let t := N/p
            2*t/log t - K*log (log N)*t/(log t)^2 ≤ (sites x n a p).card

theorem square_tendsto : Tendsto (fun x : ℕ => ((x^2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))

end
end Erdos970.Research.Owners128
