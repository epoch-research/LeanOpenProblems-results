import Submission.Proof.StratMasks
import Submission.Proof.Work.ComponentBound

/-! .                                                                          -/

example (n:ℕ) : Erdos1083.Strat.TubeAmbient n := Erdos1083.Partition.card_nonzeroComponent_representatives

namespace Erdos1083.Strat.Verified29

open MvPolynomial Finset Block
open scoped Classical

theorem tubeAmbient (n : ℕ) : TubeAmbient n := Partition.card_nonzeroComponent_representatives

variable {n : ℕ} {K ι : Type*} [CommRing K] [IsNoetherianRing K]

theorem card_fullMasks (b : Block (Fin n) K) (ν : K →+* ℝ)
    (X : Finset (Fin n → ℝ)) (hr : ∀ x ∈ X, (b.mapCoeff ν).ValidAt (eval x))
    (I : Finset ι) (H : ι → Finset (MvPolynomial (Fin n) K)) :
    (X.image (b.fullMask ν I H)).card ≤ maskPrice n b.guardedComplexity :=
  Block.card_fullMasks (tubeAmbient n) b ν X hr I H

theorem bill_full_masks (b : Block (Fin n) K) (ν : K →+* ℝ)
    (X : Finset (Fin n → ℝ)) (hr : ∀ x ∈ X, (b.mapCoeff ν).ValidAt (eval x))
    (I : Finset ι) (H : ι → Finset (MvPolynomial (Fin n) K))
    (E : Finset ((Fin n → ℝ) × ι)) (hE : E ⊆ X ×ˢ I) (L : ℕ)
    (bill : ∀ A ⊆ X, ∀ C ⊆ I, (∀ x ∈ A, ∀ i ∈ C, VanishAt (H i) ν x) →
      (E ∩ (A ×ˢ C)).card ≤ L) :
    (E.filter fun z => b.ZeroGerm (H z.2) ν z.1).card ≤ maskPrice n b.guardedComplexity * L :=
  Block.bill_full_masks (tubeAmbient n) b ν X hr I H E hE L bill

#print axioms tubeAmbient
#print axioms card_fullMasks
#print axioms bill_full_masks
#print axioms Partition.card_nonzeroComponent_representatives
#print axioms Erdos1083.Strat.card_clopen_masks
#print axioms Block.uniform_proper_cut

end Erdos1083.Strat.Verified29
