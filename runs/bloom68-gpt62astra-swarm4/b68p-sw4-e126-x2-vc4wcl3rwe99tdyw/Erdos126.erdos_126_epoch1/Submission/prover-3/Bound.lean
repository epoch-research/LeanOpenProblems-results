import Submission.Local
import Submission.Frobenius
import Submission.Result

/-! # A polynomial bound on sets with smooth off-diagonal sums -/

namespace E126

theorem card_bound (A S : Finset ℕ) (hpos : ∀a∈A, 0<a) (hprime : ∀p∈S, Nat.Prime p)
    (hc : ∀a∈A, ∀b∈A, a≠b → (a+b).primeFactors ⊆ S) : A.card ≤ 1024*(S.card+1)^5 := by
  apply card_bound_of_moment hpos hc
  intro M hm hM
  obtain ⟨K,hpsd,hdiag,hoff,hD⟩ := local_kernels A S M hpos hprime hc hM hm
  simpa only [Fintype.card_coe] using frob_bound S K (fun a b : A => Real.log (red a b))
    (Real.log M) (Real.log_natCast_nonneg _) hpsd hdiag hoff
    (fun a b hne => ⟨Real.log_natCast_nonneg _, hD a b hne⟩)

end E126
