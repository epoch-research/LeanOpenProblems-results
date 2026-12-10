import Submission.Bad
import Submission.LayerPSD
import Submission.KernelUpper

/-! # Per-prime bound on exceptional partners of a fixed pivot -/

namespace Erdos126.Poly

open Classical in
lemma bad_card (A S : Finset ℕ) (M K p x : ℕ) (hm : 0 < M) (hK : 0 < K)
    (hp : p ∈ S) (hx : x ∈ A) (hA : ∀ b ∈ A, 0 < b ∧ b ≤ M)
    (hS : ∀ q ∈ S, Nat.Prime q)
    (hs : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    (A.filter (Exc M K p x)).card ≤ S.card*K := by
  refine exception_card A S M K x p (fun b hb => (hA b hb).1) (fun b hb => (hA b hb).2)
    hK hx hp hS layer_nonneg ?_
  intro B hB
  exact energy_upper B S M hm (fun b hb => hA b (hB hb)) hS
    (fun a ha b hb => hs a (hB ha) b (hB hb))

end Erdos126.Poly
