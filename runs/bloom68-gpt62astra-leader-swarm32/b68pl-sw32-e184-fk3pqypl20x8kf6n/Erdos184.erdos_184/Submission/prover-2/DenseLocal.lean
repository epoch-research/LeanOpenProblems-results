import Submission.DenseSeed

/-! # From local elimination to a uniform dense recursion branch -/
open scoped Classical

namespace Erdos184.DenseLocal
universe u v

/-- Uniform removal of one growing core yields a uniform dense-branch estimate.
`x` indexes finite graphs (possibly on distinct vertex types). -/
theorem dense_contract {X : Type v} (V : X → Type u) [∀ x, Fintype (V x)]
    [∀x, DecidableEq (V x)] (G : ∀ x, SimpleGraph (V x)) (cost : X → ℕ)
    (remove : ∀ M : ℕ, ∃ K : ℕ, ∀ x : X, ∀ w : DenseSeed.Witness (G x) M 100 2002 64,
      ∃ y : X, 2*Fintype.card (V y)+w.core.card ≤ 2*Fintype.card (V x) ∧
        cost x ≤ cost y + K*w.core.card) :
    ∃ K N : ℕ, ∀ x : X, N ≤ Fintype.card (V x) →
      (Fintype.card (V x))^2 < (G x).edgeFinset.card * (Nat.log 2 (Fintype.card (V x))+1)^16 →
      ∃ y : X, Fintype.card (V y) < Fintype.card (V x) ∧
        cost x ≤ cost y + K*(Fintype.card (V x)-Fintype.card (V y)) := by
  classical
  obtain ⟨M,N,hseed⟩ := DenseSeed.exists_witness.{u} 100 2002 64 (by decide)
  obtain ⟨k,hremove⟩ := remove M
  refine ⟨2*k,max 1 N, ?_⟩
  intro x hn hd
  obtain ⟨w⟩ := hseed (G x) ((Nat.le_max_right ..).trans hn) hd
  obtain ⟨y,hord,hcost⟩ := hremove _ w
  have hcp : 0 < w.core.card := by
    by_contra! hzero
    have hs0 : w.s = 0 := by have := w.size_bound; omega
    have hs := w.strength
    rw [hs0, Nat.mul_zero] at hs
    omega
  have hy : Fintype.card (V y) < Fintype.card (V x) := by omega
  have hsize : w.core.card ≤ 2*(Fintype.card (V x)-Fintype.card (V y)) := by omega
  refine ⟨y,hy,hcost.trans ?_⟩
  apply Nat.add_le_add_left
  calc
    k*w.core.card ≤ k*(2*(Fintype.card (V x)-Fintype.card (V y))) := Nat.mul_le_mul_left k hsize
    _ = (2*k)*(Fintype.card (V x)-Fintype.card (V y)) := by ring

end Erdos184.DenseLocal
