import Submission.ConflictWalkMatrix

/-!
# Log-convexity of paired-walk moments

The paired-walk moment of order `k` is the squared Frobenius norm of the
`k`th power of the symmetric adjacency matrix.  Trace identities and
Cauchy--Schwarz show that these moments form a log-convex sequence.  A
last-ratio bound therefore propagates to all earlier ratios, including
zero cases, without any eigenvalue or regularization hypothesis.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace E571ConflictWalkAverage

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The entrywise inner product of two powers of a symmetric adjacency
matrix is the trace of the power with the sum of their exponents. -/
theorem sum_adjMatrix_pow_mul_eq_trace (a b : ℕ) :
    (∑ x : V, ∑ y : V, (G.adjMatrix ℕ ^ a) x y * (G.adjMatrix ℕ ^ b) x y) =
      Matrix.trace (G.adjMatrix ℕ ^ (a+b)) := by
  classical
  rw [pow_add]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro x hx
  change (∑ y : V, (G.adjMatrix ℕ ^ a) x y * (G.adjMatrix ℕ ^ b) x y) =
    ((G.adjMatrix ℕ ^ a) * (G.adjMatrix ℕ ^ b)) x x
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro y hy
  rw [((G.isSymm_adjMatrix (α := ℕ)).pow b).apply x y]

/-- The zeroth moment is the number of vertices. -/
theorem totalPairedWalks_zero : totalPairedWalks G 0 = Fintype.card V := by
  classical
  rw [totalPairedWalks_eq_sum_adjMatrix_sq]
  simp [Matrix.one_apply]

/-- Paired-walk moments are log-convex, including empty or edgeless hosts. -/
theorem totalPairedWalks_logConvex (j : ℕ) :
    (totalPairedWalks G (j+1))^2 ≤ totalPairedWalks G j * totalPairedWalks G (j+2) := by
  classical
  let A : Matrix V V ℕ := G.adjMatrix ℕ
  let f : V × V → ℕ := fun xy => (A^j) xy.1 xy.2
  let g : V × V → ℕ := fun xy => (A^(j+2)) xy.1 xy.2
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (V × V)) f g
  have hinner : (∑ xy : V × V, f xy * g xy) = totalPairedWalks G (j+1) := by
    rw [Fintype.sum_prod_type]
    change (∑ x : V, ∑ y : V, (G.adjMatrix ℕ ^ j) x y *
      (G.adjMatrix ℕ ^ (j+2)) x y) = totalPairedWalks G (j+1)
    rw [sum_adjMatrix_pow_mul_eq_trace, totalPairedWalks_eq_sum_adjMatrix_sq]
    simp_rw [pow_two]
    rw [sum_adjMatrix_pow_mul_eq_trace]
    congr 2 <;> omega
  have hf : (∑ xy : V × V, (f xy)^2) = totalPairedWalks G j := by
    rw [Fintype.sum_prod_type, totalPairedWalks_eq_sum_adjMatrix_sq]
  have hg : (∑ xy : V × V, (g xy)^2) = totalPairedWalks G (j+2) := by
    rw [Fintype.sum_prod_type, totalPairedWalks_eq_sum_adjMatrix_sq]
  rw [hinner, hf, hg] at hc
  exact hc

/-- An elementary last-ratio propagation lemma for a nonnegative
log-convex natural-number sequence.  It also handles zero terms. -/
theorem logConvex_last_ratio_pow (a : ℕ → ℕ)
    (hlog : ∀ j, (a (j+1))^2 ≤ a j * a (j+2)) (B : ℕ) :
    ∀ k, a (k+1) ≤ B * a k → a (k+1) ≤ B^(k+1) * a 0 := by
  intro k
  induction k with
  | zero =>
    intro h
    simpa using h
  | succ k ih =>
    intro hlast
    have hprev : a (k+1) ≤ B*a k := by
      by_cases hz : a (k+1) = 0
      · simp [hz]
      · have hpos : 0 < a (k+1) := Nat.pos_of_ne_zero hz
        have hsq := (hlog k).trans (Nat.mul_le_mul_left (a k) hlast)
        have hcancel : a (k+1) * a (k+1) ≤ (B*a k) * a (k+1) := by
          calc
            _ = (a (k+1))^2 := (pow_two _).symm
            _ ≤ a k * (B*a (k+1)) := hsq
            _ = (B*a k) * a (k+1) := by ring
        exact Nat.le_of_mul_le_mul_right hcancel hpos
    have hprevBound := ih hprev
    calc
      a (k+1+1) ≤ B*a (k+1) := hlast
      _ ≤ B*(B^(k+1)*a 0) := Nat.mul_le_mul_left _ hprevBound
      _ = B^(k+1+1)*a 0 := by rw [pow_succ']; ring

/-- A bound on the last ratio of paired-walk moments bounds the full
`2k`-cycle count by `n * B^k`. -/
theorem totalPairedWalks_le_card_mul_pow (k B : ℕ) (hk : 1 ≤ k)
    (hlast : totalPairedWalks G k ≤ B * totalPairedWalks G (k-1)) :
    totalPairedWalks G k ≤ Fintype.card V * B^k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := logConvex_last_ratio_pow (totalPairedWalks G) (totalPairedWalks_logConvex G) B j (by
    simpa using hlast)
  rw [totalPairedWalks_zero G] at h
  simpa only [Nat.mul_comm] using h

end E571ConflictWalkAverage
