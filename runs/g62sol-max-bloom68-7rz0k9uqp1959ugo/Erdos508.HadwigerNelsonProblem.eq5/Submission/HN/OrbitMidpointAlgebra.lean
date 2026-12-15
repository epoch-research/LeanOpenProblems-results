import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-!
# Exact midpoint identities and counting

The Chebyshev trace and even-exponent identities are adapted from
`hn-bridge-new/MidpointAlgebra.lean`. Grouping uses *ordered* pairs, so in a
fixed midpoint block a gap can occur twice, once in each order.
-/

namespace HN.Orbit.Midpoint

open Finset Polynomial

/-- The trace polynomial in the parameter `t` for which `u + u⁻¹ = 2t`. -/
noncomputable def tracePolynomial (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  (Chebyshev.C R (n : ℤ)).comp (2 * X)

private theorem trace_eval {R : Type*} [CommRing R] (u v : R) (huv : u * v = 1) (n : ℕ) :
    (Chebyshev.C R (n : ℤ)).eval (u + v) = u ^ n + v ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp; ring
  | one => simp
  | more n hn hn1 =>
    change (Chebyshev.C R ((↑n : ℤ) + 2)).eval (u + v) = u ^ (n + 2) + v ^ (n + 2)
    rw [Chebyshev.C_add_two, eval_sub, eval_mul, eval_X]
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by simp, hn, hn1]
    simp only [pow_succ]
    linear_combination (u ^ n + v ^ n) * huv

private theorem even_exponents_midpoint {R : Type*} [CommRing R] (u v : R)
    (huv : u * v = 1) (j n : ℕ) :
    u ^ (2 * j) + u ^ (2 * (j + n)) =
      u ^ (2 * j + n) * (Chebyshev.C R (n : ℤ)).eval (u + v) := by
  rw [trace_eval u v huv, Nat.mul_add, pow_add, pow_add, two_mul n, pow_add]
  have h : u ^ n * v ^ n = 1 := by rw [← mul_pow, huv, one_pow]
  linear_combination -(u ^ (2 * j)) * h

@[simp] theorem natDegree_tracePolynomial {R : Type*} [Field R] [CharZero R] (n : ℕ) :
    (tracePolynomial R n).natDegree = n := by
  rw [tracePolynomial, Chebyshev.C_comp_two_mul_X, ← C_ofNat, natDegree_C_mul two_ne_zero,
    Chebyshev.natDegree_T]
  simp

/-- Cross terms from distinct gaps in a block have nonconstant phase. -/
theorem tracePolynomial_sub_natDegree_pos {R : Type*} [Field R] [CharZero R] {n l : ℕ}
    (h : n ≠ l) : 0 < (tracePolynomial R n - tracePolynomial R l).natDegree := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have hh : (tracePolynomial R n).natDegree < (tracePolynomial R l).natDegree := by simpa
    rw [natDegree_sub_eq_right_of_natDegree_lt hh, natDegree_tracePolynomial]
    omega
  · have hh : (tracePolynomial R l).natDegree < (tracePolynomial R n).natDegree := by simpa
    rw [natDegree_sub_eq_left_of_natDegree_lt hh, natDegree_tracePolynomial]
    omega

/-- The absolute gap of two exponent indices. -/
def gap (p : ℕ × ℕ) : ℕ := max p.1 p.2 - min p.1 p.2

/-- Factor the contribution of an arbitrary ordered pair at its exact midpoint. -/
theorem pow_add_pow_eq_midpoint {E K : Type*} [CommRing E] [CommRing K] [Algebra E K]
    {t : E} {u v : K} (huv : u * v = 1) (ht : u + v = algebraMap E K (2 * t)) (p : ℕ × ℕ) :
    u ^ (2 * p.1) + u ^ (2 * p.2) =
      u ^ (p.1 + p.2) * algebraMap E K ((tracePolynomial E (gap p)).eval t) := by
  have heval (n : ℕ) : algebraMap E K ((tracePolynomial E n).eval t) =
      (Chebyshev.C K (n : ℤ)).eval (u + v) := by
    rw [tracePolynomial, eval_comp, eval_mul, eval_ofNat, eval_X,
      Chebyshev.algebraMap_eval_C, ht]
  have hordered (j k : ℕ) (h : j ≤ k) : u ^ (2 * j) + u ^ (2 * k) =
      u ^ (j + k) * (Chebyshev.C K ((k - j : ℕ) : ℤ)).eval (u + v) := by
    have hk : j + (k - j) = k := by omega
    have hm : 2 * j + (k - j) = j + k := by omega
    simpa only [hk, hm] using even_exponents_midpoint u v huv j (k - j)
  rw [heval]
  obtain ⟨j, k⟩ := p
  rcases le_total j k with h | h
  · simpa only [gap, max_eq_right h, min_eq_left h] using hordered j k h
  · simpa only [gap, max_eq_left h, min_eq_right h, add_comm] using hordered k j h

/-- Ordered index pairs below `M` having sum `m`. -/
def pairs (M m : ℕ) : Finset (ℕ × ℕ) :=
  ((range M) ×ˢ (range M)).filter (fun p => p.1 + p.2 = m)

private theorem eq_or_eq_swap_of_sum_eq_of_gap_eq (p q : ℕ × ℕ)
    (hm : p.1 + p.2 = q.1 + q.2) (hd : gap p = gap q) : q = p ∨ q = p.swap := by
  obtain ⟨j, k⟩ := p
  obtain ⟨l, n⟩ := q
  change j + k = l + n at hm
  rcases le_total j k with h | h <;> rcases le_total l n with h' | h'
  · left
    simp only [gap, max_eq_right h, min_eq_left h, max_eq_right h', min_eq_left h'] at hd
    exact Prod.ext (by omega) (by omega)
  · right
    change (l, n) = (k, j)
    simp only [gap, max_eq_right h, min_eq_left h, max_eq_left h', min_eq_right h'] at hd
    exact Prod.ext (by omega) (by omega)
  · right
    change (l, n) = (k, j)
    simp only [gap, max_eq_left h, min_eq_right h, max_eq_right h', min_eq_left h'] at hd
    exact Prod.ext (by omega) (by omega)
  · left
    simp only [gap, max_eq_left h, min_eq_right h, max_eq_left h', min_eq_right h'] at hd
    exact Prod.ext (by omega) (by omega)

/-- In a single block, at most two ordered pairs have the gap of any specified pair. -/
theorem card_filter_gap_le_two {M m : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs M m) :
    ((pairs M m).filter (fun q => gap p = gap q)).card ≤ 2 := by
  have hsub : (pairs M m).filter (fun q => gap p = gap q) ⊆ {p, p.swap} := by
    intro q hq
    obtain ⟨hq, hd⟩ := mem_filter.mp hq
    exact mem_insert.mpr ((eq_or_eq_swap_of_sum_eq_of_gap_eq p q
      ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) hd).imp_right mem_singleton.mpr)
  refine (card_le_card hsub).trans ?_
  simpa only [card_singleton, Nat.reduceAdd] using card_insert_le p ({p.swap} : Finset (ℕ × ℕ))

private theorem pair_sum_mem_range {M : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ range M ×ˢ range M) : p.1 + p.2 ∈ range (2 * M) := by
  obtain ⟨h₁, h₂⟩ := mem_product.mp hp
  simp only [mem_range] at h₁ h₂ ⊢
  omega

/-- The midpoint groups partition the entire ordered square of indices. -/
theorem sum_pairs {V : Type*} [AddCommMonoid V] (M : ℕ) (f : ℕ × ℕ → V) :
    ∑ m ∈ range (2 * M), ∑ p ∈ pairs M m, f p =
      ∑ j ∈ range M, ∑ k ∈ range M, f (j, k) := by
  rw [← sum_product]
  exact sum_fiberwise_of_maps_to (fun _ hp => pair_sum_mem_range hp) f

theorem sum_card_pairs (M : ℕ) : ∑ m ∈ range (2 * M), (pairs M m).card = M ^ 2 := by
  rw [pow_two]
  simpa only [sum_const, smul_eq_mul, mul_one, card_range] using sum_pairs M (fun _ => (1 : ℕ))

end HN.Orbit.Midpoint
