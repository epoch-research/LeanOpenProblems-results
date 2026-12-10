import FormalConjecturesUtil

/-!
# A logarithmic matching inequality

The matching estimate in this file holds for every permutation, without an
involution hypothesis or a nonemptiness hypothesis.
-/

namespace LogMatching

/-- The product inequality underlying the four-point logarithmic inequality. -/
theorem four_point_product {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    4 * Real.sqrt (a * b) * Real.sqrt (c * d) * (a + b) * (c + d) ≤
      (a + c) * (a + d) * (b + c) * (b + d) := by
  have hab : Real.sqrt (a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hcd : Real.sqrt (c * d) ^ 2 = c * d := Real.sq_sqrt (by positivity)
  have hid :
      (a + c) * (a + d) * (b + c) * (b + d) -
          4 * Real.sqrt (a * b) * Real.sqrt (c * d) * (a + b) * (c + d) =
        (a * b - c * d) ^ 2 +
          (Real.sqrt (a * b) * (c + d) - Real.sqrt (c * d) * (a + b)) ^ 2 +
          (Real.sqrt (a * b) - Real.sqrt (c * d)) ^ 2 * (a + b) * (c + d) := by
    ring_nf
    rw [hab, hcd]
    ring
  have hnonneg : 0 ≤
      (a * b - c * d) ^ 2 +
        (Real.sqrt (a * b) * (c + d) - Real.sqrt (c * d) * (a + b)) ^ 2 +
        (Real.sqrt (a * b) - Real.sqrt (c * d)) ^ 2 * (a + b) * (c + d) := by
    positivity
  linarith only [hid, hnonneg]

/-- The four-point inequality, with the diagonal and paired terms on the left. -/
theorem four_point {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    Real.log (2 * a) + Real.log (2 * b) + 2 * Real.log (a + b) +
        Real.log (2 * c) + Real.log (2 * d) + 2 * Real.log (c + d) ≤
      2 * (Real.log (a + c) + Real.log (a + d) +
        Real.log (b + c) + Real.log (b + d)) := by
  have hlog := Real.log_le_log
    (show 0 < 4 * Real.sqrt (a * b) * Real.sqrt (c * d) * (a + b) * (c + d)
      by positivity)
    (four_point_product ha hb hc hd)
  have hfour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 2 using 1 <;> norm_num
  simp (disch := positivity) only [Real.log_mul, Real.log_sqrt] at hlog ⊢
  linarith only [hlog, hfour]

/-- Summing the four-point inequality gives the matching bound for any permutation.
No involution or positive-cardinality assumption is needed. -/
theorem permutation_sum_le {V : Type*} [Fintype V]
    (a : V → ℝ) (ha : ∀ i, 0 < a i) (P : V ≃ V) :
    (Fintype.card V : ℝ) *
        ((∑ i, Real.log (2 * a i)) + (∑ i, Real.log (a i + a (P i)))) ≤
      2 * ∑ i, ∑ j, Real.log (a i + a j) := by
  classical
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun (i : V) _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun (j : V) _ =>
      four_point (ha i) (ha (P i)) (ha j) (ha (P j))))
  have hdiag : (∑ i, Real.log (2 * a (P i))) = ∑ i, Real.log (2 * a i) :=
    P.sum_comp (fun i => Real.log (2 * a i))
  have hright (i : V) :
      (∑ j, Real.log (a i + a (P j))) = ∑ j, Real.log (a i + a j) :=
    P.sum_comp (fun j => Real.log (a i + a j))
  have hleft :
      (∑ i, ∑ j, Real.log (a (P i) + a j)) = ∑ i, ∑ j, Real.log (a i + a j) :=
    P.sum_comp (fun i => ∑ j, Real.log (a i + a j))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, hdiag, hright, hleft] at hsum
  linarith only [hsum]

/-- The requested positive-cardinality, involutive-permutation formulation. -/
theorem involutive_sum_le {V : Type*} [Fintype V] {n : ℕ}
    (hn : n = Fintype.card V) (_hn_pos : 0 < n)
    (a : V → ℝ) (ha : ∀ i, 0 < a i) (P : V ≃ V)
    (_hP : ∀ i, P (P i) = i) :
    (n : ℝ) *
        ((∑ i, Real.log (2 * a i)) + (∑ i, Real.log (a i + a (P i)))) ≤
      2 * ∑ i, ∑ j, Real.log (a i + a j) := by
  simpa only [hn] using permutation_sum_le a ha P

end LogMatching
