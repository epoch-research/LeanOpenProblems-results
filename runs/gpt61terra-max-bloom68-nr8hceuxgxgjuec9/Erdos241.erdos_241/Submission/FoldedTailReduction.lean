import Mathlib

/-!
Abstract finite-sum step for the popular folded-difference reduction.
The four-lift and zero-fiber estimates are explicit hypotheses, not proved by
this file. No Erdős conjecture or admitted declaration is used.
-/

open Finset
namespace IndependentUpperTail

variable {G : Type*} [Fintype G] [DecidableEq G] [Zero G]

/-- The tail of a nonnegative representation function outside the exceptional
    set. Nonnegativity of the function is not needed for the summation lemma. -/
def tail (nu : G → ℝ) (E : Finset G) (k : ℝ) : ℝ :=
  ∑ x ∈ (univ \ E), max (nu x - k) 0

/-- Counting by the zero fiber, exceptional fibers, and the positive tail. -/
theorem finite_tail_count (nu : G → ℝ) (E : Finset G) (k d : ℝ)
    (hk : 0 ≤ k) (hz : 0 ∈ E)
    (hcard : ((E.erase 0).card : ℝ) ≤ d)
    (hzero : nu 0 ≤ d + 4*k)
    (hcap : ∀ x ∈ E, x ≠ 0 → nu x ≤ 8*k) :
    (∑ x, nu x) ≤ k*(Fintype.card G : ℝ) + tail nu E k + 8*k*d + d + 4*k := by
  classical
  have hEr : (∑ x ∈ E.erase 0, nu x) ≤ ((E.erase 0).card : ℝ) * (8*k) := by
    calc
      _ ≤ ∑ _x ∈ E.erase 0, (8*k) := by
        apply Finset.sum_le_sum
        intro x hx
        exact hcap x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
      _ = ((E.erase 0).card : ℝ) * (8*k) := by simp
  have hEr' : (∑ x ∈ E.erase 0, nu x) ≤ 8*k*d := by
    have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 8*k by positivity)
    nlinarith
  have hout : (∑ x ∈ (univ \ E), nu x) ≤
      ((univ \ E).card : ℝ) * k + tail nu E k := by
    calc
      _ ≤ ∑ x ∈ (univ \ E), (k + max (nu x - k) 0) := by
        apply Finset.sum_le_sum
        intro x hx
        have hmax := le_max_left (nu x - k) 0
        linarith
      _ = ((univ \ E).card : ℝ) * k + tail nu E k := by
        simp [tail, Finset.sum_add_distrib]
  have hcard_out : (((univ \ E).card : ℕ) : ℝ) ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast Finset.card_le_univ (univ \ E)
  have hout' : (∑ x ∈ (univ \ E), nu x) ≤
      (Fintype.card G : ℝ)*k + tail nu E k := by
    have hm := mul_le_mul_of_nonneg_right hcard_out hk
    linarith
  have hsplit := Finset.sum_sdiff (s₁ := E) (s₂ := univ) (f := nu) (Finset.subset_univ E)
  have herase := Finset.add_sum_erase E nu hz
  linarith

/-- Combine the finite summation with the already isolated algebraic step. -/
theorem finite_tail_cubic (nu : G → ℝ) (E : Finset G) (k d : ℝ)
    (hk : 0 < k) (hz : 0 ∈ E)
    (hcard : ((E.erase 0).card : ℝ) ≤ d)
    (hzero : nu 0 ≤ d + 4*k)
    (hcap : ∀ x ∈ E, x ≠ 0 → nu x ≤ 8*k)
    (hd : d = k*(k-1)) (hmass : (∑ x, nu x) = d^2) :
    k^3 ≤ (Fintype.card G : ℝ) + tail nu E k/k + 10*k^2 - 8*k + 3 := by
  have hh := finite_tail_count nu E k d (le_of_lt hk) hz hcard hzero hcap
  rw [hmass, hd] at hh
  have h1 : (k^3 - (Fintype.card G : ℝ) - 10*k^2 + 8*k - 3)*k ≤ tail nu E k := by
    nlinarith [hh]
  have h2 : k^3 - (Fintype.card G : ℝ) - 10*k^2 + 8*k - 3 ≤ tail nu E k/k :=
    (le_div_iff₀ hk).2 h1
  linarith

#print axioms finite_tail_count
#print axioms finite_tail_cubic
end IndependentUpperTail
