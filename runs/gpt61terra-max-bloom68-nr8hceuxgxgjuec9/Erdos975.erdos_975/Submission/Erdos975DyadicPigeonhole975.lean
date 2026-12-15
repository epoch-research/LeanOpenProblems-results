import Mathlib

/-!
# A finite weighted dyadic pigeonhole principle

A finite set of particles has positive weights, each lying below the geometric
scale `Q/(R 2^j)` attached to its index `j`.  If the total weight is at least
`Q/8`, some index `j` contains more than `R(j+1)/100` particles.  This is the
quantitative pigeonhole inequality in Erdős's prime-band argument.
-/

open Finset
namespace Erdos975DyadicPigeonhole975

/-- Exact finite sum for the arithmetic-geometric series used below. -/
theorem sum_arith_geometric_eq (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1) / (2 : ℝ) ^ i) =
      4 - (2 * (n : ℝ) + 4) / (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
      have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp
      ring

/-- Every finite partial sum of `∑ (j+1)/2^j` is at most four. -/
theorem sum_arith_geometric_le_four (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1) / (2 : ℝ) ^ i) ≤ 4 := by
  rw [sum_arith_geometric_eq]
  have h : 0 ≤ (2 * (n : ℝ) + 4) / (2 : ℝ) ^ n := by positivity
  linarith

/-- The weighted finite pigeonhole principle.  The real strict inequality in
the conclusion is slightly stronger than the integer floor needed later. -/
theorem exists_large_geometric_fiber {α : Type*} (s : Finset α) (index : α → ℕ)
    (w : α → ℝ) (R Q : ℝ) (hR : 0 < R) (hQ : 0 < Q)
    (hupper : ∀ a ∈ s, w a ≤ Q / (R * (2 : ℝ) ^ index a))
    (hmass : Q / 8 ≤ ∑ a ∈ s, w a) :
    ∃ j : ℕ, R * ((j : ℝ) + 1) / 100 <
      ((s.filter (fun a ↦ index a = j)).card : ℝ) := by
  classical
  by_contra h
  have hfiber (j : ℕ) :
      ((s.filter (fun a ↦ index a = j)).card : ℝ) ≤ R * ((j : ℝ) + 1) / 100 := by
    exact le_of_not_gt (fun hh ↦ h ⟨j, hh⟩)
  let n := s.sup index + 1
  have hmap : ∀ a ∈ s, index a ∈ Finset.range n := by
    intro a ha
    apply Finset.mem_range.mpr
    have hh := Finset.le_sup (f := index) ha
    dsimp [n]
    omega
  have hsum : (∑ a ∈ s, w a) ≤ Q / 100 *
      (∑ j ∈ Finset.range n, ((j : ℝ) + 1) / (2 : ℝ) ^ j) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap w, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    let fiber := s.filter (fun a ↦ index a = j)
    have hden : 0 < R * (2 : ℝ) ^ j := by positivity
    calc
      (∑ a ∈ s with index a = j, w a) ≤
          ∑ _a ∈ fiber, Q / (R * (2 : ℝ) ^ j) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' := Finset.mem_filter.mp ha
        have hh := hupper a ha'.1
        simpa only [ha'.2] using hh
      _ = (fiber.card : ℝ) * (Q / (R * (2 : ℝ) ^ j)) := by simp
      _ ≤ (R * ((j : ℝ) + 1) / 100) * (Q / (R * (2 : ℝ) ^ j)) :=
        mul_le_mul_of_nonneg_right (hfiber j) (by positivity)
      _ = Q / 100 * (((j : ℝ) + 1) / (2 : ℝ) ^ j) := by
        field_simp
  have hle : (∑ a ∈ s, w a) ≤ Q / 25 := by
    calc
      _ ≤ Q / 100 * (∑ j ∈ Finset.range n, ((j : ℝ) + 1) / (2 : ℝ) ^ j) := hsum
      _ ≤ Q / 100 * 4 := mul_le_mul_of_nonneg_left (sum_arith_geometric_le_four n) (by positivity)
      _ = Q / 25 := by ring
  linarith

/-- Every `x ∈ (0,1]` lies in a uniquely-indexable dyadic half-open interval.
Only existence is used; the lower endpoint is excluded and the upper included. -/
theorem exists_dyadic_interval (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ j : ℕ, 1 / (2 : ℝ) ^ (j + 1) < x ∧ x ≤ 1 / (2 : ℝ) ^ j := by
  classical
  have hex : ∃ j : ℕ, 1 / (2 : ℝ) ^ (j + 1) < x := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
    have hn2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
    have hnx : 1 / x < (2 : ℝ) ^ n := hn.trans hn2
    have hmul : 1 < (2 : ℝ) ^ n * x := by
      have h := (div_lt_iff₀ hx).mp hnx
      nlinarith
    refine ⟨n, (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ (n + 1))).mpr ?_⟩
    rw [pow_succ]
    have hp : 0 < (2 : ℝ) ^ n := by positivity
    nlinarith
  let j := Nat.find hex
  have hj : 1 / (2 : ℝ) ^ (j + 1) < x := Nat.find_spec hex
  refine ⟨j, hj, ?_⟩
  by_cases hzero : j = 0
  · simpa [hzero] using hx1
  · have hpred : j - 1 < j := by omega
    have hmin := Nat.find_min hex hpred
    have heq : j - 1 + 1 = j := by omega
    rw [heq] at hmin
    exact le_of_not_gt hmin

#print axioms sum_arith_geometric_eq
#print axioms sum_arith_geometric_le_four
#print axioms exists_large_geometric_fiber
#print axioms exists_dyadic_interval

end Erdos975DyadicPigeonhole975
