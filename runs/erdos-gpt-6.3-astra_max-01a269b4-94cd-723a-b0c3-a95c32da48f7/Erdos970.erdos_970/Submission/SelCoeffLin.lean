import Submission.SelDef

/-!
# Selberg weights on an arbitrary divisor ideal

First work on a finite divisor-closed family `S` of squarefree numbers. The linear
weight `lin S i` is the coefficient of the divisibility test at `i` in the sum
of the orthogonal sieve functions indexed by `S`. In the formal mean of the
square, the product of tests at `i,j` has mean `1 / lcm i j`. This file computes
that mean by diagonalising the quadratic form with the totient identity.
-/

set_option autoImplicit false
noncomputable section
namespace E970.SelCoeff
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The family on which we construct the initial sieve weights. -/
structure Family (S : Finset ℕ) : Prop where
  one : 1 ∈ S
  sf : ∀ i ∈ S, Squarefree i
  down : ∀ {i j : ℕ}, i ∈ S → j ∣ i → j ∈ S

variable {S : Finset ℕ}

/-- `lin S i` collects the terms `μ(i) i / φ(r)` over multiples `r` of `i`. -/
def lin (S : Finset ℕ) (i : ℕ) : ℝ :=
  (i : ℝ) * ((μ i : ℝ) * ∑ r ∈ S with i ∣ r, 1 / (r.totient : ℝ))

/-- Formal mean of the square of a weighted sum of divisibility tests. -/
def quad (S : Finset ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, u i * u j / (Nat.lcm i j : ℝ)

theorem lin_one (S : Finset ℕ) : lin S 1 = mass S := by
  simp [lin, mass]

private lemma sum_mu (n : ℕ) :
    (∑ i ∈ n.divisors, (μ i : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ ↦ f n)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply] using h

/-- The zeta-Möbius cancellation on the interval `[k,r]` of divisors. -/
private lemma mu_interval (k : ℕ) {r : ℕ} (hr : Squarefree r) :
    (∑ i ∈ r.divisors with k ∣ i, (μ i : ℝ)) = if k = r then (μ k : ℝ) else 0 := by
  by_cases h : k ∣ r
  · obtain ⟨n, rfl⟩ := h
    have hk : 0 < k := Nat.pos_of_ne_zero (left_ne_zero_of_mul hr.ne_zero)
    have hn : n ≠ 0 := right_ne_zero_of_mul hr.ne_zero
    calc
      _ = (μ k : ℝ) * ∑ j ∈ n.divisors, (μ j : ℝ) := by
        rw [mul_sum]
        symm
        refine sum_bij (fun j _ ↦ k * j) ?_ ?_ ?_ ?_
        · intro j hj
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
            ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hj), hr.ne_zero⟩,
            Nat.dvd_mul_right k j⟩
        · exact fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hk he
        · intro i hi
          obtain ⟨hi', ⟨j, rfl⟩⟩ := mem_filter.mp hi
          exact ⟨j, Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hk).mp
            (Nat.dvd_of_mem_divisors hi'), hn⟩, rfl⟩
        · intro j hj
          have hkj := Squarefree.squarefree_of_dvd
            (Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hj)) hr
          rw [isMultiplicative_moebius.map_mul_of_coprime
            (Nat.coprime_of_squarefree_mul hkj), Int.cast_mul]
      _ = _ := by
        rw [sum_mu]
        by_cases hn1 : n = 1
        · simp [hn1]
        have hne : k ≠ k * n := fun he ↦ hn1 <|
          Nat.eq_of_mul_eq_mul_left hk (he.symm.trans (Nat.mul_one k).symm)
        simp [hn1, hne]
  · rw [if_neg (show k ≠ r from fun e ↦ h (e ▸ dvd_refl _))]
    apply sum_eq_zero
    intro i hi
    exact (h ((mem_filter.mp hi).2.trans (Nat.dvd_of_mem_divisors (mem_filter.mp hi).1))).elim

/-- In the diagonal coordinates the weight is simply `μ(k) / φ(k)`. -/
private lemma sum_lin_div (hS : Family S) {k : ℕ} (hk : k ∈ S) :
    (∑ i ∈ S with k ∣ i, lin S i / i) = (μ k : ℝ) * (1 / k.totient) := by
  calc
    _ = ∑ i ∈ S with k ∣ i, ∑ r ∈ S with i ∣ r, (μ i : ℝ) * (1 / r.totient) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (hS.sf i (mem_filter.mp hi).1).ne_zero
      rw [lin, mul_div_cancel_left₀ _ hi0, mul_sum]
    _ = ∑ r ∈ S, ∑ i ∈ r.divisors with k ∣ i, (μ i : ℝ) * (1 / r.totient) := by
      apply sum_comm'
      intro i r
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨fun ⟨⟨_, hki⟩, hr, hir⟩ ↦ ⟨⟨⟨hir, (hS.sf r hr).ne_zero⟩, hki⟩, hr⟩,
        fun ⟨⟨⟨hir, _⟩, hki⟩, hr⟩ ↦ ⟨⟨hS.down hr hir, hki⟩, hr, hir⟩⟩
    _ = ∑ r ∈ S, if k = r then (μ k : ℝ) * (1 / r.totient) else 0 := by
      refine sum_congr rfl fun r hr ↦ ?_
      rw [← sum_mul, mu_interval k (hS.sf r hr), ite_mul, zero_mul]
    _ = _ := sum_ite_eq_of_mem S k _ hk

private lemma sum_phi (n : ℕ) : (∑ k ∈ n.divisors, (k.totient : ℝ)) = n := by
  exact_mod_cast Nat.sum_totient n

private lemma sum_phi_gcd (hS : Family S) {i j : ℕ} (hi : i ∈ S) :
    (∑ k ∈ S with k ∣ Nat.gcd i j, (k.totient : ℝ)) = Nat.gcd i j := by
  have hg := hS.down hi (Nat.gcd_dvd_left i j)
  have he : S.filter (· ∣ Nat.gcd i j) = (Nat.gcd i j).divisors := by
    ext k
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun h ↦ ⟨h.2, (hS.sf _ hg).ne_zero⟩, fun h ↦ ⟨hS.down hg h.1, h.1⟩⟩
  rw [he, sum_phi]

/-- `1/[i,j] = (∑ k | gcd(i,j), φ(k))/(ij)` factors the formal mean into
squares indexed by the common divisors `k`. -/
private lemma quad_diag (hS : Family S) (u : ℕ → ℝ) :
    quad S u = ∑ k ∈ S, (k.totient : ℝ) * (∑ i ∈ S with k ∣ i, u i / i) ^ 2 := by
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, if k ∣ Nat.gcd i j then
          (k.totient : ℝ) * (u i / i) * (u j / j) else 0 := by
      refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ ?_
      rw [← sum_filter, ← sum_mul, ← sum_mul, sum_phi_gcd hS hi]
      have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (hS.sf i hi).ne_zero
      have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (hS.sf j hj).ne_zero
      have hl : (Nat.lcm i j : ℝ) ≠ 0 := by
        exact_mod_cast Nat.lcm_ne_zero (hS.sf i hi).ne_zero (hS.sf j hj).ne_zero
      have hg : (Nat.gcd i j : ℝ) * (Nat.lcm i j : ℝ) = i * j := by
        exact_mod_cast Nat.gcd_mul_lcm i j
      field_simp
      linear_combination -(u i * u j) * hg
    _ = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, if k ∣ Nat.gcd i j then
          (k.totient : ℝ) * (u i / i) * (u j / j) else 0 := by
      rw [eq_comm, sum_comm, sum_congr rfl fun _ _ ↦ sum_comm]
    _ = _ := by
      simp_rw [← sum_filter, sq, sum_mul, mul_sum, sum_filter, ite_sum_zero,
        ← ite_and, Nat.dvd_gcd_iff, mul_assoc]

/-- Orthogonality gives the mass, not its square, in the main term. -/
theorem quad_lin (hS : Family S) : quad S (lin S) = mass S := by
  rw [quad_diag hS]
  refine sum_congr rfl fun k hk ↦ ?_
  have hp : (k.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hS.sf k hk).ne_zero)).ne'
  have hm : (μ k : ℝ)^2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree (hS.sf k hk)
  rw [sum_lin_div hS hk, mul_pow, hm]
  field_simp

end E970.SelCoeff
