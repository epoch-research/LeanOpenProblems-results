import FormalConjecturesUtil

/-!
# Partial results for Erdős problem 647

Write `σ 0 m` for the number of divisors of `m`.  `sup_iff_offsets` is an
exact reformulation of the full bound, including every offset up to `n`;
`solution_24_exact` computes the excluded endpoint.  The remaining
witness theorems give necessary conditions for any `n > 24` satisfying
that full bound.  In particular, `Erdos647More.witness_360360_dvd` proves
that such an `n` must be divisible by 360360.

These are intermediate results only.  They do not prove the existence or
the nonexistence of a witness above 24, and they do not import or use the
unresolved statements in `Submission.Spec`.
-/
open scoped ArithmeticFunction.sigma
open ArithmeticFunction
namespace Erdos647Research

theorem sup_iff (n : ℕ) :
    (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2 ↔
      ∀ m : ℕ, m < n → m + σ 0 m ≤ n + 2 := by
  rw [ciSup_le_iff' (Finite.bddAbove_range _)]
  constructor
  · intro h m hm
    exact h ⟨m, hm⟩
  · intro h m
    exact h m m.isLt

theorem sup_iff_offsets (n : ℕ) :
    ((⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) ↔
      ∀ d : ℕ, 1 ≤ d → d ≤ n → σ 0 (n - d) ≤ d + 2 := by
  rw [sup_iff]
  constructor
  · intro h d hd hdn
    have hh := h (n-d) (by omega)
    omega
  · intro h m hm
    have hh := h (n-m) (by omega) (by omega)
    have heq : n - (n-m) = m := by omega
    rw [heq] at hh
    omega

theorem twenty_four_pointwise :
    ∀ m : ℕ, m < 24 → m + σ 0 m ≤ 26 := by
  intro m hm
  interval_cases m <;> decide

theorem solution_24 : (⨆ m : Fin 24, (m : ℕ) + σ 0 m) ≤ 26 := by
  have h := (sup_iff 24).mpr twenty_four_pointwise
  simpa using h

/-- The excluded endpoint is genuinely sharp: the maximum is attained at 22. -/
theorem solution_24_exact : (⨆ m : Fin 24, (m : ℕ) + σ 0 m) = 26 := by
  apply le_antisymm solution_24
  have hh := le_ciSup (Finite.bddAbove_range (fun m : Fin 24 => (m : ℕ) + σ 0 m))
    (⟨22, by decide⟩ : Fin 24)
  have hv : (22 : ℕ) + σ 0 22 = 26 := by decide
  simpa [hv] using hh

/-- Computable check of the finite interval, using ordinary natural-number divisors. -/
def good (n : ℕ) : Bool :=
  (List.range n).all fun m => decide (m + σ 0 m ≤ n + 2)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem no_solution_through_120_compute :
    (List.range 96).all (fun k => !good (k + 25)) = true := by
  decide

theorem good_iff (n : ℕ) : good n = true ↔
    ∀ m : ℕ, m < n → m + σ 0 m ≤ n + 2 := by
  simp [good, List.all_eq_true]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem small_exact_bool (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 24) :
    good n = true ↔ n ∈ ({1,2,3,4,5,6,8,10,12,24} : Finset ℕ) := by
  interval_cases n <;> decide

theorem small_exact (n : ℕ) (hlo : 1 ≤ n) (hhi : n ≤ 24) :
    ((⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) ↔
      n ∈ ({1,2,3,4,5,6,8,10,12,24} : Finset ℕ) := by
  rw [sup_iff, ← good_iff]
  exact small_exact_bool n hlo hhi

theorem no_solution_through_120 (n : ℕ) (hlo : 24 < n) (hhi : n ≤ 120) :
    ¬ ((⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) := by
  intro h
  have hi : n - 25 ∈ List.range 96 := List.mem_range.mpr (by omega)
  have hcheck := (List.all_eq_true.mp no_solution_through_120_compute) (n - 25) hi
  have hn : n - 25 + 25 = n := by omega
  rw [hn] at hcheck
  have ht : good n = true := (good_iff n).mpr ((sup_iff n).mp h)
  simp [ht] at hcheck

theorem witness_even (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : Even n := by
  have hpoint := (sup_iff n).mp h
  rw [Nat.even_iff]
  by_contra hodd
  have hmod : n % 2 = 1 := by omega
  let m := n - 1
  have hm : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  have h2 : 2 < m / 2 := by dsimp [m]; omega
  have hm2 : m / 2 < m := by dsimp [m]; omega
  have hsub : ({1, 2, m / 2, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hm, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
  have hcard : ({1, 2, m / 2, m} : Finset ℕ).card = 4 := by
    have ha : (1 : ℕ) ≠ 2 := by decide
    have hb : (1 : ℕ) ≠ m / 2 := by omega
    have hc : (1 : ℕ) ≠ m := by omega
    have hd : (2 : ℕ) ≠ m / 2 := by omega
    have he : (2 : ℕ) ≠ m := by omega
    have hf : m / 2 ≠ m := by omega
    simp [ha, hb, hc, hd, he, hf]
  have hlarge : 4 ≤ σ 0 m := by
    rw [sigma_zero_apply, ← hcard]
    exact Finset.card_le_card hsub
  have hbound := hpoint m (by dsimp [m]; omega)
  dsimp [m] at hbound hlarge
  omega

theorem witness_four_dvd (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 4 ∣ n := by
  have hpoint := (sup_iff n).mp h
  have heven := (Nat.even_iff.mp (witness_even n hn h))
  by_contra h4
  have hmod : n % 4 = 2 := by
    have : n % 4 ≠ 0 := by intro h0; exact h4 (Nat.dvd_of_mod_eq_zero h0)
    omega
  let m := n - 2
  have hm4 : 4 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
  have hm2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 4) hm4
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  have hlo : 4 < m / 2 := by dsimp [m]; omega
  have hhi : m / 2 < m := by dsimp [m]; omega
  have hsub : ({1, 2, 4, m / 2, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hm2, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hm4, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm2, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
  have hcard : ({1, 2, 4, m / 2, m} : Finset ℕ).card = 5 := by
    have ha : (1 : ℕ) ≠ 2 := by decide
    have hb : (1 : ℕ) ≠ 4 := by decide
    have hc : (2 : ℕ) ≠ 4 := by decide
    have hd : (1 : ℕ) ≠ m / 2 := by omega
    have he : (1 : ℕ) ≠ m := by omega
    have hf : (2 : ℕ) ≠ m / 2 := by omega
    have hg : (2 : ℕ) ≠ m := by omega
    have hh : (4 : ℕ) ≠ m / 2 := by omega
    have hi : (4 : ℕ) ≠ m := by omega
    have hj : m / 2 ≠ m := by omega
    simp [ha, hb, hc, hd, he, hf, hg, hh, hi, hj]
  have hlarge : 5 ≤ σ 0 m := by
    rw [sigma_zero_apply, ← hcard]
    exact Finset.card_le_card hsub
  have hbound := hpoint m (by dsimp [m]; omega)
  dsimp [m] at hbound hlarge
  omega

theorem witness_eight_dvd (n : ℕ) (hn : 36 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 8 ∣ n := by
  have hpoint := (sup_iff n).mp h
  have hfour := witness_four_dvd n (by omega) h
  have hfourmod : n % 4 = 0 := Nat.mod_eq_zero_of_dvd hfour
  by_contra h8
  have hmod : n % 8 = 4 := by
    have : n % 8 ≠ 0 := by intro h0; exact h8 (Nat.dvd_of_mod_eq_zero h0)
    omega
  let m := n - 4
  have hm8 : 8 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
  have hm4 : 4 ∣ m := dvd_trans (by decide : 4 ∣ 8) hm8
  have hm2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 8) hm8
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  have hlo : 8 < m / 4 := by dsimp [m]; omega
  have hmid : m / 4 < m / 2 := by dsimp [m]; omega
  have hhi : m / 2 < m := by dsimp [m]; omega
  have hsub : ({1, 2, 4, 8, m / 4, m / 2, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hm2, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hm4, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨hm8, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm4, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm2, hm0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
  have hcard : ({1, 2, 4, 8, m / 4, m / 2, m} : Finset ℕ).card = 7 := by
    simp (disch := omega) [Finset.card_insert_eq_ite]
    split_ifs <;> omega
  have hlarge : 7 ≤ σ 0 m := by
    rw [sigma_zero_apply, ← hcard]
    exact Finset.card_le_card hsub
  have hbound := hpoint m (by dsimp [m]; omega)
  dsimp [m] at hbound hlarge
  omega

theorem witness_three_dvd (n : ℕ) (hn : 36 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 3 ∣ n := by
  have hpoint := (sup_iff n).mp h
  have heven := Nat.even_iff.mp (witness_even n (by omega) h)
  by_contra h3
  have hmod : n % 3 = 1 ∨ n % 3 = 2 := by
    have : n % 3 ≠ 0 := by intro h0; exact h3 (Nat.dvd_of_mod_eq_zero h0)
    omega
  rcases hmod with hmod | hmod
  · let m := n - 1
    have hm3 : 3 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 3 < m / 3 := by dsimp [m]; omega
    have hhi : m / 3 < m := by dsimp [m]; omega
    have hsub : ({1, 3, m / 3, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 3, m / 3, m} : Finset ℕ).card = 4 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 4 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega
  · let m := n - 2
    have hm3 : 3 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 3 < m / 2 := by dsimp [m]; omega
    have hhi : m / 2 < m := by dsimp [m]; omega
    have hsub : ({1, 2, 3, m / 2, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 2, 3, m / 2, m} : Finset ℕ).card = 5 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 5 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega

theorem witness_twenty_four_dvd (n : ℕ) (hn : 36 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 24 ∣ n := by
  have h8 := witness_eight_dvd n hn h
  have h3 := witness_three_dvd n hn h
  exact (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd h8 h3

set_option maxHeartbeats 3000000 in
theorem witness_nine_dvd (n : ℕ) (hn : 120 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 9 ∣ n := by
  have hpoint := (sup_iff n).mp h
  have heven := Nat.even_iff.mp (witness_even n (by omega) h)
  have hthree := witness_three_dvd n (by omega) h
  have h3mod : n % 3 = 0 := Nat.mod_eq_zero_of_dvd hthree
  by_contra h9
  have hmod : n % 9 = 3 ∨ n % 9 = 6 := by
    have : n % 9 ≠ 0 := by intro h0; exact h9 (Nat.dvd_of_mod_eq_zero h0)
    omega
  rcases hmod with hmod | hmod
  · let m := n - 3
    have hm9 : 9 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm3 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 9) hm9
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 9 < m / 9 := by dsimp [m]; omega
    have hmid : m / 9 < m / 3 := by dsimp [m]; omega
    have hhi : m / 3 < m := by dsimp [m]; omega
    have hsub : ({1, 3, 9, m / 9, m / 3, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm9, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm9, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 3, 9, m / 9, m / 3, m} : Finset ℕ).card = 6 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 6 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega
  · let m := n - 6
    have hm9 : 9 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm3 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 9) hm9
    have hm6 : 6 ∣ m := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd hm2 hm3
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 9 < m / 6 := by dsimp [m]; omega
    have hmid1 : m / 6 < m / 3 := by dsimp [m]; omega
    have hmid2 : m / 3 < m / 2 := by dsimp [m]; omega
    have hhi : m / 2 < m := by dsimp [m]; omega
    have hsub : ({1, 2, 3, 6, 9, m / 6, m / 3, m / 2, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm6, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm9, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm6, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 2, 3, 6, 9, m / 6, m / 3, m / 2, m} : Finset ℕ).card = 9 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 9 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega

set_option maxHeartbeats 3000000 in
theorem witness_five_dvd (n : ℕ) (hn : 120 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 5 ∣ n := by
  have hpoint := (sup_iff n).mp h
  have heven := Nat.even_iff.mp (witness_even n (by omega) h)
  have hthree := witness_three_dvd n (by omega) h
  have h3mod := Nat.mod_eq_zero_of_dvd hthree
  have hfour := witness_four_dvd n (by omega) h
  have h4mod := Nat.mod_eq_zero_of_dvd hfour
  by_contra h5
  have hmod : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    have : n % 5 ≠ 0 := by intro h0; exact h5 (Nat.dvd_of_mod_eq_zero h0)
    omega
  rcases hmod with hmod | hmod | hmod | hmod
  · let m := n - 1
    have hm5 : 5 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 5 < m / 5 := by dsimp [m]; omega
    have hhi : m / 5 < m := by dsimp [m]; omega
    have hsub : ({1, 5, m / 5, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm5, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm5, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 5, m / 5, m} : Finset ℕ).card = 4 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 4 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega
  · let m := n - 2
    have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm5 : 5 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 5 < m / 2 := by dsimp [m]; omega
    have hhi : m / 2 < m := by dsimp [m]; omega
    have hsub : ({1, 2, 5, m / 2, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm5, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 2, 5, m / 2, m} : Finset ℕ).card = 5 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 5 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega
  · let m := n - 3
    have hm3 : 3 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm5 : 5 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 5 < m / 5 := by dsimp [m]; omega
    have hmid1 : m / 5 < m / 3 := by dsimp [m]; omega
    have hhi : m / 3 < m := by dsimp [m]; omega
    have hsub : ({1, 3, 5, m / 5, m / 3, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm5, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm5, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 3, 5, m / 5, m / 3, m} : Finset ℕ).card = 6 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 6 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega
  · let m := n - 4
    have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm4 : 4 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm5 : 5 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 5 < m / 4 := by dsimp [m]; omega
    have hmid1 : m / 4 < m / 2 := by dsimp [m]; omega
    have hhi : m / 2 < m := by dsimp [m]; omega
    have hsub : ({1, 2, 4, 5, m / 4, m / 2, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm4, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm5, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm4, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 2, 4, 5, m / 4, m / 2, m} : Finset ℕ).card = 7 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 7 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega

theorem witness_360_dvd (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 360 ∣ n := by
  have h120 : 120 < n := by
    by_contra hle
    exact no_solution_through_120 n hn (by omega) h
  have h8 := witness_eight_dvd n (by omega) h
  have h9 := witness_nine_dvd n h120 h
  have h5 := witness_five_dvd n h120 h
  have h72 : 72 ∣ n := (show Nat.Coprime 8 9 by decide).mul_dvd_of_dvd_of_dvd h8 h9
  exact (show Nat.Coprime 72 5 by decide).mul_dvd_of_dvd_of_dvd h72 h5

set_option maxHeartbeats 5000000 in
theorem witness_seven_dvd (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 7 ∣ n := by
  have hpoint := (sup_iff n).mp h
  have h360 := witness_360_dvd n hn h
  have hn360 : 360 ≤ n := Nat.le_of_dvd (by omega) h360
  have h2mod : n % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 2 ∣ 360) h360)
  have h3mod : n % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 3 ∣ 360) h360)
  have h4mod : n % 4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 4 ∣ 360) h360)
  have h6mod : n % 6 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 6 ∣ 360) h360)
  have h12mod : n % 12 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 12 ∣ 360) h360)
  by_contra h7
  have hmod : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
    have : n % 7 ≠ 0 := by intro h0; exact h7 (Nat.dvd_of_mod_eq_zero h0)
    omega
  rcases hmod with hmod | hmod | hmod | hmod | hmod | hmod
  · let m := n - 1
    have hm7 : 7 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 7 < m / 7 := by dsimp [m]; omega
    have hhi : m / 7 < m := by dsimp [m]; omega
    have hsub : ({1, 7, m / 7, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm7, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm7, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 7, m / 7, m} : Finset ℕ).card = 4 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 4 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega
  · let m := n - 2
    have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm7 : 7 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 7 < m / 2 := by dsimp [m]; omega
    have hhi : m / 2 < m := by dsimp [m]; omega
    have hsub : ({1, 2, 7, m / 2, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm7, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 2, 7, m / 2, m} : Finset ℕ).card = 5 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 5 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega
  · let m := n - 3
    have hm3 : 3 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm7 : 7 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 7 < m / 7 := by dsimp [m]; omega
    have hmid1 : m / 7 < m / 3 := by dsimp [m]; omega
    have hhi : m / 3 < m := by dsimp [m]; omega
    have hsub : ({1, 3, 7, m / 7, m / 3, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm7, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm7, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 3, 7, m / 7, m / 3, m} : Finset ℕ).card = 6 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 6 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega
  · let m := n - 4
    have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm4 : 4 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm7 : 7 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 7 < m / 4 := by dsimp [m]; omega
    have hmid1 : m / 4 < m / 2 := by dsimp [m]; omega
    have hhi : m / 2 < m := by dsimp [m]; omega
    have hsub : ({1, 2, 4, 7, m / 4, m / 2, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm4, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm7, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm4, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 2, 4, 7, m / 4, m / 2, m} : Finset ℕ).card = 7 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 7 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega
  · let m := n - 12
    have hm7 : 7 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm12 : 12 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm84 : 84 ∣ m := (show Nat.Coprime 12 7 by decide).mul_dvd_of_dvd_of_dvd hm12 hm7
    have hm4 : 4 ∣ m := dvd_trans (by decide : 4 ∣ 84) hm84
    have hm2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 84) hm84
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 84 < m / 4 := by dsimp [m]; omega
    have hmid : m / 4 < m / 2 := by dsimp [m]; omega
    have hhi : m / 2 < m := by dsimp [m]; omega
    let F : Finset ℕ := {1, 2, 3, 4, 6, 7, 12, 14, 21, 28, 42, 84}
    have hFcard : F.card = 12 := by dsimp [F]; decide
    have hFbound : ∀ x ∈ F, x ≤ 84 := by
      intro x hx
      simp [F] at hx
      omega
    have hFsub : F ⊆ m.divisors := by
      intro x hx
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 1 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 2 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 3 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 4 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 6 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 7 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 12 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 14 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 21 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 28 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 42 ∣ 84) hm84, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_trans (by decide : 84 ∣ 84) hm84, hm0⟩
    have hnotm : m ∉ F := by
      intro hx
      have := hFbound m hx
      omega
    have hnotm2 : m / 2 ∉ insert m F := by
      intro hx
      simp only [Finset.mem_insert] at hx
      rcases hx with hx | hx
      · omega
      · have := hFbound (m / 2) hx; omega
    have hnotm4 : m / 4 ∉ insert (m / 2) (insert m F) := by
      intro hx
      simp only [Finset.mem_insert] at hx
      rcases hx with hx | hx | hx
      · omega
      · omega
      · have := hFbound (m / 4) hx; omega
    let S : Finset ℕ := insert (m / 4) (insert (m / 2) (insert m F))
    have hsub : S ⊆ m.divisors := by
      intro x hx
      simp only [S, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | rfl | hx
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm4, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
      · exact hFsub hx
    have hcard : S.card = 15 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem hnotm4, Finset.card_insert_of_notMem hnotm2,
          Finset.card_insert_of_notMem hnotm, hFcard]
    have hlarge : 15 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega
  · let m := n - 6
    have hm2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm3 : 3 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm6 : 6 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm7 : 7 ∣ m := Nat.dvd_of_mod_eq_zero (by dsimp [m]; omega)
    have hm0 : m ≠ 0 := by dsimp [m]; omega
    have hlo : 7 < m / 6 := by dsimp [m]; omega
    have hmid1 : m / 6 < m / 3 := by dsimp [m]; omega
    have hmid2 : m / 3 < m / 2 := by dsimp [m]; omega
    have hhi : m / 2 < m := by dsimp [m]; omega
    have hsub : ({1, 2, 3, 6, 7, m / 6, m / 3, m / 2, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨by simp, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm6, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨hm7, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm6, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm3, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm2, hm0⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl m, hm0⟩
    have hcard : ({1, 2, 3, 6, 7, m / 6, m / 3, m / 2, m} : Finset ℕ).card = 9 := by
      simp (disch := omega) [Finset.card_insert_eq_ite]
      split_ifs <;> omega
    have hlarge : 9 ≤ σ 0 m := by
      rw [sigma_zero_apply, ← hcard]
      exact Finset.card_le_card hsub
    have hbound := hpoint m (by dsimp [m]; omega)
    dsimp [m] at hbound hlarge
    omega


theorem witness_2520_dvd (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 2520 ∣ n := by
  have h360 := witness_360_dvd n hn h
  have h7 := witness_seven_dvd n hn h
  exact (show Nat.Coprime 360 7 by decide).mul_dvd_of_dvd_of_dvd h360 h7

end Erdos647Research

/- More kernel-checked divisor conditions. -/
open scoped ArithmeticFunction.sigma
open ArithmeticFunction
namespace Erdos647More
open Erdos647Research

theorem double_divisors (k m : ℕ) (hk : 0 < k) (hm : k * k < m) (hkm : k ∣ m) :
    2 * σ 0 k ≤ σ 0 m := by
  classical
  let q := m / k
  have hprod : k * q = m := Nat.mul_div_cancel' hkm
  have hq : k < q := by nlinarith
  have hqpos : 0 < q := by omega
  have hm0 : m ≠ 0 := by omega
  let A := k.divisors
  let B := A.image (fun a => a * q)
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hale : a ≤ k := Nat.divisor_le ha
    obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.mp hb
    have hbpos := Nat.pos_of_mem_divisors hbA
    nlinarith
  have hsub : A ∪ B ⊆ m.divisors := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact Nat.divisors_subset_of_dvd hm0 hkm ha
    · obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.mp ha
      apply Nat.mem_divisors.mpr
      constructor
      · have hbk : b ∣ k := (Nat.mem_divisors.mp hbA).1
        have h := Nat.mul_dvd_mul_right hbk q
        rw [hprod] at h
        exact h
      · exact hm0
  have hB : B.card = A.card := by
    apply Finset.card_image_of_injective
    intro a b h
    exact Nat.mul_right_cancel hqpos h
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hB] at hcard
  rw [sigma_zero_apply, sigma_zero_apply]
  dsimp [A] at hcard
  omega

/-- General residue obstruction, with a slightly weaker cutoff than the
smooth-divisor table: here the cutoff is `(d*p)^2 + d`. -/
theorem local_exclude (n d p : ℕ)
    (hpw : (d * p) * (d * p) + d < n) (hpos : 0 < d * p)
    (hcop : Nat.Coprime d p) (hdn : d ∣ n) (hpn : p ∣ n - d)
    (hcrit : d + 2 < 2 * σ 0 (d * p))
    (hpoint : ∀ m : ℕ, m < n → m + σ 0 m ≤ n + 2) : False := by
  have hdn' : d ∣ n - d := Nat.dvd_sub hdn (dvd_refl d)
  have hdpm : d * p ∣ n - d := hcop.mul_dvd_of_dvd_of_dvd hdn' hpn
  have hge := double_divisors (d*p) (n-d) hpos (by omega) hdpm
  have hdpos : 0 < d := by
    by_contra hh
    have : d = 0 := by omega
    simp [this] at hpos
  have htop := hpoint (n-d) (by omega)
  omega

/-- A finite set of explicit divisors gives a lower bound for sigma-zero. -/
theorem sigma_ge_of_divisors (m : ℕ) (S : Finset ℕ) (hm : m ≠ 0)
    (hS : ∀ a ∈ S, a ∣ m) : S.card ≤ σ 0 m := by
  rw [sigma_zero_apply]
  apply Finset.card_le_card
  intro a ha
  exact Nat.mem_divisors.mpr ⟨hS a ha, hm⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
/-- Every possible witness exceeds 100000, by 39 small explicit certificates. -/
theorem witness_gt_100000 (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 100000 < n := by
  have h2520 := witness_2520_dvd n hn h
  have hpoint := (sup_iff n).mp h
  by_contra hh
  have hsmall : n ≤ 100000 := by omega
  obtain ⟨k, rfl⟩ := h2520
  have hk0 : 1 ≤ k := by nlinarith
  have hk : k ≤ 39 := by nlinarith
  interval_cases k
  · have hb := hpoint 2519 (by omega)
    have hbad : 4 ≤ σ 0 2519 := by
      have hs : ({1, 11, 229, 2519} : Finset ℕ).card ≤ σ 0 2519 := by
        apply sigma_ge_of_divisors 2519 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 11, 229, 2519} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 5038 (by omega)
    have hbad : 5 ≤ σ 0 5038 := by
      have hs : ({1, 2, 11, 22, 229} : Finset ℕ).card ≤ σ 0 5038 := by
        apply sigma_ge_of_divisors 5038 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 2, 11, 22, 229} : Finset ℕ).card = 5 := by decide
      omega
    omega
  · have hb := hpoint 7557 (by omega)
    have hbad : 6 ≤ σ 0 7557 := by
      have hs : ({1, 3, 11, 33, 229, 687} : Finset ℕ).card ≤ σ 0 7557 := by
        apply sigma_ge_of_divisors 7557 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 3, 11, 33, 229, 687} : Finset ℕ).card = 6 := by decide
      omega
    omega
  · have hb := hpoint 10076 (by omega)
    have hbad : 7 ≤ σ 0 10076 := by
      have hs : ({1, 2, 4, 11, 22, 44, 229} : Finset ℕ).card ≤ σ 0 10076 := by
        apply sigma_ge_of_divisors 10076 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 2, 4, 11, 22, 44, 229} : Finset ℕ).card = 7 := by decide
      omega
    omega
  · have hb := hpoint 12599 (by omega)
    have hbad : 4 ≤ σ 0 12599 := by
      have hs : ({1, 43, 293, 12599} : Finset ℕ).card ≤ σ 0 12599 := by
        apply sigma_ge_of_divisors 12599 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 43, 293, 12599} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 15119 (by omega)
    have hbad : 4 ≤ σ 0 15119 := by
      have hs : ({1, 13, 1163, 15119} : Finset ℕ).card ≤ σ 0 15119 := by
        apply sigma_ge_of_divisors 15119 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 13, 1163, 15119} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 17639 (by omega)
    have hbad : 4 ≤ σ 0 17639 := by
      have hs : ({1, 31, 569, 17639} : Finset ℕ).card ≤ σ 0 17639 := by
        apply sigma_ge_of_divisors 17639 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 31, 569, 17639} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 20159 (by omega)
    have hbad : 4 ≤ σ 0 20159 := by
      have hs : ({1, 19, 1061, 20159} : Finset ℕ).card ≤ σ 0 20159 := by
        apply sigma_ge_of_divisors 20159 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 19, 1061, 20159} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 22678 (by omega)
    have hbad : 5 ≤ σ 0 22678 := by
      have hs : ({1, 2, 17, 23, 29} : Finset ℕ).card ≤ σ 0 22678 := by
        apply sigma_ge_of_divisors 22678 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 2, 17, 23, 29} : Finset ℕ).card = 5 := by decide
      omega
    omega
  · have hb := hpoint 25199 (by omega)
    have hbad : 4 ≤ σ 0 25199 := by
      have hs : ({1, 113, 223, 25199} : Finset ℕ).card ≤ σ 0 25199 := by
        apply sigma_ge_of_divisors 25199 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 113, 223, 25199} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 27719 (by omega)
    have hbad : 4 ≤ σ 0 27719 := by
      have hs : ({1, 53, 523, 27719} : Finset ℕ).card ≤ σ 0 27719 := by
        apply sigma_ge_of_divisors 27719 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 53, 523, 27719} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 30239 (by omega)
    have hbad : 4 ≤ σ 0 30239 := by
      have hs : ({1, 11, 2749, 30239} : Finset ℕ).card ≤ σ 0 30239 := by
        apply sigma_ge_of_divisors 30239 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 11, 2749, 30239} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 32759 (by omega)
    have hbad : 4 ≤ σ 0 32759 := by
      have hs : ({1, 17, 41, 47} : Finset ℕ).card ≤ σ 0 32759 := by
        apply sigma_ge_of_divisors 32759 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 17, 41, 47} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 35278 (by omega)
    have hbad : 5 ≤ σ 0 35278 := by
      have hs : ({1, 2, 31, 62, 569} : Finset ℕ).card ≤ σ 0 35278 := by
        apply sigma_ge_of_divisors 35278 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 2, 31, 62, 569} : Finset ℕ).card = 5 := by decide
      omega
    omega
  · have hb := hpoint 37797 (by omega)
    have hbad : 6 ≤ σ 0 37797 := by
      have hs : ({1, 3, 43, 129, 293, 879} : Finset ℕ).card ≤ σ 0 37797 := by
        apply sigma_ge_of_divisors 37797 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 3, 43, 129, 293, 879} : Finset ℕ).card = 6 := by decide
      omega
    omega
  · have hb := hpoint 40319 (by omega)
    have hbad : 4 ≤ σ 0 40319 := by
      have hs : ({1, 23, 1753, 40319} : Finset ℕ).card ≤ σ 0 40319 := by
        apply sigma_ge_of_divisors 40319 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 23, 1753, 40319} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 42837 (by omega)
    have hbad : 6 ≤ σ 0 42837 := by
      have hs : ({1, 3, 109, 131, 327, 393} : Finset ℕ).card ≤ σ 0 42837 := by
        apply sigma_ge_of_divisors 42837 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 3, 109, 131, 327, 393} : Finset ℕ).card = 6 := by decide
      omega
    omega
  · have hb := hpoint 45359 (by omega)
    have hbad : 4 ≤ σ 0 45359 := by
      have hs : ({1, 67, 677, 45359} : Finset ℕ).card ≤ σ 0 45359 := by
        apply sigma_ge_of_divisors 45359 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 67, 677, 45359} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 47879 (by omega)
    have hbad : 4 ≤ σ 0 47879 := by
      have hs : ({1, 13, 29, 127} : Finset ℕ).card ≤ σ 0 47879 := by
        apply sigma_ge_of_divisors 47879 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 13, 29, 127} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 50399 (by omega)
    have hbad : 4 ≤ σ 0 50399 := by
      have hs : ({1, 101, 499, 50399} : Finset ℕ).card ≤ σ 0 50399 := by
        apply sigma_ge_of_divisors 50399 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 101, 499, 50399} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 52917 (by omega)
    have hbad : 6 ≤ σ 0 52917 := by
      have hs : ({1, 3, 31, 93, 569, 1707} : Finset ℕ).card ≤ σ 0 52917 := by
        apply sigma_ge_of_divisors 52917 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 3, 31, 93, 569, 1707} : Finset ℕ).card = 6 := by decide
      omega
    omega
  · have hb := hpoint 55438 (by omega)
    have hbad : 5 ≤ σ 0 55438 := by
      have hs : ({1, 2, 53, 106, 523} : Finset ℕ).card ≤ σ 0 55438 := by
        apply sigma_ge_of_divisors 55438 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 2, 53, 106, 523} : Finset ℕ).card = 5 := by decide
      omega
    omega
  · have hb := hpoint 57959 (by omega)
    have hbad : 4 ≤ σ 0 57959 := by
      have hs : ({1, 11, 121, 479} : Finset ℕ).card ≤ σ 0 57959 := by
        apply sigma_ge_of_divisors 57959 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 11, 121, 479} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 60479 (by omega)
    have hbad : 4 ≤ σ 0 60479 := by
      have hs : ({1, 197, 307, 60479} : Finset ℕ).card ≤ σ 0 60479 := by
        apply sigma_ge_of_divisors 60479 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 197, 307, 60479} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 62999 (by omega)
    have hbad : 4 ≤ σ 0 62999 := by
      have hs : ({1, 73, 863, 62999} : Finset ℕ).card ≤ σ 0 62999 := by
        apply sigma_ge_of_divisors 62999 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 73, 863, 62999} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 65518 (by omega)
    have hbad : 5 ≤ σ 0 65518 := by
      have hs : ({1, 2, 17, 34, 41} : Finset ℕ).card ≤ σ 0 65518 := by
        apply sigma_ge_of_divisors 65518 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 2, 17, 34, 41} : Finset ℕ).card = 5 := by decide
      omega
    omega
  · have hb := hpoint 68039 (by omega)
    have hbad : 4 ≤ σ 0 68039 := by
      have hs : ({1, 19, 3581, 68039} : Finset ℕ).card ≤ σ 0 68039 := by
        apply sigma_ge_of_divisors 68039 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 19, 3581, 68039} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 70559 (by omega)
    have hbad : 4 ≤ σ 0 70559 := by
      have hs : ({1, 37, 1907, 70559} : Finset ℕ).card ≤ σ 0 70559 := by
        apply sigma_ge_of_divisors 70559 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 37, 1907, 70559} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 73078 (by omega)
    have hbad : 5 ≤ σ 0 73078 := by
      have hs : ({1, 2, 61, 122, 599} : Finset ℕ).card ≤ σ 0 73078 := by
        apply sigma_ge_of_divisors 73078 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 2, 61, 122, 599} : Finset ℕ).card = 5 := by decide
      omega
    omega
  · have hb := hpoint 75599 (by omega)
    have hbad : 4 ≤ σ 0 75599 := by
      have hs : ({1, 17, 4447, 75599} : Finset ℕ).card ≤ σ 0 75599 := by
        apply sigma_ge_of_divisors 75599 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 17, 4447, 75599} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 78119 (by omega)
    have hbad : 4 ≤ σ 0 78119 := by
      have hs : ({1, 191, 409, 78119} : Finset ℕ).card ≤ σ 0 78119 := by
        apply sigma_ge_of_divisors 78119 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 191, 409, 78119} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 80639 (by omega)
    have hbad : 4 ≤ σ 0 80639 := by
      have hs : ({1, 13, 6203, 80639} : Finset ℕ).card ≤ σ 0 80639 := by
        apply sigma_ge_of_divisors 80639 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 13, 6203, 80639} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 83159 (by omega)
    have hbad : 4 ≤ σ 0 83159 := by
      have hs : ({1, 137, 607, 83159} : Finset ℕ).card ≤ σ 0 83159 := by
        apply sigma_ge_of_divisors 83159 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 137, 607, 83159} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 85679 (by omega)
    have hbad : 4 ≤ σ 0 85679 := by
      have hs : ({1, 11, 7789, 85679} : Finset ℕ).card ≤ σ 0 85679 := by
        apply sigma_ge_of_divisors 85679 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 11, 7789, 85679} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 88199 (by omega)
    have hbad : 4 ≤ σ 0 88199 := by
      have hs : ({1, 89, 991, 88199} : Finset ℕ).card ≤ σ 0 88199 := by
        apply sigma_ge_of_divisors 88199 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 89, 991, 88199} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 90719 (by omega)
    have hbad : 4 ≤ σ 0 90719 := by
      have hs : ({1, 83, 1093, 90719} : Finset ℕ).card ≤ σ 0 90719 := by
        apply sigma_ge_of_divisors 90719 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 83, 1093, 90719} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 93236 (by omega)
    have hbad : 7 ≤ σ 0 93236 := by
      have hs : ({1, 2, 4, 11, 13, 22, 26} : Finset ℕ).card ≤ σ 0 93236 := by
        apply sigma_ge_of_divisors 93236 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 2, 4, 11, 13, 22, 26} : Finset ℕ).card = 7 := by decide
      omega
    omega
  · have hb := hpoint 95759 (by omega)
    have hbad : 4 ≤ σ 0 95759 := by
      have hs : ({1, 31, 3089, 95759} : Finset ℕ).card ≤ σ 0 95759 := by
        apply sigma_ge_of_divisors 95759 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 31, 3089, 95759} : Finset ℕ).card = 4 := by decide
      omega
    omega
  · have hb := hpoint 98279 (by omega)
    have hbad : 4 ≤ σ 0 98279 := by
      have hs : ({1, 23, 4273, 98279} : Finset ℕ).card ≤ σ 0 98279 := by
        apply sigma_ge_of_divisors 98279 _ (by decide)
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> norm_num
      have hc : ({1, 23, 4273, 98279} : Finset ℕ).card = 4 := by decide
      omega
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
/-- Every hypothetical witness is divisible by 11. -/
theorem witness_11_dvd (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 11 ∣ n := by
  have h2520 := witness_2520_dvd n hn h
  have hlarge := witness_gt_100000 n hn h
  have hpoint := (sup_iff n).mp h
  by_contra hno
  have hmod : n % 11 < 11 := Nat.mod_lt n (by decide)
  interval_cases heq : n % 11
  · apply hno
    omega
  · exact local_exclude n 1 11 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 2 11 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 3 11 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 4 11 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 5 11 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 6 11 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 18 11 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 8 11 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 9 11 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 10 11 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
/-- Every hypothetical witness is divisible by 13. -/
theorem witness_13_dvd (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 13 ∣ n := by
  have h2520 := witness_2520_dvd n hn h
  have hlarge := witness_gt_100000 n hn h
  have hpoint := (sup_iff n).mp h
  by_contra hno
  have hmod : n % 13 < 13 := Nat.mod_lt n (by decide)
  interval_cases heq : n % 13
  · apply hno
    omega
  · exact local_exclude n 1 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 2 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 3 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 4 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 5 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 6 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 20 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 8 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 9 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 10 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 24 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint
  · exact local_exclude n 12 13 (by omega) (by decide) (by decide)
      (dvd_trans (by decide) h2520) (by omega) (by decide) hpoint

/-- The lcm(1,...,15) divides every hypothetical witness. -/
theorem witness_360360_dvd (n : ℕ) (hn : 24 < n)
    (h : (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2) : 360360 ∣ n := by
  have h2520 := witness_2520_dvd n hn h
  have h11 := witness_11_dvd n hn h
  have h13 := witness_13_dvd n hn h
  have h143 : 143 ∣ n := by
    have hh := (show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd h11 h13
    simpa using hh
  have hh := (show Nat.Coprime 2520 143 by decide).mul_dvd_of_dvd_of_dvd h2520 h143
  simpa using hh

end Erdos647More
