import FormalConjecturesUtil
import Submission.B3Packing
import Submission.AsymptoticCriteria
import Submission.BoseChowla

/-!
# The strong B₃ extremal function and verified finite bounds

This module contains the unchanged extremal definition and the elementary and
finite-field bounds. It is separate from the two conjectural declarations so that
the analytic lower-bound proof has no dependency on either of them.
-/

open Filter Finset
open scoped Asymptotics

namespace Erdos241

/--
Let $f(N)$ be the maximum size of $A\subseteq \{1,\ldots,N\}$ such that the sums $a+b+c$ with
$a,b,c\in A$ are all distinct (aside from the trivial coincidences).

Formalization note: this is generalized to allow for different $r$.
-/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  letI candidates := (Icc 1 N).powerset.filter (fun A ↦
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂)
  candidates.sup card

/- ### Verified elementary bounds

These lemmas do not assert the sharp asymptotic constant in `erdos_241`.
-/

theorem strongB3_empty : B3Packing.StrongB3 ∅ := by
  intro m₁ m₂ hm₁ _ h₁ _ _
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < m₁.card by omega)
  exact False.elim (by simpa using h₁ x hx)

theorem card_le_f_three {A : Finset ℕ} {N : ℕ}
    (hAN : A ⊆ Icc 1 N) (hA : B3Packing.StrongB3 A) :
    A.card ≤ f N 3 := by
  classical
  unfold f
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAN, hA⟩)

theorem f_monotone (r : ℕ) : Monotone (fun N ↦ f N r) := by
  classical
  intro N M hNM
  unfold f
  apply Finset.sup_mono
  intro A hA
  obtain ⟨hAN, hB⟩ := Finset.mem_filter.mp hA
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hB⟩
  intro a ha
  have haN := Finset.mem_Icc.mp ((Finset.mem_powerset.mp hAN) ha)
  exact Finset.mem_Icc.mpr ⟨haN.1, haN.2.trans hNM⟩

theorem exists_maximizer_three (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ B3Packing.StrongB3 A ∧ A.card = f N 3 := by
  classical
  let candidates := (Icc 1 N).powerset.filter B3Packing.StrongB3
  have he : (∅ : Finset ℕ) ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), strongB3_empty⟩
  obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup candidates ⟨∅, he⟩ Finset.card
  obtain ⟨hAN, hB⟩ := Finset.mem_filter.mp hA
  refine ⟨A, Finset.mem_powerset.mp hAN, hB, ?_⟩
  exact heq.symm

theorem f_three_packing_bound (N : ℕ) :
    (f N 3) ^ 2 * (f N 3 - 1) + 2 * f N 3 ≤ 6 * N - 4 := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_maximizer_three N
  simpa only [hcard] using hA.packing_bound hAN

theorem f_three_cubic_bound (N : ℕ) :
    (f N 3) ^ 3 ≤ 6 * N + (f N 3) ^ 2 := by
  obtain ⟨A, hAN, hA, hcard⟩ := exists_maximizer_three N
  simpa only [hcard] using hA.cubic_bound hAN

/-- The Bose--Chowla construction gives the expected size at every prime-power scale. -/
theorem primePower_le_f_three (p k : ℕ) [Fact p.Prime] (hk : k ≠ 0) :
    p ^ k ≤ f ((p ^ k) ^ 3 - 1) 3 := by
  obtain ⟨A, hAN, hcard, hA⟩ := BoseChowla.exists_primePower_B3 p k hk
  simpa only [hcard] using card_le_f_three hAN hA

/-- Prime-cardinality specialization of the finite lower bound. -/
theorem prime_le_f_three (p : ℕ) [Fact p.Prime] : p ≤ f (p ^ 3 - 1) 3 := by
  obtain ⟨A, hAN, hcard, hA⟩ := BoseChowla.exists_prime_B3 p
  simpa only [hcard] using card_le_f_three hAN hA

/-- Powers of two already give a uniform lower bound of the right order.
This is not the sharp asymptotic lower constant. -/
theorem f_three_uniform_cubic_lower (N : ℕ) (hN : 7 ≤ N) :
    N + 1 < 8 * (f N 3) ^ 3 := by
  let k := Nat.log 8 (N + 1)
  have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hlo : 8 ^ k ≤ N + 1 := Nat.pow_log_le_self 8 (by omega)
  have hhi : N + 1 < 8 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (N + 1)
  have hcube : (2 ^ k) ^ 3 = 8 ^ k := by
    rw [← pow_mul, Nat.mul_comm k 3, pow_mul]
    norm_num
  have hf : 2 ^ k ≤ f N 3 := (primePower_le_f_three 2 k (by omega)).trans
    (f_monotone 3 (by omega : (2 ^ k) ^ 3 - 1 ≤ N))
  have hp : 8 ^ k ≤ (f N 3) ^ 3 := by
    rw [← hcube]
    exact Nat.pow_le_pow_left hf 3
  calc
    N + 1 < 8 ^ (k + 1) := hhi
    _ = 8 * 8 ^ k := by rw [pow_succ]; omega
    _ ≤ 8 * (f N 3) ^ 3 := Nat.mul_le_mul_left 8 hp

/-- An elementary eventual upper bound convenient for a two-sided growth estimate. -/
theorem f_three_uniform_cubic_upper (N : ℕ) (hN : 4 ≤ N) :
    (f N 3) ^ 3 ≤ 8 * N := by
  have hpack := f_three_cubic_bound N
  by_cases hm : 4 ≤ f N 3
  · have hs := Nat.mul_le_mul_right ((f N 3) ^ 2) hm
    nlinarith
  · have hsmall : (f N 3) ^ 3 ≤ 27 := by
      exact Nat.pow_le_pow_left (by omega : f N 3 ≤ 3) 3
    omega

/-- Explicit constant-factor bounds; these do not assert asymptotic equivalence. -/
theorem f_three_root_bounds (N : ℕ) (hN : 7 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (f N 3 : ℝ) ∧
    (f N 3 : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hroot : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
    simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
      (x := (N : ℝ)) (n := 3) (by positivity) (by decide)
  constructor
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [hroot, mul_pow]
    norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
    exact_mod_cast (show N ≤ 8 * (f N 3) ^ 3 by
      have := f_three_uniform_cubic_lower N hN
      omega)
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [mul_pow, hroot]
    norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
    exact_mod_cast f_three_uniform_cubic_upper N (by omega)

/-- The extremal function has cube-root order of growth. The conjecture asks for
asymptotic equivalence, which is strictly stronger than this `IsTheta` result. -/
theorem f_three_isTheta :
    (fun N ↦ (f N 3 : ℝ)) =Θ[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (7 : ℕ)] with N hN
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg (f N 3)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using
      (f_three_root_bounds N hN).2
  · apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (7 : ℕ)] with N hN
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg (f N 3)),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using
      (f_three_root_bounds N hN).1

end Erdos241
