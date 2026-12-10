import FormalConjecturesUtil
import Submission.BoseChowla
import Submission.AsymptoticCriteria
import Submission.SignedTriples

/-!
# Erdős Problem 241

*References:*
- [erdosproblems.com/30](https://www.erdosproblems.com/30)
- [erdosproblems.com/241](https://www.erdosproblems.com/241)
- [BoCh62] Bose, R. C. and Chowla, S., Theorems in the additive theory of numbers. Comment. Math.
  Helv. (1962/63), 141-147.
- [Gr01] Green, Ben, The number of squares and {$B_h[g]$} sets. Acta Arith. (2001), 365-390.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [Wh24] White, Ethan Patrick, An optimal $L^2$ autoconvolution inequality. Canad. Math. Bull.
  67 (2024), 108-121. [doi:10.4153/S0008439523000565](https://doi.org/10.4153/S0008439523000565)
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

/-- Every admissible set contributes its cardinality to the defining maximum. -/
theorem card_le_f {N r : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Icc 1 N) (hA : BoseChowla.StrictB r A) : A.card ≤ f N r := by
  classical
  unfold f
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hA⟩)

/-- The maximum is bounded by the length of its ambient interval. -/
theorem f_le (N r : ℕ) : f N r ≤ N := by
  classical
  unfold f
  apply Finset.sup_le
  intro A hA
  have hsub : A ⊆ Icc 1 N := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  simpa using Finset.card_le_card hsub

/-- Enlarging the interval cannot decrease the extremal cardinality. -/
theorem f_monotone (r : ℕ) : Monotone (fun N => f N r) := by
  classical
  intro M N hMN
  unfold f
  apply Finset.sup_le
  intro A hA
  have hA' := Finset.mem_filter.mp hA
  apply Finset.le_sup
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    ((Finset.mem_powerset.mp hA'.1).trans (Finset.Icc_subset_Icc (le_refl _) hMN)), hA'.2⟩

/-- Bose--Chowla supplies the sharp lower construction at prime-power endpoints. -/
theorem primePower_le_f {q r : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) :
    q ≤ f (q ^ r - 2) r := by
  obtain ⟨A, hcard, hsub, hA⟩ := BoseChowla.exists_strictB_of_isPrimePow hq hr
  simpa only [hcard] using card_le_f hsub hA

/-- In particular the cubic endpoint has a B₃ set of the expected cardinality. -/
theorem prime_le_f_cube {p : ℕ} (hp : p.Prime) : p ≤ f (p ^ 3) 3 := by
  exact (primePower_le_f hp.isPrimePow (by decide)).trans
    (f_monotone 3 (Nat.sub_le _ _))

/-- At unboundedly many endpoints the cubed extremal cardinality is at least N. -/
theorem frequently_cube_le_f_cube : ∃ᶠ N : ℕ in atTop, N ≤ (f N 3) ^ 3 := by
  apply Filter.frequently_atTop.mpr
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  have hpcube : p ≤ p ^ 3 := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    nlinarith [sq_nonneg (p : ℤ)]
  exact ⟨p ^ 3, hpN.trans hpcube,
    Nat.pow_le_pow_left (prime_le_f_cube hp) 3⟩

/-- The finite maximum in the definition of f is attained. -/
theorem f_attained (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ BoseChowla.StrictB r A ∧ A.card = f N r := by
  classical
  let C := (Icc 1 N).powerset.filter (BoseChowla.StrictB r)
  have hempty : BoseChowla.StrictB r ∅ := by
    intro m₁ m₂ _ _ hm₁ hm₂ _
    have h₁ : m₁ = 0 := Multiset.eq_zero_of_forall_notMem
      (fun x hx => by simpa using hm₁ x hx)
    have h₂ : m₂ = 0 := Multiset.eq_zero_of_forall_notMem
      (fun x hx => by simpa using hm₂ x hx)
    exact h₁.trans h₂.symm
  have hC : (∅ : Finset ℕ) ∈ C := by simp [C, hempty]
  obtain ⟨A, hAC, hcard⟩ := Finset.sup_mem_of_nonempty (f := Finset.card) ⟨∅, hC⟩
  have hA := Finset.mem_filter.mp hAC
  exact ⟨A, Finset.mem_powerset.mp hA.1, hA.2, hcard⟩

/-- The exact signed-triple count gives an elementary cubic upper bound. -/
theorem f_cubic_bound (N : ℕ) :
    (f N 3) ^ 3 - (f N 3) ^ 2 + 2 * f N 3 ≤ 6 * N - 4 := by
  obtain ⟨A, hsub, hA, hcard⟩ := f_attained N 3
  simpa only [hcard] using BoseChowla.SignedTriples.cubic_bound hA hsub

/-- Bertrand's postulate and Bose--Chowla give a uniform cubic lower bound. -/
theorem f_cubic_lower (N : ℕ) (hN : 8 ≤ N) : N < 8 * (f N 3) ^ 3 := by
  let R := Nat.nthRoot 3 N
  have hR : 2 ≤ R := (Nat.le_nthRoot_iff (by decide : (3 : ℕ) ≠ 0)).mpr hN
  obtain ⟨p, hp, hplow, hphigh⟩ := Nat.exists_prime_lt_and_le_two_mul (R / 2) (by omega)
  have hpR : p ≤ R := by omega
  have hpN : p ^ 3 ≤ N := (Nat.pow_le_pow_left hpR 3).trans
    (Nat.pow_nthRoot_le (Or.inl (by decide : (3 : ℕ) ≠ 0)))
  have hpf : p ≤ f N 3 := (prime_le_f_cube hp).trans (f_monotone 3 hpN)
  have hR2p : R + 1 ≤ 2 * p := by omega
  calc
    N < (R + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) N
    _ ≤ (2 * p) ^ 3 := Nat.pow_le_pow_left hR2p 3
    _ ≤ (2 * f N 3) ^ 3 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hpf) 3
    _ = 8 * (f N 3) ^ 3 := by ring

/-- A simpler coarse upper bound, valid at every endpoint. -/
theorem f_cube_le_eight_mul (N : ℕ) : (f N 3) ^ 3 ≤ 8 * N := by
  let m := f N 3
  have hbound := f_cubic_bound N
  have hle := f_le N 3
  change m ^ 3 - m ^ 2 + 2 * m ≤ 6 * N - 4 at hbound
  change m ≤ N at hle
  change m ^ 3 ≤ 8 * N
  by_cases hm : m < 2
  · interval_cases m <;> simp_all
    omega
  · have hm2 : 2 ≤ m := by omega
    have hsquare : m ^ 2 ≤ m ^ 3 := by
      calc
        m ^ 2 = m ^ 2 * 1 := by simp
        _ ≤ m ^ 2 * m := Nat.mul_le_mul_left _ (by omega)
        _ = m ^ 3 := by ring
    have hbound' : m ^ 3 + 2 * m ≤ 6 * N + m ^ 2 := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm2
    rw [hk] at hbound' ⊢
    nlinarith [Nat.zero_le (k ^ 3)]

/-- A pointwise real version of the coarse upper bound. -/
theorem f_le_twice_cuberoot (N : ℕ) :
    (f N 3 : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hroot : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 3) (by positivity) (by decide))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  calc
    (f N 3 : ℝ) ^ 3 ≤ 8 * (N : ℝ) := by exact_mod_cast f_cube_le_eight_mul N
    _ = (2 * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by rw [mul_pow, hroot]; norm_num

/-- A uniform real lower bound, with a nonoptimal factor two. -/
theorem cuberoot_lt_twice_f (N : ℕ) (hN : 8 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / 3) < 2 * (f N 3 : ℝ) := by
  have hroot : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.rpow_inv_natCast_pow (x := (N : ℝ)) (n := 3) (by positivity) (by decide))
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [hroot, mul_pow]
  norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
  exact_mod_cast f_cubic_lower N hN

/-- The elementary bounds establish the order of growth, not the conjectured
leading constant. This is Θ-equivalence, deliberately distinct from `~`. -/
theorem f_isTheta_cuberoot :
    Asymptotics.IsTheta atTop (fun N : ℕ => (f N 3 : ℝ))
      (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [] with N
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (f N 3 : ℝ) by positivity),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using f_le_twice_cuberoot N
  · apply Asymptotics.IsBigO.of_bound 2
    filter_upwards [eventually_ge_atTop (8 : ℕ)] with N hN
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (f N 3 : ℝ) by positivity),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)] using (cuberoot_lt_twice_f N hN).le

/-- An exact analytic reformulation, using only integer cubes in the numerator. -/
theorem equivalent_iff_cubic_ratio :
    ((fun N : ℕ => (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
    Tendsto (fun N : ℕ => (f N 3 : ℝ) ^ 3 / (N : ℝ)) atTop (nhds 1) :=
  CubicAsymptotics.equivalent_cuberoot_iff (fun N => f N 3)

/-- A counterexample family must achieve a fixed positive excess at arbitrarily
large endpoints. This criterion does not use either conjecture placeholder. -/
theorem not_equivalent_of_large_B3_sets {ε : ℝ} (hε : 0 < ε)
    (hsets : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ BoseChowla.StrictB3 A ∧
        1 + ε ≤ (A.card : ℝ) ^ 3 / (N : ℝ)) :
    ¬ ((fun N : ℕ => (f N 3 : ℝ)) ~[atTop]
      (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3))) := by
  apply CubicAsymptotics.not_equivalent_of_frequently_large (fun N => f N 3) hε
  apply Filter.frequently_atTop.mpr
  intro M
  obtain ⟨N, hMN, A, hsub, hA, hlarge⟩ := hsets M
  refine ⟨N, hMN, hlarge.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hcard : (A.card : ℝ) ≤ (f N 3 : ℝ) := by exact_mod_cast card_le_f hsub hA
  gcongr

/--
Is it true that $f(N)\sim N^{1/3}$?

Originally asked to Erdős by Bose.

This is discussed in problem C11 of Guy's collection [Gu04].
-/
theorem erdos_241 :
    (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  sorry

/--
The conjecture that the size of the set $A\subseteq \{1,\ldots,N\}$ is asymptotically $N^{1/r}$.
-/
def BoseChowlaConjecture (r : ℕ) : Prop :=
  (fun N ↦ (f N r : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / r))

end Erdos241

theorem Erdos241.erdos_241.disproof : ¬ (type_of% @Erdos241.erdos_241) := sorry
