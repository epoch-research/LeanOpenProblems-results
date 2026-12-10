import FormalConjecturesUtil
import Submission.Bounds
import Submission.Cyclic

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


/-- Every admissible set supplies a lower bound for the extremal function. -/
theorem card_le_f {N r : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hB : BoseChowla.IsB r A) : A.card ≤ f N r := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hB⟩)

/-- The finite maximum in `f` is attained by an admissible set. -/
theorem f_attained (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ BoseChowla.IsB r A ∧ f N r = A.card := by
  classical
  let S := (Icc 1 N).powerset.filter (BoseChowla.IsB r)
  have he : (∅ : Finset ℕ) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    intro m n _ _ hm hn _
    have hm0 : m = 0 := Multiset.eq_zero_of_forall_notMem
      fun x hx ↦ Finset.notMem_empty x (hm x hx)
    have hn0 : n = 0 := Multiset.eq_zero_of_forall_notMem
      fun x hx ↦ Finset.notMem_empty x (hn x hx)
    exact hm0.trans hn0.symm
  obtain ⟨A, hA, hc⟩ := Finset.exists_mem_eq_sup S ⟨∅, he⟩ Finset.card
  rcases Finset.mem_filter.mp hA with ⟨hA, hB⟩
  exact ⟨A, Finset.mem_powerset.mp hA, hB, hc⟩

/-- Enlarging the interval cannot decrease the extremal function. -/
theorem f_monotone (r : ℕ) : Monotone (fun N ↦ f N r) := by
  intro M N hMN
  change f M r ≤ f N r
  obtain ⟨A, hA, hB, hcard⟩ := f_attained M r
  rw [hcard]
  apply card_le_f (r := r) _ hB
  intro a ha
  rcases Finset.mem_Icc.mp (hA ha) with ⟨hlo, hhi⟩
  exact Finset.mem_Icc.mpr ⟨hlo, hhi.trans hMN⟩

/-- The classical Bose–Chowla lower bound at prime cubic scales. -/
theorem prime_le_f_cube_sub_two (p : ℕ) (hp : p.Prime) :
    p ≤ f (p ^ 3 - 2) 3 := by
  obtain ⟨A, hA, hcard, hB⟩ := BoseChowla.exists_b3_sharp p hp
  simpa only [hcard] using card_le_f hA hB

/-- A convenient non-subtracted version of the prime-scale lower bound. -/
theorem prime_le_f_cube (p : ℕ) (hp : p.Prime) : p ≤ f (p ^ 3) 3 :=
  (prime_le_f_cube_sub_two p hp).trans (f_monotone 3 (Nat.sub_le _ _))

/-- Counting reduced signed triple sums gives an elementary upper bound. -/
theorem f_cube_le (N : ℕ) : (f N 3) ^ 3 ≤ 6 * N + (f N 3) ^ 2 + 2 := by
  obtain ⟨A, hA, hB, hcard⟩ := f_attained N 3
  rw [hcard]
  exact Bounds.signed_sum_polynomial_bound hA hB

/-- Bertrand's postulate gives a uniform lower bound in terms of the integer cube root. -/
theorem nthRoot_le_two_mul_f_add_one (N : ℕ) :
    Nat.nthRoot 3 N ≤ 2 * f N 3 + 1 := by
  by_cases hz : Nat.nthRoot 3 N / 2 = 0
  · omega
  obtain ⟨p, hp, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nthRoot 3 N / 2) hz
  have hproot : p ≤ Nat.nthRoot 3 N := by omega
  have hpcube : p ^ 3 ≤ N := (Nat.le_nthRoot_iff (by decide)).mp hproot
  have hpf : p ≤ f N 3 :=
    (prime_le_f_cube p hp).trans (f_monotone 3 hpcube)
  omega

/-- An equivalent polynomial-size lower bound, valid at every index. -/
theorem lt_cube_two_mul_f_add_two (N : ℕ) : N < (2 * f N 3 + 2) ^ 3 := by
  apply (Nat.lt_pow_nthRoot_add_one (by decide : (3 : ℕ) ≠ 0) N).trans_le
  exact Nat.pow_le_pow_left
    (show Nat.nthRoot 3 N + 1 ≤ 2 * f N 3 + 2 by
      have := nthRoot_le_two_mul_f_add_one N
      omega) 3

/-- Cubing the real cube root recovers a nonnegative integer. -/
lemma cubeRoot_pow_three (N : ℕ) :
    ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = N := by
  simpa only [Nat.cast_ofNat, one_div] using
    Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) (by decide : (3 : ℕ) ≠ 0)

/-- A fixed-constant upper estimate; this does not assert the sharp constant one. -/
theorem f_le_three_mul_cubeRoot {N : ℕ} (hN : 8 ≤ N) :
    (f N 3 : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hk : 2 ≤ f N 3 :=
    (prime_le_f_cube 2 Nat.prime_two).trans (f_monotone 3 hN)
  have hk' : (2 : ℝ) ≤ f N 3 := by exact_mod_cast hk
  have hN' : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : (f N 3 : ℝ) ^ 3 ≤ 6 * N + (f N 3 : ℝ) ^ 2 + 2 := by
    exact_mod_cast f_cube_le N
  have hsq : 2 * (f N 3 : ℝ) ^ 2 ≤ (f N 3 : ℝ) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sq_nonneg (f N 3 : ℝ))]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow, cubeRoot_pow_three]
  nlinarith

/-- A fixed-constant lower estimate from Bertrand and the finite-field construction. -/
theorem cubeRoot_le_four_mul_f {N : ℕ} (hN : 8 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 * (f N 3 : ℝ) := by
  have hk : 2 ≤ f N 3 :=
    (prime_le_f_cube 2 Nat.prime_two).trans (f_monotone 3 hN)
  have hk' : (2 : ℝ) ≤ f N 3 := by exact_mod_cast hk
  have hlt : (N : ℝ) < (2 * (f N 3 : ℝ) + 2) ^ 3 := by
    exact_mod_cast lt_cube_two_mul_f_add_two N
  have hroot : (N : ℝ) ^ ((1 : ℝ) / 3) < 2 * (f N 3 : ℝ) + 2 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
      (by decide : (3 : ℕ) ≠ 0)).mp
    simpa only [cubeRoot_pow_three] using hlt
  linarith

/-- The known exponent is exactly one third. This Θ statement is weaker than
    the asymptotic equivalence conjectured below. -/
theorem f_isTheta_cubeRoot :
    (fun N ↦ (f N 3 : ℝ)) =Θ[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  constructor
  · apply Asymptotics.IsBigO.of_bound 3
    filter_upwards [eventually_ge_atTop 8] with N hN
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (f N 3)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1 : ℝ) / 3))] using
      f_le_three_mul_cubeRoot hN
  · apply Asymptotics.IsBigO.of_bound 4
    filter_upwards [eventually_ge_atTop 8] with N hN
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (f N 3)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) ((1 : ℝ) / 3))] using
      cubeRoot_le_four_mul_f hN

/-- The normalized extremal size is at least one at arbitrarily large indices. -/
theorem frequently_one_le_ratio :
    ∃ᶠ N : ℕ in atTop, 1 ≤ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  refine ⟨p ^ 3, hNp.trans (Nat.le_pow (by decide)), ?_⟩
  have hroot : ((p : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = p := by
    simpa only [Nat.cast_ofNat, one_div] using
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg p) (by decide : (3 : ℕ) ≠ 0)
  rw [Nat.cast_pow, hroot]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hp.pos)).mpr
  simpa only [one_mul] using
    (show (p : ℝ) ≤ (f (p ^ 3) 3 : ℝ) by exact_mod_cast prime_le_f_cube p hp)

/-- If the normalized extremal size has a limit, its limit cannot be below one. -/
theorem one_le_ratio_limit {c : ℝ}
    (hc : Tendsto (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3))
      atTop (nhds c)) : 1 ≤ c :=
  ge_of_tendsto_of_frequently hc frequently_one_le_ratio

/-- The asymptotic equivalence in the question is a ratio tending to one. -/
theorem asymptotic_iff_ratio :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      Tendsto (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3))
        atTop (nhds 1) := by
  apply Asymptotics.isEquivalent_iff_tendsto_one
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact ne_of_gt (Real.rpow_pos_of_pos (by exact_mod_cast hN) _)

/-- The target can equivalently be expressed without fractional powers in the
normalized sequence: its cubic density must tend to one. -/
theorem asymptotic_iff_cube_ratio :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      Tendsto (fun N : ℕ ↦ (f N 3 : ℝ) ^ 3 / N) atTop (nhds 1) := by
  rw [asymptotic_iff_ratio]
  have hcube (N : ℕ) :
      ((f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) =
        (f N 3 : ℝ) ^ 3 / N := by
    rw [div_pow, cubeRoot_pow_three]
  constructor
  · intro h
    simpa only [hcube, one_pow] using h.pow 3
  · intro h
    have hroot (N : ℕ) :
        ((f N 3 : ℝ) ^ 3 / N) ^ ((1 : ℝ) / 3) =
          (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← hcube]
      simpa only [Nat.cast_ofNat, one_div] using
        Real.pow_rpow_inv_natCast
          (show 0 ≤ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) by positivity)
          (by decide : (3 : ℕ) ≠ 0)
    simpa only [hroot, Real.one_rpow] using
      h.rpow_const (p := (1 : ℝ) / 3) (Or.inl one_ne_zero)

/-- A fixed positive cubic-density gain at arbitrarily large indices would
refute the asymptotic conjecture. The hypothesis is not asserted here. -/
theorem not_asymptotic_of_fixed_cubic_gain {ε : ℝ} (hε : 0 < ε)
    (hgain : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ BoseChowla.IsB 3 A ∧
        (1 + ε) * (N : ℝ) ≤ (A.card : ℝ) ^ 3) :
    ¬ ((fun N ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) := by
  intro h
  have hlim := asymptotic_iff_cube_ratio.mp h
  have hfreq : ∃ᶠ N : ℕ in atTop, 1 + ε ≤ (f N 3 : ℝ) ^ 3 / N := by
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨N, hMN, A, hA, hB, hcard⟩ := hgain (M + 1)
    refine ⟨N, by omega, ?_⟩
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hpow : (A.card : ℝ) ^ 3 ≤ (f N 3 : ℝ) ^ 3 := by
      exact_mod_cast Nat.pow_le_pow_left (card_le_f hA hB) 3
    exact (le_div_iff₀ hN).mpr (hcard.trans hpow)
  have := ge_of_tendsto_of_frequently hlim hfreq
  linarith

/-- The elementary signed-sum bound constrains any existing normalized limit.
This is weaker than the conjectured limit one. -/
theorem ratio_limit_cube_le_six {c : ℝ}
    (hc : Tendsto (fun N : ℕ ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3))
      atTop (nhds c)) : c ^ 3 ≤ 6 := by
  let x : ℕ → ℝ := fun N ↦ (f N 3 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)
  let y : ℕ → ℝ := fun N ↦ ((N : ℝ) ^ ((1 : ℝ) / 3))⁻¹
  have hx : Tendsto x atTop (nhds c) := hc
  have hy : Tendsto y atTop (nhds 0) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hr : Tendsto (fun N ↦ 6 + (x N)^2 * y N + 2 * (y N)^3)
      atTop (nhds 6) := by
    simpa using (tendsto_const_nhds.add ((hx.pow 2).mul hy)).add
      (tendsto_const_nhds.mul (hy.pow 3))
  apply le_of_tendsto_of_tendsto (hx.pow 3) hr
  filter_upwards [eventually_gt_atTop 0] with N hN
  let z : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
  have hz : 0 < z := Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hzc : z ^ 3 = N := cubeRoot_pow_three N
  have hb : (f N 3 : ℝ)^3 ≤ 6 * N + (f N 3 : ℝ)^2 + 2 := by
    exact_mod_cast f_cube_le N
  change ((f N 3 : ℝ) / z)^3 ≤ 6 + ((f N 3 : ℝ) / z)^2 * z⁻¹ + 2 * (z⁻¹)^3
  rw [div_pow]
  calc
    (f N 3 : ℝ)^3 / z^3 ≤ (6 * N + (f N 3 : ℝ)^2 + 2) / z^3 :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = 6 + ((f N 3 : ℝ) / z)^2 * z⁻¹ + 2 * (z⁻¹)^3 := by
      rw [← hzc]
      field_simp

/-- A cyclic strong Bᵣ construction supplies the same lower bound for `f`. -/
theorem cyclic_card_le_f {M r : ℕ} (hM : 0 < M) {A : Finset (ZMod M)}
    (hA : Cyclic.IsB r A) : A.card ≤ f M r := by
  obtain ⟨B, hB, hc, huniq⟩ := Cyclic.exists_integer hM hA
  simpa only [hc] using card_le_f hB huniq

/-- An infinite fixed-gain family in cyclic groups would refute the original
integer asymptotic. This theorem makes no assertion that such a family exists. -/
theorem not_asymptotic_of_cyclic_gain {ε : ℝ} (hε : 0 < ε)
    (hgain : ∀ L : ℕ, ∃ M : ℕ, L ≤ M ∧ ∃ A : Finset (ZMod M),
      Cyclic.IsB 3 A ∧ (1 + ε) * (M : ℝ) ≤ (A.card : ℝ) ^ 3) :
    ¬ ((fun N ↦ (f N 3 : ℝ)) ~[atTop]
      (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) := by
  apply not_asymptotic_of_fixed_cubic_gain hε
  intro L
  obtain ⟨M, hLM, A, hA, hc⟩ := hgain (L + 1)
  obtain ⟨B, hB, hcard, huniq⟩ :=
    Cyclic.exists_integer (by omega : 0 < M) hA
  refine ⟨M, by omega, B, hB, huniq, ?_⟩
  simpa only [hcard] using hc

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
