import FormalConjecturesUtil
import Submission.BoseChowla
import Submission.B3Upper
import Submission.B3Averaging
import Submission.B3Asymptotic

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
theorem card_le_f {N r : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hB : ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂) : A.card ≤ f N r := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hB⟩)

/-- The finite Bose–Chowla construction applies to the exact maximum in this file. -/
theorem boseChowla_lower (p : ℕ) (hp : p.Prime) : p ≤ f (p ^ 3 - 2) 3 := by
  obtain ⟨A, hA, hcard, hB⟩ := BoseChowla.exists_b3 p hp
  simpa only [hcard] using card_le_f hA hB

/-- Enlarging the ambient interval cannot decrease the maximum. -/
theorem f_mono (r : ℕ) : Monotone (fun N ↦ f N r) := by
  classical
  intro M N hMN
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, hB⟩ := Finset.mem_filter.mp hA
  apply card_le_f (fun x hx ↦ ?_) hB
  have hxM := Finset.mem_Icc.mp (Finset.mem_powerset.mp hsub hx)
  exact Finset.mem_Icc.mpr ⟨hxM.1, hxM.2.trans hMN⟩

/-- The elementary two-minus-one packing bound for the maximum. -/
theorem f_upper (N : ℕ) (hN : 1 ≤ N) :
    f N 3 + (f N 3) ^ 2 * (f N 3 - 1) / 2 ≤ 3 * N - 2 := by
  classical
  let candidates := (Icc 1 N).powerset.filter (B3Upper.StrictB3 ·)
  have hne : candidates.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro u v hu hv hmu hmv hs
    have hz : u = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (by simpa using hmu)
    simp [hz] at hu
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup candidates hne Finset.card
  obtain ⟨hsub, hB⟩ := Finset.mem_filter.mp hA
  have hf : f N 3 = A.card := hmax
  rw [hf]
  exact B3Upper.card_upper_bound hN (Finset.mem_powerset.mp hsub) hB

/-- In particular, the maximum tends to infinity. -/
theorem f_tendsto_atTop : Tendsto (fun N ↦ f N 3) atTop atTop := by
  apply Filter.tendsto_atTop_atTop_of_monotone (f_mono 3)
  intro k
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes k
  exact ⟨p ^ 3 - 2, hkp.trans (boseChowla_lower p hp)⟩

/-- Bertrand’s postulate and the finite Bose–Chowla construction give a uniform factor-two lower bound. -/
theorem cubeRoot_le_two_f {N : ℕ} (hN : 8 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (f N 3 : ℝ) := by
  let r := Nat.nthRoot 3 N
  have hr : 2 ≤ r := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hN
  have hk : r / 2 ≠ 0 := by omega
  obtain ⟨p, hp, hkp, hpr⟩ := Nat.exists_prime_lt_and_le_two_mul (r / 2) hk
  have hpr' : p ≤ r := by omega
  have hpN : p ^ 3 ≤ N := by
    calc p ^ 3 ≤ r ^ 3 := by gcongr
         _ ≤ N := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hf : p ≤ f N 3 :=
    (boseChowla_lower p hp).trans (f_mono 3 ((Nat.sub_le _ _).trans hpN))
  have hrp : r + 1 ≤ 2 * p := by omega
  have hpow : N < (2 * p) ^ 3 := by
    calc N < (r + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) N
         _ ≤ (2 * p) ^ 3 := by gcongr
  have hcast : (N : ℝ) ≤ (2 * (p : ℝ)) ^ 3 := by exact_mod_cast hpow.le
  have hroot := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ N) hcast
    (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hpowroot : ((2 * (p : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) = 2 * (p : ℝ) := by
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ))
        (by decide : (3 : ℕ) ≠ 0))
  rw [hpowroot] at hroot
  exact hroot.trans (by exact_mod_cast Nat.mul_le_mul_left 2 hf)

/-- The maximum for strict three-term sums is attained by an admissible finite set. -/
theorem f_three_attained (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ B3Upper.StrictB3 A ∧ f N 3 = A.card := by
  classical
  let candidates := (Icc 1 N).powerset.filter (B3Upper.StrictB3 ·)
  have hne : candidates.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro u v hu hv hmu hmv hs
    have hz : u = 0 := Multiset.eq_zero_iff_forall_notMem.mpr (by simpa using hmu)
    simp [hz] at hu
  obtain ⟨A, hA, hmax⟩ := Finset.exists_mem_eq_sup candidates hne Finset.card
  obtain ⟨hsub, hB⟩ := Finset.mem_filter.mp hA
  exact ⟨A, Finset.mem_powerset.mp hsub, hB, hmax⟩

/-- The elementary packing bound in a form without division. -/
theorem f_upper_polynomial (N : ℕ) (hN : 1 ≤ N) :
    2 * f N 3 + (f N 3) ^ 2 * (f N 3 - 1) ≤ 6 * N - 4 := by
  obtain ⟨A, hA, hB, hf⟩ := f_three_attained N
  rw [hf]
  exact B3Upper.card_upper_bound_polynomial hN hA hB

/-- A convenient coarse cubic bound once the maximum is at least four. -/
theorem f_cube_le_eight_mul {N : ℕ} (hN : 1 ≤ N) (hm : 4 ≤ f N 3) :
    (f N 3) ^ 3 ≤ 8 * N := by
  have h := f_upper_polynomial N hN
  have hm1 : f N 3 - 1 + 1 = f N 3 := Nat.sub_add_cancel (by omega)
  have hmul := Nat.mul_le_mul_left ((f N 3) ^ 2) (show f N 3 ≤ 4 * (f N 3 - 1) - 2 * f N 3 by omega)
  nlinarith [Nat.sub_le (6 * N) 4]

/-- The extremal cardinality is at most a constant times the cube root. -/
theorem f_isBigO_cubeRoot :
    (fun N ↦ (f N 3 : ℝ)) =O[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    f_tendsto_atTop.eventually_ge_atTop 4] with N hN hm
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (f N 3) : (0 : ℝ) ≤ f N 3),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hcube : (f N 3 : ℝ) ^ 3 ≤ 8 * (N : ℝ) := by
    exact_mod_cast f_cube_le_eight_mul hN hm
  have hroot : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = N := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
        (by decide : (3 : ℕ) ≠ 0)
  have hpow : (f N 3 : ℝ) ^ 3 ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    nlinarith [hroot]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp hpow

/-- The cube root is at most a constant times the extremal cardinality. -/
theorem cubeRoot_isBigO_f :
    (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) =O[atTop] (fun N ↦ (f N 3 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with N hN
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (f N 3) : (0 : ℝ) ≤ f N 3),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using cubeRoot_le_two_f hN

/-- The order of growth is the cube root. This is weaker than the conjectured asymptotic equivalence. -/
theorem f_isTheta_cubeRoot :
    (fun N ↦ (f N 3 : ℝ)) =Θ[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) :=
  ⟨f_isBigO_cubeRoot, cubeRoot_isBigO_f⟩

/-- Use a smoothing interval of length `k * (f N 3)^2` in the finite averaging inequality. -/
theorem f_cubic_averaging {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hm : 1 ≤ f N 3) :
    (k : ℝ) * (f N 3 : ℝ) ^ 3 ≤
      4 * ((k : ℝ) + 2) * (N : ℝ) +
        2 * (k : ℝ) * ((k : ℝ) + 2) * (f N 3 : ℝ) ^ 2 := by
  obtain ⟨A, hA, hB, hf⟩ := f_three_attained N
  rw [hf] at hm ⊢
  have hmZ : (1 : ℤ) ≤ A.card := by exact_mod_cast hm
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hH : (1 : ℤ) ≤ (k : ℤ) * (A.card : ℤ) ^ 2 := by nlinarith
  have havg := B3Averaging.averaging_polynomial hA hB hH
  dsimp at havg
  let m : ℝ := A.card
  let K : ℝ := k
  let n : ℝ := N
  let H : ℝ := K * m ^ 2
  have hmR : 1 ≤ m := by dsimp [m]; exact_mod_cast hm
  have hkR : 1 ≤ K := by dsimp [K]; exact_mod_cast hk
  have hnR : 1 ≤ n := by dsimp [n]; exact_mod_cast hN
  have hHR : 1 ≤ H := by dsimp [H, K, m]; exact_mod_cast hH
  have havgR : (m * (m + 1)) ^ 2 * H ^ 2 ≤
      2 * (2 * n + H - 2) * (m * H * (H - 1) + 2 * m ^ 3 * H) := by
    dsimp [m, K, n, H]
    exact_mod_cast havg
  have hinner : m * H * (H - 1) + 2 * m ^ 3 * H ≤ m * H * (H + 2 * m ^ 2) := by
    nlinarith
  have houter : 0 ≤ 2 * (2 * n + H - 2) := by linarith
  have hrelax : (m * (m + 1)) ^ 2 * H ^ 2 ≤
      2 * (2 * n + H) * (m * H * (H + 2 * m ^ 2)) := by
    calc (m * (m + 1)) ^ 2 * H ^ 2
          ≤ 2 * (2 * n + H - 2) * (m * H * (H + 2 * m ^ 2)) :=
            havgR.trans (mul_le_mul_of_nonneg_left hinner houter)
         _ ≤ 2 * (2 * n + H) * (m * H * (H + 2 * m ^ 2)) := by
           gcongr; linarith
  have hpos : 0 < K * m ^ 5 := by positivity
  have hsimp : K * (m * (m + 1) ^ 2) ≤ 2 * (K + 2) * (2 * n + K * m ^ 2) := by
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc K * m ^ 5 * (K * (m * (m + 1) ^ 2)) = (m * (m + 1)) ^ 2 * H ^ 2 := by
            dsimp [H]; ring
         _ ≤ 2 * (2 * n + H) * (m * H * (H + 2 * m ^ 2)) := hrelax
         _ = K * m ^ 5 * (2 * (K + 2) * (2 * n + K * m ^ 2)) := by
            dsimp [H]; ring
  have hmc : m ^ 3 ≤ m * (m + 1) ^ 2 := by nlinarith
  have hfinal := (mul_le_mul_of_nonneg_left hmc (by linarith : 0 ≤ K)).trans hsimp
  change K * m ^ 3 ≤ 4 * (K + 2) * n + 2 * K * (K + 2) * m ^ 2
  nlinarith [hfinal]

/-- Small-difference averaging gives cubic upper constant four, not the conjectured constant one. -/
theorem eventually_f_cube_le_four_add (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N 3 : ℝ) ^ 3 ≤ (4 + ε) * (N : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 : ℝ) (16 / ε))
  have hkpos : (0 : ℝ) < k := lt_trans (by norm_num) ((le_max_left _ _).trans_lt hk)
  have hkNat : 1 ≤ k := by exact_mod_cast hkpos
  have hke : 16 ≤ ε * (k : ℝ) := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hk)
    nlinarith
  obtain ⟨L, hL⟩ := exists_nat_gt (max (4 : ℝ) (32 * ((k : ℝ) + 2) / ε))
  have hL4 : 4 ≤ L := by
    exact_mod_cast ((le_max_left _ _).trans_lt hL).le
  have hLe : 32 * ((k : ℝ) + 2) ≤ ε * (L : ℝ) := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hL)
    nlinarith
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    f_tendsto_atTop.eventually_ge_atTop L] with N hN hmL
  have hm4 : 4 ≤ f N 3 := hL4.trans hmL
  have hm1 : 1 ≤ f N 3 := by omega
  have hmR : (L : ℝ) ≤ (f N 3 : ℝ) := by exact_mod_cast hmL
  have hme : 32 * ((k : ℝ) + 2) ≤ ε * (f N 3 : ℝ) :=
    hLe.trans (mul_le_mul_of_nonneg_left hmR hε.le)
  have hcube : (f N 3 : ℝ) ^ 3 ≤ 8 * (N : ℝ) := by
    exact_mod_cast f_cube_le_eight_mul hN hm4
  have hsq : 4 * ((k : ℝ) + 2) * (f N 3 : ℝ) ^ 2 ≤ ε * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hme (sq_nonneg (f N 3 : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hcube hε.le
    nlinarith [h1, h2]
  have hsqk := mul_le_mul_of_nonneg_left hsq hkpos.le
  have hkeN := mul_le_mul_of_nonneg_right hke (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have havg := f_cubic_averaging hN hkNat hm1
  apply (mul_le_mul_iff_right₀ hkpos).mp
  nlinarith [hsqk, hkeN, havg]

/-- The stated asymptotic is equivalent to cubic density tending to one. -/
theorem f_equivalent_iff_cubic_density :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      Tendsto (fun N ↦ (f N 3 : ℝ) ^ 3 / (N : ℝ)) atTop (nhds 1) :=
  B3Asymptotic.isEquivalent_cubeRoot_iff (fun N ↦ f N 3)

/-- A fixed cubic improvement by strict B3 witnesses at unbounded scales
would disprove the conjectured asymptotic. This lemma does not provide those witnesses. -/
theorem not_equivalent_of_cofinal_b3 (ε : ℝ) (hε : 0 < ε)
    (hwitness : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ ∃ A : Finset ℕ,
      A ⊆ Icc 1 N ∧ B3Upper.StrictB3 A ∧
        (1 + ε) * (N : ℝ) ≤ (A.card : ℝ) ^ 3) :
    ¬ (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  apply B3Asymptotic.not_isEquivalent_of_frequently_cube_ge (fun N ↦ f N 3) ε hε
  apply frequently_atTop.mpr
  intro M
  obtain ⟨N, hMN, A, hA, hB, hgain⟩ := hwitness M
  refine ⟨N, hMN, hgain.trans ?_⟩
  exact_mod_cast Nat.pow_le_pow_left (card_le_f hA hB) 3

/-- The Bose–Chowla inputs give cubic density strictly above one arbitrarily far out.
This is a subsequence lower bound, not the all-input lower asymptotic. -/
theorem frequently_f_cube_gt :
    ∃ᶠ N : ℕ in atTop, (N : ℝ) < (f N 3 : ℝ) ^ 3 := by
  apply frequently_atTop.mpr
  intro M
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (M + 2)
  have hpcube : p ≤ p ^ 3 := Nat.le_pow (by decide)
  have htwo : 2 ≤ p ^ 3 := hp.two_le.trans hpcube
  have hsub : p ^ 3 - 2 + 2 = p ^ 3 := Nat.sub_add_cancel htwo
  have hcard := Nat.pow_le_pow_left (boseChowla_lower p hp) 3
  refine ⟨p ^ 3 - 2, by omega, ?_⟩
  exact_mod_cast (show p ^ 3 - 2 < (f (p ^ 3 - 2) 3) ^ 3 by omega)

/-- If the cubic density has a limit, that limit cannot be less than one. -/
theorem one_le_of_tendsto_cubic_density {c : ℝ}
    (hc : Tendsto (fun N ↦ (f N 3 : ℝ) ^ 3 / (N : ℝ)) atTop (nhds c)) : 1 ≤ c := by
  apply ge_of_tendsto_of_frequently hc
  apply (frequently_f_cube_gt.and_eventually (eventually_ge_atTop (1 : ℕ))).mono
  rintro N ⟨hgain, hN⟩
  have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact (le_div_iff₀ hpos).mpr (by simpa using hgain.le)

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
