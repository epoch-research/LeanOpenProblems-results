import FormalConjecturesUtil
import Submission.Bose
import Submission.PrimeGap
import Submission.IntervalBound
import Submission.GreenEnergy
import Submission.GreenHolder
import Submission.GreenTest
import Submission.GreenFinite
import Submission.LiftBound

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

/-- The Bose–Chowla construction gives the lower half of the asymptotic
estimate, uniformly over all sufficiently large `N`. -/
theorem eventually_mul_rpow_lt_f {r : ℕ} (hr : 2 ≤ r) {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ (1 / (r : ℝ)) < (f N r : ℝ) := by
  classical
  have hr' : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / r)) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hr')).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (primePow_interval c hc₀ hc₁)] with N hN
  obtain ⟨q, hq, hlow, hhi⟩ := hN
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let : Fintype K := .ofFinite _
  have hcard : Fintype.card K = p ^ k := by rw [Fintype.card_eq_nat_card, GaloisField.card p k hk.ne']
  obtain ⟨A, hA, hAcard, hAprop⟩ := Bose.exists_Bh K p r hr
  rw [hcard] at hA hAcard
  have hsize : (p ^ k) ^ r ≤ N := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hhi.le r
    rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) (by omega)] at h
    exact_mod_cast h
  have hsub : A ⊆ Icc 1 N := hA.trans (Icc_subset_Icc_right (Nat.sub_le _ _ |>.trans hsize))
  have hle : A.card ≤ f N r := by
    unfold f
    exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hsub, hAprop⟩)
  rw [hAcard] at hle
  exact hlow.trans_le (by exact_mod_cast hle)

/-- There is an additive gain of one at every prime-power scale: the two
endpoints represent the same modular mark but different ordinary integers. -/
theorem f_primePow_endpoint {q r : ℕ} (hq : IsPrimePow q) (hr : 2 ≤ r) :
    q+1 ≤ f (q^r) r := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let : Fintype K := .ofFinite _
  have hcard : Fintype.card K = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk.ne']
  obtain ⟨A, hA, hAcard, hAprop⟩ := Bose.exists_Bh_endpoint K p r hr
  rw [hcard] at hA hAcard
  rw [← hAcard]
  unfold f
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hA, hAprop⟩)

/-- A bounded additive excess occurs infinitely often; this is compatible
with the proposed *ratio* asymptotic. -/
theorem frequently_add_one_le_f {r : ℕ} (hr : 2 ≤ r) : ∃ᶠ N : ℕ in atTop,
    (N : ℝ)^(1/(r : ℝ)) + 1 ≤ (f N r : ℝ) := by
  rw [frequently_atTop]
  intro M
  obtain ⟨q, hqM, hq⟩ := Nat.exists_infinite_primes M
  have hr₀ : r ≠ 0 := by omega
  refine ⟨q^r, hqM.trans (Nat.le_self_pow hr₀ q), ?_⟩
  rw [Nat.cast_pow, one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg q) hr₀]
  exact_mod_cast f_primePow_endpoint hq.isPrimePow hr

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

/-- The maximal cardinality has the elementary interval bound with leading cubic constant four. -/
theorem f_cube_upper (N : ℕ) : (f N 3)^3 ≤ 4*N + 6*(f N 3)^2 := by
  classical
  let C := (Icc 1 N).powerset.filter IntervalCounting.Unique
  change (C.sup card)^3 ≤ 4*N + 6*(C.sup card)^2
  by_cases hc : C.Nonempty
  · obtain ⟨A, hA, e⟩ := C.exists_mem_eq_sup hc card
    obtain ⟨hsub, hu⟩ := mem_filter.mp hA
    rw [e]
    exact IntervalCounting.card_cube_bound A (mem_powerset.mp hsub) hu
  · simp [not_nonempty_iff_eq_empty.mp hc]

/-- Finite cubic estimate with the Fourier constant and a quadratic remainder. -/
theorem f_cube_upper_seven_halves : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ,
    (f N 3 : ℝ)^3 ≤ (7/2 : ℝ)*N + B*(f N 3 : ℝ)^2 := by
  classical
  obtain ⟨B, hB, hbound⟩ := Green.card_cube_upper_with_error
  refine ⟨B, hB, ?_⟩
  intro N
  let C := (Icc 1 N).powerset.filter IntervalCounting.Unique
  change ((C.sup card : ℕ) : ℝ)^3 ≤ (7/2 : ℝ)*N + B*((C.sup card : ℕ) : ℝ)^2
  by_cases h : C.Nonempty
  · obtain ⟨A, hA, he⟩ := C.exists_mem_eq_sup h card
    rw [he]
    exact hbound N A (mem_powerset.mp (mem_filter.mp hA).1) (mem_filter.mp hA).2
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- For cardinalities the remainder is bounded by a constant independent of `N`. -/
theorem f_upper_additive_constant : ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ,
    (f N 3 : ℝ) ≤ ((7/2 : ℝ)*N)^(1/3 : ℝ) + B := by
  obtain ⟨B, hB, hbound⟩ := f_cube_upper_seven_halves
  refine ⟨B, hB, fun N ↦ ?_⟩
  let m := (f N 3 : ℝ)
  let a := (7/2 : ℝ)*N
  have ha : 0 ≤ a := by dsimp [a]; positivity
  by_cases h : m ≤ B
  · exact h.trans (le_add_of_nonneg_left (Real.rpow_nonneg ha _))
  · have hd : 0 ≤ m-B := sub_nonneg.mpr (le_of_not_ge h)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    have h1 : (m-B)^2 ≤ m^2 := pow_le_pow_left₀ hd (by linarith) _
    have h2 : (m-B)^3 ≤ a := by
      have h0 : m^3 ≤ a+B*m^2 := hbound N
      nlinarith only [mul_le_mul_of_nonneg_right h1 hd, h0]
    have h3 : (m-B) ≤ a^(1/3 : ℝ) := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Real.rpow_nonneg ha _)
      rw [← Real.rpow_mul_natCast ha]; norm_num; exact h2
    change m ≤ a^(1/3 : ℝ) + B; linarith only [h3]

/-- The quadratic error in `f_cube_upper` can be absorbed into `ε * N` for large `N`. -/
theorem eventually_cube_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N 3 : ℝ)^3 ≤ (4 + ε) * (N : ℝ) := by
  have hroot : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun N : ℕ ↦ (f N 3 : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (hroot.const_mul_atTop (by norm_num : 0 < (1 : ℝ) / 2))
    filter_upwards [eventually_mul_rpow_lt_f (r := 3) (by decide) (c := (1 : ℝ) / 2)
      (by norm_num) (by norm_num)] with N hN using hN.le
  filter_upwards [hf.eventually_ge_atTop (6 * (4 + ε) / ε)] with N hN
  have hsize : 6 * (4 + ε) ≤ (f N 3 : ℝ) * ε := (div_le_iff₀ hε).mp hN
  have hbound : (f N 3 : ℝ)^3 ≤ 4 * (N : ℝ) + 6 * (f N 3 : ℝ)^2 := by
    exact_mod_cast f_cube_upper N
  nlinarith only [mul_le_mul_of_nonneg_right hsize (sq_nonneg (f N 3 : ℝ)),
    mul_le_mul_of_nonneg_left hbound (show 0 ≤ 4 + ε by linarith)]

/-- Fourier-packet refinement of `eventually_cube_upper`. -/
theorem eventually_cube_upper_seven_halves {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (f N 3 : ℝ)^3 ≤ (7 / 2 + ε) * (N : ℝ) := by
  classical
  obtain ⟨S, w, hS, hcos, hw⟩ := Green.exists_test
  have hs0 : 0 ∉ S := fun h ↦ (lt_irrefl 0) (hS _ h)
  filter_upwards [Green.packet_bound S hs0 ε hε, eventually_ge_atTop 1] with N hpacket hN
  let C := (Icc 1 N).powerset.filter IntervalCounting.Unique
  change ((C.sup card : ℕ) : ℝ)^3 ≤ _
  by_cases h : C.Nonempty
  · obtain ⟨A, hA, he⟩ := C.exists_mem_eq_sup h card
    obtain ⟨hsub', hu⟩ := mem_filter.mp hA
    have hsub := mem_powerset.mp hsub'
    rw [he]
    by_cases hA0 : A.card = 0
    · simp only [hA0, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0)]; positivity
    have hk := Green.two_mul_le_period N
    have hlower := Green.packetMass_fourth_lower S w hS hcos hw (by norm_num)
      hk (by omega) A hsub
    change _ ≤ 14 * ∑ j ∈ S, (Green.mass A (Green.period N) j)^4 at hlower
    have hupper := hpacket A hsub hu
    apply (mul_le_mul_iff_left₀ (show 0 < (A.card : ℝ) by exact_mod_cast Nat.pos_of_ne_zero hA0)).mp
    nlinarith only [hlower, hupper, mul_nonneg (mul_nonneg hε.le (Nat.cast_nonneg N)) (Nat.cast_nonneg A.card)]
  · simp [not_nonempty_iff_eq_empty.mp h]; positivity

/-- Thanks to the lower construction, the only missing direction is the sharp
upper estimate at every fixed multiplicative factor greater than one. -/
theorem boseChowla_iff_upper {r : ℕ} (hr : 2 ≤ r) : BoseChowlaConjecture r ↔
    ∀ c : ℝ, 1 < c → ∀ᶠ N : ℕ in atTop, (f N r : ℝ) < c * (N : ℝ)^(1/(r:ℝ)) := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ)^(1/(r:ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _
  unfold BoseChowlaConjecture
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hpos.mono fun N hN ↦ hN.ne')]
  change Tendsto (fun N : ℕ ↦ (f N r : ℝ) / (N : ℝ)^(1/(r:ℝ))) atTop _ ↔ _
  rw [tendsto_order]
  constructor
  · rintro ⟨_, hu⟩ c hc
    filter_upwards [hu c hc, hpos] with N hN hN₀ using (div_lt_iff₀ hN₀).mp hN
  · intro hu
    constructor
    · intro c hc
      have hc' : max (1 / 2 : ℝ) c < 1 := max_lt (by norm_num) hc
      filter_upwards [eventually_mul_rpow_lt_f hr (lt_max_of_lt_left (by norm_num : (0:ℝ)<1/2)) hc',
        hpos] with N hN hN₀
      exact (le_max_right _ c).trans_lt ((lt_div_iff₀ hN₀).mpr hN)
    · intro c hc
      filter_upwards [hu c hc, hpos] with N hN hN₀ using (div_lt_iff₀ hN₀).mpr hN

/-- Enlarging the containing interval never decreases the extremal size. -/
theorem f_mono {M N r : ℕ} (h : M ≤ N) : f M r ≤ f N r := by
  classical
  unfold f
  apply Finset.sup_mono
  intro A hA
  obtain ⟨hsub, hu⟩ := mem_filter.mp hA
  exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hsub).trans (Icc_subset_Icc_right h)), hu⟩

/-- It suffices to test the sharp upper bound at the field-construction scales
`q ^ r` as `q` ranges over prime powers. -/
theorem boseChowla_iff_primePow_upper {r : ℕ} (hr : 2 ≤ r) : BoseChowlaConjecture r ↔
    ∀ c : ℝ, 1 < c → ∀ᶠ q : ℕ in atTop, IsPrimePow q → (f (q^r) r : ℝ) < c * q := by
  rw [boseChowla_iff_upper hr]
  have hr0 : r ≠ 0 := by omega
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  constructor
  · intro hu c hc
    have hpow : Tendsto (fun q : ℕ ↦ q ^ r) atTop atTop := by
      apply tendsto_atTop_mono' _ _ tendsto_id
      filter_upwards [eventually_ge_atTop 1] with q hq
      exact Nat.le_self_pow hr0 q
    filter_upwards [hpow.eventually (hu c hc)] with q hq
    intro _
    simpa only [Nat.cast_pow, one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg q) hr0] using hq
  · intro h c hc
    let s := Real.sqrt c
    have hs : 1 < s := (Real.lt_sqrt (by norm_num) |>.mpr (by simpa using hc))
    have hss : s * s = c := by have e := Real.sq_sqrt (show 0 ≤ c by linarith); simpa only [s, pow_two] using e
    have hs0 : 0 < s := zero_lt_one.trans hs
    let R := fun N : ℕ ↦ (N : ℝ)^(1/(r:ℝ))
    have hR : Tendsto R atTop atTop := (tendsto_rpow_atTop (one_div_pos.mpr hrpos)).comp tendsto_natCast_atTop_atTop
    have hsi : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
    obtain ⟨Q, hQ⟩ := eventually_atTop.mp (h s hs)
    filter_upwards [(hR.const_mul_atTop hs0).eventually (primePow_interval s⁻¹ (inv_pos.mpr hs0) hsi), hR.eventually_ge_atTop (Q:ℝ)] with N hN hRQ
    obtain ⟨q, hq, hlo, hhi⟩ := hN
    change s⁻¹ * (s * R N) < (q : ℝ) at hlo
    rw [inv_mul_cancel_left₀ hs0.ne'] at hlo
    have hQq : Q ≤ q := by exact_mod_cast (hRQ.trans hlo.le)
    have hNq : N ≤ q^r := by
      have hh := pow_le_pow_left₀ (show 0 ≤ R N from Real.rpow_nonneg (by positivity) _) hlo.le r
      dsimp only [R] at hh
      rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hr0] at hh
      exact_mod_cast hh
    calc (f N r : ℝ) ≤ f (q^r) r := by exact_mod_cast (f_mono hNq (r:=r))
      _ < s * q := hQ q hQq hq
      _ < s * (s * R N) := mul_lt_mul_of_pos_left hhi hs0
      _ = c * R N := by rw [← mul_assoc, hss]

/-- The negation would require a persistent gain at prime-power scales. -/
theorem not_boseChowla_iff_primePow_excess {r : ℕ} (hr : 2 ≤ r) : ¬ BoseChowlaConjecture r ↔
    ∃ c : ℝ, 1 < c ∧ ∀ M : ℕ, ∃ q ≥ M, IsPrimePow q ∧ c * q ≤ (f (q^r) r : ℝ) := by
  rw [boseChowla_iff_primePow_upper hr]
  simp only [eventually_atTop]
  push Not
  rfl

end Erdos241

theorem Erdos241.erdos_241.disproof : ¬ (type_of% @Erdos241.erdos_241) := sorry
