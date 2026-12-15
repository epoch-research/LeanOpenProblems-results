import Submission.SmoothShiftNecessary1057
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Counting-version necessary condition

An elementary dyadic decomposition turns a fixed power bound on a prime set
into summability of its Dirichlet series. Applying the independently checked
rough-shift theorem gives the favorable-scale count condition of §3 of
`IndependentUpperResearch1057.md`. No admitted theorem is used.
-/

open Nat Real Filter Set Finset Erdos1057SmoothNecessary
open scoped Topology BigOperators

namespace Erdos1057SmoothCounts

/-- Decompose a finite interval into the usual dyadic blocks. -/
theorem sum_dyadic_blocks (f : ℕ → ℝ) (m : ℕ) :
    (∑ n ∈ Finset.Ico 1 (2 ^ m), f n) =
      ∑ k ∈ Finset.range m, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    symm
    apply Finset.sum_Ico_consecutive f Nat.one_le_two_pow
    exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)

/-- A single dyadic block of the prime series, under an explicit count bound. -/
theorem supportedPrimeTerm_dyadic_le (S : Set ℕ) (a s C : ℝ)
    (_ha : 0 ≤ a) (hs : 0 < s) (_hC : 0 ≤ C)
    (hcount : ∀ N : ℕ, 1 ≤ N →
      ((supportedPrimes S N).card : ℝ) ≤ C * (N : ℝ) ^ a)
    (k : ℕ) :
    (∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), supportedPrimeTerm S s p) ≤
      C * (2 : ℝ) ^ a * ((2 : ℝ) ^ (a - s)) ^ k := by
  classical
  let T : Finset ℕ := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
    (fun p ↦ p.Prime ∧ p ∈ S)
  have hsum : (∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), supportedPrimeTerm S s p) =
      ∑ p ∈ T, (p : ℝ) ^ (-s) := by
    unfold T supportedPrimeTerm
    rw [Finset.sum_filter]
  have hsub : T ⊆ supportedPrimes S (2 ^ (k + 1)) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpr := Finset.mem_Ico.mp hp'.1
    simp only [supportedPrimes, Finset.mem_filter, Nat.mem_primesBelow]
    exact ⟨⟨by omega, hp'.2.1⟩, hp'.2.2⟩
  have hcard : (T.card : ℝ) ≤ C * (((2 ^ (k + 1) : ℕ) : ℝ) ^ a) := by
    have h := Finset.card_le_card hsub
    have h' : (T.card : ℝ) ≤ ((supportedPrimes S (2 ^ (k + 1))).card : ℝ) := by exact_mod_cast h
    exact h'.trans (hcount (2 ^ (k + 1)) Nat.one_le_two_pow)
  have hlo : 0 < (((2 ^ k : ℕ) : ℝ)) := by positivity
  have hterm (p : ℕ) (hp : p ∈ T) :
      (p : ℝ) ^ (-s) ≤ (((2 ^ k : ℕ) : ℝ) ^ (-s)) := by
    have hp' := Finset.mem_filter.mp hp
    have hle : ((2 ^ k : ℕ) : ℝ) ≤ p := by exact_mod_cast (Finset.mem_Ico.mp hp'.1).1
    exact Real.rpow_le_rpow_of_nonpos hlo hle (by linarith)
  have hgeom : C * (((2 ^ (k + 1) : ℕ) : ℝ) ^ a) * (((2 ^ k : ℕ) : ℝ) ^ (-s)) =
      C * (2 : ℝ) ^ a * ((2 : ℝ) ^ (a - s)) ^ k := by
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [← Real.rpow_pow_comm (by norm_num) a (k + 1),
      ← Real.rpow_pow_comm (by norm_num) (-s) k, pow_succ]
    have he : (2 : ℝ) ^ a * (2 : ℝ) ^ (-s) = (2 : ℝ) ^ (a - s) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
    calc
      _ = C * (2 : ℝ) ^ a * (((2 : ℝ) ^ a * (2 : ℝ) ^ (-s)) ^ k) := by
        rw [mul_pow]
        ring
      _ = _ := by rw [he]
  calc
    _ = ∑ p ∈ T, (p : ℝ) ^ (-s) := hsum
    _ ≤ (T.card : ℝ) * (((2 ^ k : ℕ) : ℝ) ^ (-s)) := by
      simpa only [nsmul_eq_mul] using
        (Finset.sum_le_card_nsmul T (fun p ↦ (p : ℝ) ^ (-s)) _ hterm)
    _ ≤ (C * (((2 ^ (k + 1) : ℕ) : ℝ) ^ a)) * (((2 ^ k : ℕ) : ℝ) ^ (-s)) :=
      mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hlo.le _)
    _ = _ := hgeom

/-- A prime count of order `N^a` implies absolute summability for every
`s > max(a,0)`. This is the elementary count-to-Dirichlet-series step. -/
theorem supportedPrimeTerm_summable_of_count (S : Set ℕ) (a s C : ℝ)
    (ha : 0 ≤ a) (hs : 0 < s) (has : a < s) (hC : 0 ≤ C)
    (hcount : ∀ N : ℕ, 1 ≤ N →
      ((supportedPrimes S N).card : ℝ) ≤ C * (N : ℝ) ^ a) :
    Summable (supportedPrimeTerm S s) := by
  let ρ : ℝ := (2 : ℝ) ^ (a - s)
  let g : ℕ → ℝ := fun k ↦ C * (2 : ℝ) ^ a * ρ ^ k
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg : Summable g := (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hg0 (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity
  have hf0 : supportedPrimeTerm S s 0 = 0 := by simp [supportedPrimeTerm]
  apply summable_of_sum_range_le (fun n ↦ supportedPrimeTerm_nonneg S s n)
    (c := ∑' k, g k)
  intro m
  have hle : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hsum : (∑ n ∈ Finset.range (2 ^ m), supportedPrimeTerm S s n) =
      ∑ n ∈ Finset.Ico 1 (2 ^ m), supportedPrimeTerm S s n := by
    have h := Finset.sum_range_add_sum_Ico (supportedPrimeTerm S s) (m := 1) (n := 2 ^ m)
      Nat.one_le_two_pow
    simpa [hf0] using h.symm
  calc
    (∑ n ∈ Finset.range m, supportedPrimeTerm S s n) ≤
        ∑ n ∈ Finset.range (2 ^ m), supportedPrimeTerm S s n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
      intro n hn hnot
      exact supportedPrimeTerm_nonneg S s n
    _ = ∑ k ∈ Finset.range m,
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), supportedPrimeTerm S s n := by
      rw [hsum, sum_dyadic_blocks]
    _ ≤ ∑ k ∈ Finset.range m, g k := by
      apply Finset.sum_le_sum
      intro k hk
      exact supportedPrimeTerm_dyadic_le S a s C ha hs hC hcount k
    _ ≤ ∑' k, g k := Summable.sum_le_tsum _ (fun k hk ↦ hg0 k) hg

/-- Eventual fixed-power bounds suffice: the finitely many small scales can be
absorbed into one constant. -/
theorem supportedPrimeTerm_summable_of_eventual_count (S : Set ℕ) (a s C : ℝ)
    (ha : 0 ≤ a) (hs : 0 < s) (has : a < s)
    (hcount : ∀ᶠ N : ℕ in atTop,
      ((supportedPrimes S N).card : ℝ) ≤ C * (N : ℝ) ^ a) :
    Summable (supportedPrimeTerm S s) := by
  classical
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hcount
  let D : ℝ := max C ((N₀ : ℝ) + 1)
  have hD : 0 ≤ D := by
    have h := le_max_right C ((N₀ : ℝ) + 1)
    have hn : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    linarith
  have hCD : C ≤ D := le_max_left _ _
  have hN₀D : (N₀ : ℝ) + 1 ≤ D := le_max_right _ _
  have hglobal (N : ℕ) (hN : 1 ≤ N) :
      ((supportedPrimes S N).card : ℝ) ≤ D * (N : ℝ) ^ a := by
    have hpow1 : 1 ≤ (N : ℝ) ^ a := by
      apply Real.one_le_rpow _ ha
      exact_mod_cast hN
    by_cases hlarge : N₀ ≤ N
    · exact (hN₀ N hlarge).trans <|
        mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    · have hcard : (supportedPrimes S N).card ≤ N + 1 := by
        calc
          _ ≤ (Finset.range (N + 1)).card := by
            apply Finset.card_le_card
            intro p hp
            have hp' := Finset.mem_filter.mp hp
            exact Finset.mem_range.mpr (Nat.mem_primesBelow.mp hp'.1).1
          _ = N + 1 := Finset.card_range _
      have hcardR : ((supportedPrimes S N).card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hcard
      have hsmall : (N : ℝ) + 1 ≤ (N₀ : ℝ) + 1 := by
        have hNN : N ≤ N₀ := Nat.le_of_lt (Nat.lt_of_not_ge hlarge)
        have hNN' : (N : ℝ) ≤ N₀ := by exact_mod_cast hNN
        linarith
      calc
        ((supportedPrimes S N).card : ℝ) ≤ (N : ℝ) + 1 := hcardR
        _ ≤ (N₀ : ℝ) + 1 := hsmall
        _ ≤ D := hN₀D
        _ = D * 1 := by ring
        _ ≤ D * (N : ℝ) ^ a := mul_le_mul_of_nonneg_left hpow1 hD
  exact supportedPrimeTerm_summable_of_count S a s D ha hs has hD hglobal

/-- An eventual exponent deficit for the smooth-shifted prime count implies a
fixed exponent deficit for the whole Carmichael count. -/
theorem smoothShift_count_deficit_implies_power_saving (ε a C : ℝ)
    (hε : 0 < ε) (ha : 0 ≤ a) (ha1 : a < 1)
    (hcount : ∀ᶠ N : ℕ in atTop,
      ((supportedPrimes (smoothShifted ε) N).card : ℝ) ≤ C * (N : ℝ) ^ a) :
    ∃ δ K : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
      Erdos1057.carmichaelCounting x ≤ K * x ^ (1 - δ) := by
  let s : ℝ := (a + 1) / 2
  have hs0 : 0 < s := by dsimp [s]; linarith
  have has : a < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hsum : Summable (supportedPrimeTerm (smoothShifted ε) s) :=
    supportedPrimeTerm_summable_of_eventual_count _ a s C ha hs0 has hcount
  let δ : ℝ := savingExponent (ε / 4) s
  let K : ℝ := 8 + 2 * roughEulerBound (ε / 4) +
    2 * Real.exp (∑' p, supportedPrimeTerm (smoothShifted ε) s p)
  refine ⟨δ, K, savingExponent_pos (by positivity : 0 < ε / 4) hs1, ?_⟩
  exact shifted_prime_summable_implies_power_saving ε s hε hs1 hsum

/-- In particular, such a fixed exponent deficit for the shifted-prime count
contradicts the exact formal conjecture. -/
theorem smoothShift_count_deficit_refutes_spec (ε a C : ℝ)
    (hε : 0 < ε) (ha : 0 ≤ a) (ha1 : a < 1)
    (hcount : ∀ᶠ N : ℕ in atTop,
      ((supportedPrimes (smoothShifted ε) N).card : ℝ) ≤ C * (N : ℝ) ^ a) :
    ¬ (type_of% @Erdos1057.erdos_1057) := by
  obtain ⟨δ, K, hδ, hbound⟩ :=
    smoothShift_count_deficit_implies_power_saving ε a C hε ha ha1 hcount
  exact fixed_power_saving_refutes_spec hδ hbound

/-- Count version of the necessary condition: for every positive smoothness
and every fixed `η>0`, arbitrarily large integer scales contain more than
`N^(1-η)` smooth-shifted primes. It is an implication, not an unconditional
claim that such scales exist. -/
theorem erdos_1057_implies_smoothShift_favorable_scales
    (hlimit : type_of% @Erdos1057.erdos_1057) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
      (N : ℝ) ^ (1 - η) < ((supportedPrimes (smoothShifted ε) N).card : ℝ) := by
  let a : ℝ := max (1 - η) 0
  have ha : 0 ≤ a := le_max_right _ _
  have ha1 : a < 1 := max_lt (by linarith) (by norm_num)
  have hηa : 1 - η ≤ a := le_max_left _ _
  intro N₀
  have hex : ∃ N : ℕ, max N₀ 1 ≤ N ∧
      (N : ℝ) ^ a < ((supportedPrimes (smoothShifted ε) N).card : ℝ) := by
    by_contra hnex
    have hevent : ∀ᶠ N : ℕ in atTop,
        ((supportedPrimes (smoothShifted ε) N).card : ℝ) ≤ (1 : ℝ) * (N : ℝ) ^ a := by
      apply Filter.eventually_atTop.mpr
      refine ⟨max N₀ 1, ?_⟩
      intro N hN
      have hn : ¬ (N : ℝ) ^ a < ((supportedPrimes (smoothShifted ε) N).card : ℝ) := by
        intro h
        exact hnex ⟨N, hN, h⟩
      simpa using le_of_not_gt hn
    exact (smoothShift_count_deficit_refutes_spec ε a 1 hε ha ha1 hevent) hlimit
  obtain ⟨N, hN, hcount⟩ := hex
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans (le_max_right N₀ 1) hN)
  have hp := Real.rpow_le_rpow_of_exponent_le hN1 hηa
  exact ⟨N, (le_max_left N₀ 1).trans hN, hp.trans_lt hcount⟩

/-- The logarithmic exponent used for the shifted-prime count. The count at
`N` includes primes `p ≤ N`, and adding 1 avoids the zero-count logarithm. -/
noncomputable def countExponentRatio (S : Set ℕ) (N : ℕ) : ℝ :=
  Real.log (1 + ((supportedPrimes S N).card : ℝ)) / Real.log (N : ℝ)

/-- The upper exponent of smooth-shifted primes along integer scales. -/
noncomputable def smoothShiftExponent (ε : ℝ) : ℝ :=
  Filter.limsup (countExponentRatio (smoothShifted ε)) atTop

/-- A trivial cardinal estimate for every prime support. -/
theorem supportedPrimes_card_le_succ (S : Set ℕ) (N : ℕ) :
    (supportedPrimes S N).card ≤ N + 1 := by
  classical
  calc
    _ ≤ (Finset.range (N + 1)).card := by
      apply Finset.card_le_card
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_range.mpr (Nat.mem_primesBelow.mp hp'.1).1
    _ = N + 1 := Finset.card_range _

/-- The upper exponent of an arbitrary prime support is at most one, expressed
as an eventual logarithmic inequality. -/
theorem eventually_countExponentRatio_lt (S : Set ℕ) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ N : ℕ in atTop, countExponentRatio S N < b := by
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (b - 1)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < b - 1 by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht.eventually_gt_atTop 2] with N hN hpow
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hNgt : 1 < (N : ℝ) := by linarith
  have hc : ((supportedPrimes S N).card : ℝ) ≤ (N : ℝ) + 1 := by
    exact_mod_cast supportedPrimes_card_le_succ S N
  have hfirst : 1 + ((supportedPrimes S N).card : ℝ) ≤ 2 * (N : ℝ) := by linarith
  have hmul : 2 * (N : ℝ) < ((N : ℝ) ^ (b - 1)) * (N : ℝ) :=
    mul_lt_mul_of_pos_right hpow hNpos
  have hrpow : ((N : ℝ) ^ (b - 1)) * (N : ℝ) = (N : ℝ) ^ b := by
    calc
      _ = (N : ℝ) ^ (b - 1) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((b - 1) + 1) := (Real.rpow_add hNpos _ _).symm
      _ = (N : ℝ) ^ b := by congr 1; ring
  have hnum : 1 + ((supportedPrimes S N).card : ℝ) < (N : ℝ) ^ b :=
    hfirst.trans_lt (hrpow ▸ hmul)
  have hnumpos : 0 < 1 + ((supportedPrimes S N).card : ℝ) := by positivity
  have hlog := Real.log_lt_log hnumpos hnum
  rw [Real.log_rpow hNpos] at hlog
  exact (div_lt_iff₀ (Real.log_pos hNgt)).mpr hlog

theorem countExponentRatio_eventually_nonneg (S : Set ℕ) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ countExponentRatio S N := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hNgt : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  apply div_nonneg _ (Real.log_pos hNgt).le
  apply Real.log_nonneg
  have hc : 0 ≤ ((supportedPrimes S N).card : ℝ) := Nat.cast_nonneg _
  linarith

theorem countExponentRatio_isBounded (S : Set ℕ) :
    (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (countExponentRatio S) := by
  apply Filter.isBoundedUnder_of_eventually_le (a := (2 : ℝ))
  exact (eventually_countExponentRatio_lt S (by norm_num : (1 : ℝ) < 2)).mono
    (fun N hN ↦ hN.le)

theorem countExponentRatio_isCobounded (S : Set ℕ) :
    (atTop : Filter ℕ).IsCoboundedUnder (· ≤ ·) (countExponentRatio S) := by
  have h := Filter.isBoundedUnder_of_eventually_ge (countExponentRatio_eventually_nonneg S)
  exact h.isCobounded_le

/-- Unconditionally, the upper count exponent of any prime support is at most 1. -/
theorem countExponentRatio_limsup_le_one (S : Set ℕ) :
    Filter.limsup (countExponentRatio S) atTop ≤ 1 := by
  apply (Filter.limsup_le_iff (countExponentRatio_isCobounded S)
    (countExponentRatio_isBounded S)).mpr
  intro b hb
  exact eventually_countExponentRatio_lt S hb

/-- The exact limsup formulation of the necessary condition: an affirmative
answer forces the smooth-shifted prime count to have upper exponent 1 for every
positive `ε`. This says nothing about the count on all scales. -/
theorem erdos_1057_implies_smoothShiftExponent_eq_one
    (hlimit : type_of% @Erdos1057.erdos_1057) (ε : ℝ) (hε : 0 < ε) :
    smoothShiftExponent ε = 1 := by
  apply le_antisymm
  · exact countExponentRatio_limsup_le_one (smoothShifted ε)
  · apply (Filter.le_limsup_iff (countExponentRatio_isCobounded (smoothShifted ε))
      (countExponentRatio_isBounded (smoothShifted ε))).mpr
    intro b hb
    let η : ℝ := (1 - b) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    have hba : b < 1 - η := by dsimp [η]; linarith
    apply Filter.frequently_atTop.mpr
    intro N₀
    obtain ⟨N, hN, hc⟩ := erdos_1057_implies_smoothShift_favorable_scales
      hlimit ε η hε hη (max N₀ 2)
    have hN' : 2 ≤ N := (le_max_right N₀ 2).trans hN
    have hNgt : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hNpos : 0 < (N : ℝ) := by linarith
    have hnum : (N : ℝ) ^ (1 - η) ≤
        1 + ((supportedPrimes (smoothShifted ε) N).card : ℝ) := by linarith
    have hlog := Real.le_log_of_rpow_le hNpos hnum
    have hratio : 1 - η ≤ countExponentRatio (smoothShifted ε) N :=
      (le_div_iff₀ (Real.log_pos hNgt)).mpr hlog
    exact ⟨N, (le_max_left N₀ 2).trans hN, hba.trans_le hratio⟩

/-- Equivalently, upper count exponent less than one is a sufficient
condition for the failure of the conjecture. -/
theorem smoothShiftExponent_lt_one_refutes_spec (ε : ℝ) (hε : 0 < ε)
    (hα : smoothShiftExponent ε < 1) : ¬ (type_of% @Erdos1057.erdos_1057) := by
  intro hlimit
  have h := erdos_1057_implies_smoothShiftExponent_eq_one hlimit ε hε
  linarith

/-- The count at a real scale, using the natural floor only to make the finite
set explicit. -/
noncomputable def primeCountReal (S : Set ℕ) (x : ℝ) : ℕ :=
  (supportedPrimes S ⌊x⌋₊).card

/-- Its elements are exactly the primes in `S` that are at most the real scale. -/
theorem mem_supportedPrimes_floor_iff (S : Set ℕ) (x : ℝ) (p : ℕ) :
    p ∈ supportedPrimes S ⌊x⌋₊ ↔ p.Prime ∧ p ∈ S ∧ (p : ℝ) ≤ x := by
  classical
  simp only [supportedPrimes, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨hfloor, hp⟩, hS⟩
    exact ⟨hp, hS, (Nat.le_floor_iff' hp.ne_zero).mp hfloor⟩
  · rintro ⟨hp, hS, hle⟩
    exact ⟨⟨(Nat.le_floor_iff' hp.ne_zero).mpr hle, hp⟩, hS⟩

/-- The literal real-scale logarithmic count ratio from the paper. -/
noncomputable def realCountExponentRatio (S : Set ℕ) (x : ℝ) : ℝ :=
  Real.log (1 + (primeCountReal S x : ℝ)) / Real.log x

/-- The paper's real-scale upper exponent `α_ε`. -/
noncomputable def realSmoothShiftExponent (ε : ℝ) : ℝ :=
  Filter.limsup (realCountExponentRatio (smoothShifted ε)) atTop

theorem tendsto_natFloor_real_atTop : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop (N : ℝ)] with x hx
  exact Nat.le_floor hx

/-- Between consecutive integers the numerator is constant and the log
denominator increases. -/
theorem realCountExponentRatio_le_floor (S : Set ℕ) {x : ℝ} (hx : 2 ≤ x) :
    realCountExponentRatio S x ≤ countExponentRatio S ⌊x⌋₊ := by
  have hfloor : 2 ≤ ⌊x⌋₊ := by apply Nat.le_floor; norm_num; linarith
  have hfloorR : (1 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (show 1 < ⌊x⌋₊ by omega)
  have hfloor0 : 0 < (⌊x⌋₊ : ℝ) := by linarith
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log hfloor0 (Nat.floor_le (by linarith))
  have hnum : 0 ≤ Real.log (1 + (primeCountReal S x : ℝ)) := by
    apply Real.log_nonneg
    have hc : 0 ≤ (primeCountReal S x : ℝ) := Nat.cast_nonneg _
    linarith
  exact div_le_div_of_nonneg_left hnum (Real.log_pos hfloorR) hlog

theorem realCountExponentRatio_eventually_nonneg (S : Set ℕ) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ realCountExponentRatio S x := by
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  apply div_nonneg _ hlog.le
  apply Real.log_nonneg
  have hc : 0 ≤ (primeCountReal S x : ℝ) := Nat.cast_nonneg _
  linarith

theorem realCountExponentRatio_eventually_lt (S : Set ℕ) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ x : ℝ in atTop, realCountExponentRatio S x < b := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    tendsto_natFloor_real_atTop.eventually (eventually_countExponentRatio_lt S hb)] with x hx hn
  exact (realCountExponentRatio_le_floor S hx).trans_lt hn

theorem realCountExponentRatio_isBounded (S : Set ℕ) :
    (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) (realCountExponentRatio S) := by
  apply Filter.isBoundedUnder_of_eventually_le (a := (2 : ℝ))
  exact (realCountExponentRatio_eventually_lt S (by norm_num : (1 : ℝ) < 2)).mono
    (fun x hx ↦ hx.le)

theorem realCountExponentRatio_isCobounded (S : Set ℕ) :
    (atTop : Filter ℝ).IsCoboundedUnder (· ≤ ·) (realCountExponentRatio S) := by
  have h := Filter.isBoundedUnder_of_eventually_ge (realCountExponentRatio_eventually_nonneg S)
  exact h.isCobounded_le

/-- Real and integer scale upper exponents coincide, for every prime support. -/
theorem realCountExponent_limsup_eq_integer (S : Set ℕ) :
    Filter.limsup (realCountExponentRatio S) atTop =
      Filter.limsup (countExponentRatio S) atTop := by
  apply le_antisymm
  · apply (Filter.limsup_le_iff (realCountExponentRatio_isCobounded S)
      (realCountExponentRatio_isBounded S)).mpr
    intro b hb
    have hn : ∀ᶠ N : ℕ in atTop, countExponentRatio S N < b :=
      Filter.eventually_lt_of_limsup_lt hb (countExponentRatio_isBounded S)
    filter_upwards [eventually_ge_atTop (2 : ℝ), tendsto_natFloor_real_atTop.eventually hn]
      with x hx hfloor
    exact (realCountExponentRatio_le_floor S hx).trans_lt hfloor
  · apply (Filter.le_limsup_iff (realCountExponentRatio_isCobounded S)
      (realCountExponentRatio_isBounded S)).mpr
    intro b hb
    have hn : ∃ᶠ N : ℕ in atTop, b < countExponentRatio S N :=
      (Filter.le_limsup_iff (countExponentRatio_isCobounded S)
        (countExponentRatio_isBounded S)).mp le_rfl b hb
    rw [Filter.frequently_atTop] at hn ⊢
    intro X
    obtain ⟨N, hN, hratio⟩ := hn ⌈X⌉₊
    have hX : X ≤ (N : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hN)
    refine ⟨(N : ℝ), hX, ?_⟩
    simpa only [realCountExponentRatio, primeCountReal, Nat.floor_natCast, countExponentRatio]
      using hratio

/-- The precise `α_ε = 1` necessary condition on real scales. -/
theorem erdos_1057_implies_realSmoothShiftExponent_eq_one
    (hlimit : type_of% @Erdos1057.erdos_1057) (ε : ℝ) (hε : 0 < ε) :
    realSmoothShiftExponent ε = 1 := by
  rw [realSmoothShiftExponent, realCountExponent_limsup_eq_integer]
  exact erdos_1057_implies_smoothShiftExponent_eq_one hlimit ε hε

/-- Thus the paper's actual condition `α_ε < 1` refutes the formal conjecture. -/
theorem realSmoothShiftExponent_lt_one_refutes_spec (ε : ℝ) (hε : 0 < ε)
    (hα : realSmoothShiftExponent ε < 1) : ¬ (type_of% @Erdos1057.erdos_1057) := by
  intro hlimit
  have h := erdos_1057_implies_realSmoothShiftExponent_eq_one hlimit ε hε
  linarith

/-- If an upper logarithmic count exponent is below one, then the count has
an eventual fixed power upper bound (with exponent strictly below one). -/
theorem limsup_lt_one_implies_eventual_count_bound (S : Set ℕ)
    (hα : Filter.limsup (countExponentRatio S) atTop < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ᶠ N : ℕ in atTop,
      ((supportedPrimes S N).card : ℝ) ≤ (N : ℝ) ^ a := by
  let α : ℝ := Filter.limsup (countExponentRatio S) atTop
  let a : ℝ := max ((α + 1) / 2) (1 / 2)
  have ha0 : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_right _ _)
  have ha1 : a < 1 := by
    apply max_lt
    · dsimp [α] at *
      linarith
    · norm_num
  have hαa : α < a := by
    have hm : (α + 1) / 2 ≤ a := le_max_left _ _
    linarith
  refine ⟨a, ha0, ha1, ?_⟩
  have hratio : ∀ᶠ N : ℕ in atTop, countExponentRatio S N < a :=
    Filter.eventually_lt_of_limsup_lt hαa (countExponentRatio_isBounded S)
  filter_upwards [hratio, eventually_ge_atTop (2 : ℕ)] with N hratio hN
  have hNgt : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNpos : 0 < (N : ℝ) := by linarith
  have hlog : Real.log (1 + ((supportedPrimes S N).card : ℝ)) <
      a * Real.log (N : ℝ) := (div_lt_iff₀ (Real.log_pos hNgt)).mp hratio
  have hnumpos : 0 < 1 + ((supportedPrimes S N).card : ℝ) := by positivity
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log hnumpos] at hexp
  have hpow : Real.exp (a * Real.log (N : ℝ)) = (N : ℝ) ^ a := by
    rw [mul_comm, ← Real.rpow_def_of_pos hNpos]
  rw [hpow] at hexp
  linarith

/-- The paper's hypothesis `α_ε < 1` alone yields a fixed power saving for
all sufficiently large real `x`, not merely failure of the limiting statement. -/
theorem realSmoothShiftExponent_lt_one_implies_power_saving (ε : ℝ)
    (hε : 0 < ε) (hα : realSmoothShiftExponent ε < 1) :
    ∃ δ K : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
      Erdos1057.carmichaelCounting x ≤ K * x ^ (1 - δ) := by
  have hnat : Filter.limsup (countExponentRatio (smoothShifted ε)) atTop < 1 := by
    rw [← realCountExponent_limsup_eq_integer]
    exact hα
  obtain ⟨a, ha, ha1, hcount⟩ := limsup_lt_one_implies_eventual_count_bound _ hnat
  apply smoothShift_count_deficit_implies_power_saving ε a 1 hε ha ha1
  simpa only [one_mul] using hcount

/-- For `ε ≥ 1`, all primes are smooth-shifted, so this range cannot supply
the hypothesized scarcity. This is an unconditional sanity check. -/
theorem all_primes_smoothShifted_of_one_le (ε : ℝ) (hε : 1 ≤ ε) {p : ℕ} (hp : p.Prime) :
    p ∈ smoothShifted ε := by
  intro q hq hqd
  have hsubpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hqle : q ≤ p - 1 := Nat.le_of_dvd hsubpos hqd
  have hqR : (q : ℝ) ≤ p := by
    have : q ≤ p := hqle.trans (Nat.sub_le p 1)
    exact_mod_cast this
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hpow : (p : ℝ) ≤ (p : ℝ) ^ ε := by
    calc
      (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hpR hε
  exact hqR.trans hpow

/-- The conditional summability hypothesis is impossible for `ε ≥ 1` and
`s ≤ 1`; this uses Mathlib's divergence of the prime reciprocal series. -/
theorem smoothShift_series_diverges_of_one_le (ε s : ℝ) (hε : 1 ≤ ε) (hs : s ≤ 1) :
    ¬ Summable (supportedPrimeTerm (smoothShifted ε) s) := by
  classical
  have heq : supportedPrimeTerm (smoothShifted ε) s =
      (fun n : ℕ ↦ if n.Prime then (n : ℝ) ^ (-s) else 0) := by
    funext n
    by_cases hn : n.Prime
    · have h := all_primes_smoothShifted_of_one_le ε hε hn
      simp [supportedPrimeTerm, hn, h]
    · simp [supportedPrimeTerm, hn]
  intro hsum
  rw [heq, ← Nat.Primes.summable_iff_summable_ite] at hsum
  have h := Nat.Primes.summable_rpow.mp hsum
  linarith

/-- Unconditionally, the real-scale upper exponent is exactly 1 for the
trivial range `ε ≥ 1`. No small-ε scarcity hypothesis is asserted. -/
theorem realSmoothShiftExponent_eq_one_of_one_le (ε : ℝ) (hε : 1 ≤ ε) :
    realSmoothShiftExponent ε = 1 := by
  apply le_antisymm
  · change Filter.limsup (realCountExponentRatio (smoothShifted ε)) atTop ≤ 1
    rw [realCountExponent_limsup_eq_integer]
    exact countExponentRatio_limsup_le_one _
  · by_contra h
    have hα : realSmoothShiftExponent ε < 1 := lt_of_not_ge h
    have hnat : Filter.limsup (countExponentRatio (smoothShifted ε)) atTop < 1 := by
      rw [← realCountExponent_limsup_eq_integer]
      exact hα
    obtain ⟨a, ha, ha1, hcount⟩ := limsup_lt_one_implies_eventual_count_bound _ hnat
    let s : ℝ := (a + 1) / 2
    have hs0 : 0 < s := by dsimp [s]; linarith
    have has : a < s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hsum : Summable (supportedPrimeTerm (smoothShifted ε) s) :=
      supportedPrimeTerm_summable_of_eventual_count _ a s 1 ha hs0 has (by simpa using hcount)
    exact smoothShift_series_diverges_of_one_le ε s hε hs1 hsum

#print axioms smoothShift_series_diverges_of_one_le
#print axioms realSmoothShiftExponent_eq_one_of_one_le
#print axioms limsup_lt_one_implies_eventual_count_bound
#print axioms realSmoothShiftExponent_lt_one_implies_power_saving
#print axioms realCountExponent_limsup_eq_integer
#print axioms erdos_1057_implies_realSmoothShiftExponent_eq_one
#print axioms realSmoothShiftExponent_lt_one_refutes_spec
#print axioms countExponentRatio_limsup_le_one
#print axioms erdos_1057_implies_smoothShiftExponent_eq_one
#print axioms smoothShiftExponent_lt_one_refutes_spec
#print axioms sum_dyadic_blocks
#print axioms supportedPrimeTerm_summable_of_count
#print axioms supportedPrimeTerm_summable_of_eventual_count
#print axioms smoothShift_count_deficit_implies_power_saving
#print axioms smoothShift_count_deficit_refutes_spec
#print axioms erdos_1057_implies_smoothShift_favorable_scales

end Erdos1057SmoothCounts
