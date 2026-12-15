import Submission.Maynard.SixthEulerDensity

/-!
# Parity-refined density for recurring gap multiples

Every integer coprime to the 395-primorial is odd, so every difference
selected by the primorial-wheel greedy cover is even.  Retaining this parity
and rescaling the differences improves the density bound for strong Polignac
numbers divisible by `2q`.  These counts concern distinct recurring gap
values, not occurrences among prime indices.
-/

open Filter Finset Set Real
open scoped Topology

set_option maxRecDepth 32768

namespace Maynard.ParityPolignac

open Maynard.StrongPolignac Maynard.PolignacDensity Maynard.PolignacMultiples
open Maynard.SixthPolignac Maynard.SixthEulerDensity Maynard.GeneralPolignac
open Maynard.NaturalDifferenceDensity Maynard.CoprimeBlockCount
open Maynard.GreedyDifferenceCover GPY.SingularSubsets

/-- The even differences whose multiples by `q` are strong Polignac gaps. -/
def evenScaledSet (q : ℕ) : Set ℕ := {m | 2 ∣ m ∧ IsPolignac (q * m)}

/-- Coprimality to the primorial through 395 forces oddness. -/
theorem wheel_coprime_mod_two {n : ℕ} (h : densityWheel395.Coprime n) : n % 2 = 1 := by
  have h2 : 2 ∣ densityWheel395 := by
    change 2 ∣ primorial 395
    exact (show Nat.Prime 2 by norm_num).dvd_primorial_iff.mpr (by norm_num)
  have hn : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_contra hbad
  have hzero : n % 2 = 0 := by omega
  have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hzero
  exact (Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 2) h2 hd) h

/-- Finite greedy-cover count with the even-difference restriction retained. -/
theorem evenScaled_count_finite (q X : ℕ) (hq : 0 < q) :
    (X / densityWheel395) * densityWheel395.totient ≤
      394 * (countUpTo (evenScaledSet q) X + 1) := by
  classical
  let A := (Finset.Icc 0 X).filter (fun a => densityWheel395.Coprime a)
  have hA : ∀ x ∈ A, x ≤ X := by
    intro x hx
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
  have hpair : ∀ U : Finset ℕ, U ⊆ A → U.card = 395 →
      ∃ x ∈ U, ∃ y ∈ U, x < y ∧ y - x ∈ evenScaledSet q := by
    intro U hUA hcard
    have hcop (a : ℕ) (ha : a ∈ U) : densityWheel395.Coprime a :=
      (Finset.mem_filter.mp (hUA ha)).2
    obtain ⟨x, hx, y, hy, hxy, hp⟩ :=
      Maynard.GeneralPolignac.scaled_coprime_tuple_has_polignac
        strongTupleProperty q hq U hcard hcop
    have hxo := wheel_coprime_mod_two (hcop x hx)
    have hyo := wheel_coprime_mod_two (hcop y hy)
    have heven : 2 ∣ y - x := by
      apply Nat.dvd_of_mod_eq_zero
      omega
    exact ⟨x, hx, y, hy, hxy, heven, hp⟩
  have hcover := eligible_card_le_difference_count (evenScaledSet q) A X 395
    (by norm_num) hA hpair
  have hblocks := card_coprime_up_to_lower densityWheel395 X
  exact hblocks.trans (by simpa only [Nat.reduceSub] using hcover)

/-- Dividing the even differences by two is a bijection of the two finite
index sets. -/
theorem evenScaled_count_eq (q X : ℕ) :
    countUpTo (evenScaledSet q) (2 * X) = countUpTo (qScaledSet (2 * q)) X := by
  classical
  let D := (Finset.Icc 0 X).filter (fun m => m ∈ qScaledSet (2 * q))
  let E := (Finset.Icc 0 (2 * X)).filter (fun d => d ∈ evenScaledSet q)
  let f : ℕ → ℕ := fun m => 2 * m
  have hinj : Function.Injective f := by
    intro a b hab
    exact Nat.mul_left_cancel (by norm_num : 0 < 2) hab
  have himage : D.image f = E := by
    ext d
    constructor
    · intro hd
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
      change m ∈ (Finset.Icc 0 X).filter (fun m => m ∈ qScaledSet (2 * q)) at hm
      have hm' := Finset.mem_filter.mp hm
      have hmle := (Finset.mem_Icc.mp hm'.1).2
      have hp : IsPolignac (q * (2 * m)) := by
        have hmp : IsPolignac ((2 * q) * m) := hm'.2
        convert hmp using 1; ring
      change 2 * m ∈ (Finset.Icc 0 (2 * X)).filter (fun d => d ∈ evenScaledSet q)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.mul_le_mul_left 2 hmle⟩, ?_⟩
      exact ⟨dvd_mul_right 2 m, hp⟩
    · intro hd
      change d ∈ (Finset.Icc 0 (2 * X)).filter (fun d => d ∈ evenScaledSet q) at hd
      have hd' := Finset.mem_filter.mp hd
      have hd'' : 2 ∣ d ∧ IsPolignac (q * d) := hd'.2
      obtain ⟨m, rfl⟩ := hd''.1
      have hmle : m ≤ X := by have := (Finset.mem_Icc.mp hd'.1).2; omega
      have hp : IsPolignac ((2 * q) * m) := by
        convert hd''.2 using 1; ring
      have hm : m ∈ D := by
        change m ∈ (Finset.Icc 0 X).filter (fun m => m ∈ qScaledSet (2 * q))
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le m, hmle⟩, hp⟩
      exact Finset.mem_image.mpr ⟨m, hm, rfl⟩
  change E.card = D.card
  rw [← himage, Finset.card_image_of_injective D hinj]

/-- Exact finite lower count for indices whose `2q`-multiple is a strong
Polignac gap. -/
theorem doubleScaled_count_finite (q X : ℕ) (hq : 0 < q) :
    ((2 * X) / densityWheel395) * densityWheel395.totient ≤
      394 * (countUpTo (qScaledSet (2 * q)) X + 1) := by
  have h := evenScaled_count_finite q (2 * X) hq
  rw [evenScaled_count_eq] at h
  exact h

/-- The compressed even-difference indices have twice the primorial-wheel
coefficient, up to a fixed additive error. -/
theorem doubleScaled_count_linear (q X : ℕ) (hq : 0 < q) :
    (2 * densityCoefficient395) * (X : ℝ) -
        (1 + (densityWheel395.totient : ℝ) / 394) ≤
      (countUpTo (qScaledSet (2 * q)) X : ℝ) := by
  have hw : 0 < densityWheel395 := primorial_pos 395
  have hwr : (0 : ℝ) < densityWheel395 := by exact_mod_cast hw
  have hφ : (0 : ℝ) ≤ densityWheel395.totient := Nat.cast_nonneg _
  have hwX : 2 * X ≤ densityWheel395 * ((2 * X) / densityWheel395 + 1) := by
    have hmod := Nat.mod_lt (2 * X) hw
    have hdiv := Nat.mod_add_div (2 * X) densityWheel395
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hwXr : ((2 * X : ℕ) : ℝ) ≤ (densityWheel395 : ℝ) *
      (((2 * X) / densityWheel395 : ℕ) + 1) := by exact_mod_cast hwX
  have hdiv : ((2 * X : ℕ) : ℝ) / (densityWheel395 : ℝ) ≤
      ((2 * X) / densityWheel395 : ℕ) + 1 := by
    apply (div_le_iff₀ hwr).2
    calc
      _ ≤ (densityWheel395 : ℝ) * (((2 * X) / densityWheel395 : ℕ) + 1) := hwXr
      _ = _ := by ring
  have hprod := mul_le_mul_of_nonneg_right hdiv hφ
  have hfinite : (((2 * X) / densityWheel395 : ℕ) : ℝ) * densityWheel395.totient ≤
      394 * ((countUpTo (qScaledSet (2 * q)) X : ℝ) + 1) := by
    exact_mod_cast doubleScaled_count_finite q X hq
  have heq : (2 * densityCoefficient395) * (X : ℝ) =
      (((2 * X : ℕ) : ℝ) / (densityWheel395 : ℝ)) *
        (densityWheel395.totient : ℝ) / 394 := by
    dsimp [densityCoefficient395]
    push_cast
    field_simp
  rw [heq]
  linarith

/-- Distinct recurring gap values divisible by `2q` satisfy a linear lower
bound with the same leading coefficient previously obtained for `q`. -/
theorem doubleDivisible_count_linear (q X : ℕ) (hq : 0 < q) :
    (densityCoefficient395 / (q : ℝ)) * (X : ℝ) -
      (1 + (densityWheel395.totient : ℝ) / 394 + 2 * densityCoefficient395) ≤
      (divisibleCount (2 * q) X : ℝ) := by
  let Q := 2 * q
  have hQ : 0 < Q := by dsimp [Q]; omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqX : X ≤ Q * (X / Q + 1) := by
    have hmod := Nat.mod_lt X hQ
    have hdiv := Nat.mod_add_div X Q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hqXr : (X : ℝ) ≤ (Q : ℝ) * ((X / Q : ℕ) + 1) := by exact_mod_cast hqX
  have hfloor : (X : ℝ) / (Q : ℝ) ≤ (X / Q : ℕ) + 1 := by
    apply (div_le_iff₀ hQr).2
    rw [mul_comm]
    exact hqXr
  have hlin := doubleScaled_count_linear q (X / Q) hq
  have hcount : (countUpTo (qScaledSet Q) (X / Q) : ℝ) ≤ divisibleCount Q X := by
    exact_mod_cast qScaled_count_le_divisibleCount Q X hQ
  have hlin' : (2 * densityCoefficient395) * (X / Q : ℕ) -
      (1 + (densityWheel395.totient : ℝ) / 394) ≤ (divisibleCount Q X : ℝ) :=
    hlin.trans hcount
  have hd : 0 ≤ 2 * densityCoefficient395 :=
    mul_nonneg (by norm_num) densityCoefficient395_pos.le
  have htransfer := linear_transfer_algebra (2 * densityCoefficient395)
    (1 + (densityWheel395.totient : ℝ) / 394) (X : ℝ) ((X / Q : ℕ) : ℝ)
      (Q : ℝ) (divisibleCount Q X : ℝ) hd hfloor hlin'
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have heq : (2 * densityCoefficient395) / (Q : ℝ) = densityCoefficient395 / (q : ℝ) := by
    dsimp [Q]
    push_cast
    field_simp
  rw [heq] at htransfer
  exact htransfer

/-- For every fixed `q > 0`, the lower density of distinct recurring gaps
that are divisible by `2q` is at least `densityCoefficient395 / q`. -/
theorem doubleDivisible_positive_lower_density (q : ℕ) (hq : 0 < q)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      densityCoefficient395 / (q : ℝ) - ε ≤
        (divisibleCount (2 * q) X : ℝ) / (X : ℝ) := by
  let B : ℝ := 1 + (densityWheel395.totient : ℝ) / 394 + 2 * densityCoefficient395
  have hlim : Tendsto (fun X : ℕ => B / (X : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat B
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_lt_const hε] with X hX hsmall
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlin := doubleDivisible_count_linear q X hq
  change (densityCoefficient395 / (q : ℝ)) * (X : ℝ) - B ≤
    (divisibleCount (2 * q) X : ℝ) at hlin
  have hdiv := linear_ratio_algebra (densityCoefficient395 / (q : ℝ)) B (X : ℝ)
    (divisibleCount (2 * q) X : ℝ) hXpos hlin
  exact (sub_le_sub_left hsmall.le _).trans hdiv

/-- Explicit eventual lower density `1/(4223q)` for distinct recurring gap
values divisible by `2q`. -/
theorem doubleDivisible_positive_density_4223 (q : ℕ) (hq : 0 < q) :
    ∀ᶠ X : ℕ in atTop,
      (1 : ℝ) / (4223 * (q : ℝ)) ≤
        (divisibleCount (2 * q) X : ℝ) / (X : ℝ) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let ε : ℝ := (densityCoefficient395 - 1 / 4223) / (q : ℝ)
  have hε : 0 < ε := div_pos (sub_pos.mpr densityCoefficient395_gt_one_over_4223) hqr
  have heq : densityCoefficient395 / (q : ℝ) - ε = 1 / (4223 * (q : ℝ)) := by
    dsimp [ε]
    rw [sub_div]
    ring
  filter_upwards [doubleDivisible_positive_lower_density q hq ε hε] with X hX
  simpa only [heq] using hX

#print axioms wheel_coprime_mod_two
#print axioms evenScaled_count_finite
#print axioms evenScaled_count_eq
#print axioms doubleScaled_count_finite
#print axioms doubleScaled_count_linear
#print axioms doubleDivisible_count_linear
#print axioms doubleDivisible_positive_lower_density
#print axioms doubleDivisible_positive_density_4223

end Maynard.ParityPolignac
