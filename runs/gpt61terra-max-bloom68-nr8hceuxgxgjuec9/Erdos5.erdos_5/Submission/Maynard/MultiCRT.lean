import Submission.Maynard.MultiSieve
import Submission.Maynard.GeneralCRT
import Submission.GPY.ResidueCounts
import Submission.GPY.BVEndpoint

/-!
# CRT and progression classes for multidimensional Maynard weights

The coordinatewise divisor conditions may have overlapping, non-coprime
moduli.  Irrespective of solvability, they form at most one residue class
modulo their least common multiple.  This file establishes periodicity,
uniqueness, exact residue and reduced-prime progression decompositions,
and the elementary unweighted dyadic error.  No moment asymptotic or
Bombieri–Vinogradov conclusion is assumed here.
-/

open Finset
open scoped BigOperators

namespace Maynard.MultiCRT

open Maynard.MultiSieve Maynard.GeneralCRT GPY.Progressions GPY.DivisorExpansion

/-- Each coordinate modulus divides the common lcm period. -/
theorem coordLcm_dvd_common {k : ℕ} (d e : Fin k → ℕ) (i : Fin k) :
    coordLcm d e i ∣ commonModulus d e :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- Positive divisor vectors have positive common period. -/
theorem commonModulus_pos {k : ℕ} (d e : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) :
    0 < commonModulus d e := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro i hi
  exact (Nat.lcm_pos (hd i) (he i)).ne'

/-- The simultaneous divisor condition only depends on the common period. -/
theorem dividesShifts_mod_iff {k : ℕ} (h d e : Fin k → ℕ) (n : ℕ) :
    DividesShifts h (coordLcm d e) (n % commonModulus d e) ↔
      DividesShifts h (coordLcm d e) n := by
  unfold DividesShifts
  apply forall_congr'
  intro i
  have hm : n % commonModulus d e ≡ n [MOD coordLcm d e i] :=
    (Nat.mod_modEq n (commonModulus d e)).of_dvd (coordLcm_dvd_common d e i)
  exact (hm.add_right (h i)).dvd_iff (dvd_refl _)

/-- All solutions lie in the same congruence class, even with non-coprime
coordinate moduli.  Existence is not asserted. -/
theorem solutions_modEq {k : ℕ} (h d e : Fin k → ℕ) {a b : ℕ}
    (ha : DividesShifts h (coordLcm d e) a)
    (hb : DividesShifts h (coordLcm d e) b) :
    a ≡ b [MOD commonModulus d e] := by
  apply modEq_finset_lcm
  intro i hi
  have hai : a + h i ≡ 0 [MOD coordLcm d e i] :=
    Nat.modEq_zero_iff_dvd.mpr (ha i)
  have hbi : b + h i ≡ 0 [MOD coordLcm d e i] :=
    Nat.modEq_zero_iff_dvd.mpr (hb i)
  exact Nat.ModEq.add_right_cancel' (h i) (hai.trans hbi.symm)

/-- The simultaneous roots in the canonical range.  There can be no roots. -/
noncomputable def systemRoots {k : ℕ} (h d e : Fin k → ℕ) : Finset ℕ :=
  (Finset.range (commonModulus d e)).filter
    (fun a => DividesShifts h (coordLcm d e) a)

/-- There is at most one simultaneous root, without any coprimality hypothesis. -/
theorem systemRoots_card_le_one {k : ℕ} (h d e : Fin k → ℕ) :
    (systemRoots h d e).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hc := solutions_modEq h d e ha'.2 hb'.2
  change a % commonModulus d e = b % commonModulus d e at hc
  simpa [Nat.mod_eq_of_lt (Finset.mem_range.mp ha'.1),
    Nat.mod_eq_of_lt (Finset.mem_range.mp hb'.1)] using hc

/-- An actual solution reduces to the unique root, and conversely. -/
theorem mem_systemRoots_mod {k : ℕ} {h d e : Fin k → ℕ}
    (hq : 0 < commonModulus d e) (n : ℕ) :
    n % commonModulus d e ∈ systemRoots h d e ↔
      DividesShifts h (coordLcm d e) n := by
  simp only [systemRoots, Finset.mem_filter, Finset.mem_range,
    Nat.mod_lt _ hq, true_and, dividesShifts_mod_iff]

/-- A canonical nonnegative solution of the single congruence `q ∣ x+h`. -/
def shiftSolution (q h : ℕ) : ℕ := q - h % q

theorem shiftSolution_divides {q : ℕ} (h : ℕ) (hq : 0 < q) :
    q ∣ shiftSolution q h + h := by
  have hrem : h % q ≤ q := (Nat.mod_lt h hq).le
  have hsub := Nat.sub_add_cancel hrem
  have hdiv := Nat.mod_add_div h q
  refine ⟨h / q + 1, ?_⟩
  simp only [shiftSolution, Nat.mul_add, Nat.mul_one]
  omega

/-- The simultaneous divisor conditions are soluble exactly when all pairs
of shifts agree modulo the gcd of the corresponding coordinate moduli.
No pairwise-coprimality hypothesis is imposed. -/
theorem system_solvable_iff {k : ℕ} (h d e : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) :
    (∃ n : ℕ, DividesShifts h (coordLcm d e) n) ↔
      (∀ i j, h i ≡ h j [MOD Nat.gcd (coordLcm d e i) (coordLcm d e j)]) := by
  let q : Fin k → ℕ := coordLcm d e
  have hq (i : Fin k) : 0 < q i := Nat.lcm_pos (hd i) (he i)
  constructor
  · rintro ⟨n, hn⟩ i j
    have hdi : Nat.gcd (q i) (q j) ∣ n + h i :=
      (Nat.gcd_dvd_left (q i) (q j)).trans (hn i)
    have hdj : Nat.gcd (q i) (q j) ∣ n + h j :=
      (Nat.gcd_dvd_right (q i) (q j)).trans (hn j)
    have hmod : n + h i ≡ n + h j [MOD Nat.gcd (q i) (q j)] :=
      (Nat.modEq_zero_iff_dvd.mpr hdi).trans (Nat.modEq_zero_iff_dvd.mpr hdj).symm
    exact Nat.ModEq.add_left_cancel' n hmod
  · intro hc
    let r : Fin k → ℕ := fun i => shiftSolution (q i) (h i)
    have hr (i : Fin k) : q i ∣ r i + h i := shiftSolution_divides (h i) (hq i)
    have hcompat : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        ∀ j ∈ (Finset.univ : Finset (Fin k)),
          r i ≡ r j [MOD Nat.gcd (q i) (q j)] := by
      intro i hi j hj
      have hdi : Nat.gcd (q i) (q j) ∣ r i + h i :=
        (Nat.gcd_dvd_left (q i) (q j)).trans (hr i)
      have hdj : Nat.gcd (q i) (q j) ∣ r j + h j :=
        (Nat.gcd_dvd_right (q i) (q j)).trans (hr j)
      have hs : r i + h i ≡ r j + h j [MOD Nat.gcd (q i) (q j)] :=
        (Nat.modEq_zero_iff_dvd.mpr hdi).trans (Nat.modEq_zero_iff_dvd.mpr hdj).symm
      exact (hc i j).add_right_cancel hs
    obtain ⟨n, hn⟩ := exists_of_pairwise_compatible Finset.univ q r
      (fun i _ => (hq i).ne') hcompat
    refine ⟨n, ?_⟩
    intro i
    exact ((hn i (Finset.mem_univ i)).add_right (h i)).dvd_iff (dvd_refl (q i)) |>.mpr (hr i)

/-- The local root count is exactly one for compatible systems and exactly
zero otherwise. -/
theorem systemRoots_card_eq_one_iff {k : ℕ} (h d e : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i) :
    (systemRoots h d e).card = 1 ↔
      (∀ i j, h i ≡ h j [MOD Nat.gcd (coordLcm d e i) (coordLcm d e j)]) := by
  classical
  rw [← system_solvable_iff h d e hd he]
  constructor
  · intro hc
    have hne : (systemRoots h d e).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨n, hn⟩
    have hq := commonModulus_pos d e hd he
    have hmem : n % commonModulus d e ∈ systemRoots h d e :=
      (mem_systemRoots_mod hq n).mpr hn
    have hpos : 0 < (systemRoots h d e).card := Finset.card_pos.mpr ⟨_, hmem⟩
    have hle := systemRoots_card_le_one h d e
    omega

/-- Exact partition of a simultaneous divisor sum into residue classes. -/
theorem split_system_by_residues {k : ℕ} (h d e : Fin k → ℕ)
    (hq : 0 < commonModulus d e) (A : Finset ℕ) (v : ℕ → ℝ) :
    (∑ n ∈ A, if DividesShifts h (coordLcm d e) n then v n else 0) =
      ∑ a ∈ systemRoots h d e, ∑ n ∈ A,
        if n % commonModulus d e = a then v n else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hsingle : (∑ a ∈ systemRoots h d e,
      if n % commonModulus d e = a then v n else 0) =
      if n % commonModulus d e ∈ systemRoots h d e then v n else 0 := by
    simpa using (Finset.sum_ite_eq (systemRoots h d e)
      (n % commonModulus d e) (fun _ => v n))
  rw [hsingle]
  simp only [mem_systemRoots_mod hq]

/-- The canonical root count gives the unweighted local density, with an
absolute error at most two on `(X,2X]`, regardless of tuple size. -/
theorem dyadic_system_error {k : ℕ} (X : ℕ) (h d e : Fin k → ℕ)
    (hq : 0 < commonModulus d e) :
    |(∑ n ∈ Finset.Ioc X (2 * X),
        if DividesShifts h (coordLcm d e) n then (1 : ℝ) else 0) -
      ((systemRoots h d e).card : ℝ) * ((X : ℝ) / commonModulus d e)| ≤ 2 := by
  classical
  rw [split_system_by_residues h d e hq]
  have heach (a : ℕ) (ha : a ∈ systemRoots h d e) :
      |(∑ n ∈ Finset.Ioc X (2 * X),
        if n % commonModulus d e = a then (1 : ℝ) else 0) -
          (X : ℝ) / commonModulus d e| ≤ 2 := by
    have halt : a < commonModulus d e :=
      Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hc := GPY.ResidueCounts.dyadic_residue_error_le_two X (commonModulus d e) a hq halt
    have hcount : (((Finset.Ioc X (2 * X)).filter
        (fun n => n % commonModulus d e = a)).card : ℝ) =
        ∑ n ∈ Finset.Ioc X (2 * X),
          if n % commonModulus d e = a then (1 : ℝ) else 0 := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hcount] at hc
    exact hc
  have hmain : ((systemRoots h d e).card : ℝ) * ((X : ℝ) / commonModulus d e) =
      ∑ _a ∈ systemRoots h d e, (X : ℝ) / commonModulus d e := by simp
  rw [hmain, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ systemRoots h d e,
        |(∑ n ∈ Finset.Ioc X (2 * X),
          if n % commonModulus d e = a then (1 : ℝ) else 0) -
          (X : ℝ) / commonModulus d e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ systemRoots h d e, (2 : ℝ) := Finset.sum_le_sum heach
    _ ≤ 2 := by
      have hc : ((systemRoots h d e).card : ℝ) ≤ 1 := by
        exact_mod_cast systemRoots_card_le_one h d e
      simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith

#print axioms dividesShifts_mod_iff
#print axioms solutions_modEq
#print axioms systemRoots_card_le_one
#print axioms system_solvable_iff
#print axioms systemRoots_card_eq_one_iff
#print axioms split_system_by_residues
#print axioms dyadic_system_error

end Maynard.MultiCRT
