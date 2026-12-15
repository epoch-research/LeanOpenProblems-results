import Submission.Maynard.PresieveBV

/-!
# Exact local factors for a coprime pre-sieve

The auxiliary-coordinate encoding has common modulus `lcm(W,q)`, where
`q` is the original simultaneous divisor modulus.  If `W` is coprime to
all retained divisor products, CRT identifies the root counts before and
after imposing the pre-sieving congruence.  In a reduced pre-sieve class,
the mass and prime-log local main terms acquire the familiar factors
`1/W` and `1/φ(W)` respectively.

These are exact finite identities; no asymptotic evaluation of the
remaining quadratic forms is asserted.
-/

open Finset Filter
open scoped BigOperators

namespace Maynard.PresieveLocal

open Maynard.MultiSieve Maynard.MultiCRT Maynard.MultiProgressions
open Maynard.Presieve

/-- The extended common period is exactly `lcm(W,q)`. -/
theorem commonModulus_extend {k : ℕ} (W : ℕ) (d e : Fin k → ℕ) :
    commonModulus (extendVector W d) (extendVector W e) =
      Nat.lcm W (commonModulus d e) := by
  apply Nat.dvd_antisymm
  · change (Finset.univ.lcm (coordLcm (extendVector W d) (extendVector W e))) ∣
      Nat.lcm W (commonModulus d e)
    apply Finset.lcm_dvd
    intro i hi
    change coordLcm (extendVector W d) (extendVector W e) i ∣
      Nat.lcm W (commonModulus d e)
    induction i using Fin.cases with
    | zero =>
        simpa [coordLcm, extendVector] using
          (Nat.dvd_lcm_left W (commonModulus d e))
    | succ j =>
        have hq := coordLcm_dvd_common d e j
        have h := hq.trans (Nat.dvd_lcm_right W (commonModulus d e))
        simpa [coordLcm, extendVector] using h
  · apply Nat.lcm_dvd
    · have h := coordLcm_dvd_common (extendVector W d) (extendVector W e) (0 : Fin (k + 1))
      simpa [coordLcm, extendVector] using h
    · change (Finset.univ.lcm (coordLcm d e)) ∣
        commonModulus (extendVector W d) (extendVector W e)
      apply Finset.lcm_dvd
      intro j hj
      change coordLcm d e j ∣ commonModulus (extendVector W d) (extendVector W e)
      have h := coordLcm_dvd_common (extendVector W d) (extendVector W e) j.succ
      simpa [coordLcm, extendVector] using h

/-- The extended lcm-divisor system is exactly the original system plus
one pre-sieving congruence. -/
theorem extend_system_iff {k : ℕ} {W : ℕ} (hW : 0 < W) (v : ℕ)
    (h d e : Fin k → ℕ) (n : ℕ) :
    DividesShifts (extendShifts W v h)
        (coordLcm (extendVector W d) (extendVector W e)) n ↔
      n ≡ v [MOD W] ∧ DividesShifts h (coordLcm d e) n := by
  simp only [DividesShifts, Fin.forall_fin_succ, coordLcm, extendShifts, extendVector,
    Fin.cons_zero, Fin.cons_succ, Nat.lcm_self, divides_shiftSolution_iff hW]

/-- Coprimality to both vector products implies coprimality to their common
lcm period. -/
theorem coprime_commonModulus {k : ℕ} (W : ℕ) (d e : Fin k → ℕ)
    (hd : Nat.Coprime W (∏ i, d i)) (he : Nat.Coprime W (∏ i, e i)) :
    Nat.Coprime W (commonModulus d e) :=
  Nat.Coprime.of_dvd_right (commonModulus_dvd_product d e) (hd.mul_right he)

/-- Two finite sets of cardinality at most one have equal cardinality when
they are nonempty under exactly the same conditions. -/
theorem card_eq_of_le_one_of_nonempty_iff {α β : Type*} (A : Finset α) (B : Finset β)
    (hA : A.card ≤ 1) (hB : B.card ≤ 1) (h : A.Nonempty ↔ B.Nonempty) :
    A.card = B.card := by
  by_cases ha : A.Nonempty
  · have hb := h.mp ha
    have hpa := Finset.card_pos.mpr ha
    have hpb := Finset.card_pos.mpr hb
    omega
  · have hb : ¬ B.Nonempty := fun hb => ha (h.mpr hb)
    have hza : A.card = 0 := by
      by_contra hn
      exact ha (Finset.card_pos.mp (Nat.pos_of_ne_zero hn))
    have hzb : B.card = 0 := by
      by_contra hn
      exact hb (Finset.card_pos.mp (Nat.pos_of_ne_zero hn))
    omega

/-- Roots exist iff the original divisor system is soluble. -/
theorem roots_nonempty_iff_solution {k : ℕ} (h d e : Fin k → ℕ)
    (hq : 0 < commonModulus d e) :
    (systemRoots h d e).Nonempty ↔ ∃ n, DividesShifts h (coordLcm d e) n := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (Finset.mem_filter.mp hn).2⟩
  · rintro ⟨n, hn⟩
    exact ⟨n % commonModulus d e, (mem_systemRoots_mod hq n).mpr hn⟩

/-- Reduced roots exist iff the divisor system has a solution in a reduced
class for the selected prime shift. -/
theorem reduced_roots_nonempty_iff_solution {k : ℕ} (h d e : Fin k → ℕ)
    (i : Fin k) (hq : 0 < commonModulus d e) :
    (reducedSystemRoots h d e i).Nonempty ↔
      ∃ n, DividesShifts h (coordLcm d e) n ∧ Nat.Coprime (n + h i) (commonModulus d e) := by
  constructor
  · rintro ⟨n, hn⟩
    have hn' := Finset.mem_filter.mp hn
    exact ⟨n, (Finset.mem_filter.mp hn'.1).2, hn'.2⟩
  · rintro ⟨n, hn, hc⟩
    refine ⟨n % commonModulus d e, Finset.mem_filter.mpr ⟨(mem_systemRoots_mod hq n).mpr hn, ?_⟩⟩
    have hm : n % commonModulus d e + h i ≡ n + h i [MOD commonModulus d e] :=
      (Nat.mod_modEq n (commonModulus d e)).add_right (h i)
    apply Nat.coprime_iff_gcd_eq_one.mpr
    rw [hm.gcd_eq]
    exact hc.gcd_eq_one

/-- CRT can impose the pre-sieve class on any solution of the old system
when its modulus is coprime to `W`. -/
theorem extend_solution_of_solution {k : ℕ} {W : ℕ} (hW : 0 < W) (v : ℕ)
    (h d e : Fin k → ℕ) (hcop : Nat.Coprime W (commonModulus d e))
    {n₀ : ℕ} (hn₀ : DividesShifts h (coordLcm d e) n₀) :
    ∃ n, n ≡ v [MOD W] ∧ n ≡ n₀ [MOD commonModulus d e] ∧
      DividesShifts (extendShifts W v h)
        (coordLcm (extendVector W d) (extendVector W e)) n := by
  obtain ⟨n, hnW, hnq⟩ := Nat.chineseRemainder hcop v n₀
  refine ⟨n, hnW, hnq, (extend_system_iff hW v h d e n).mpr ⟨hnW, ?_⟩⟩
  intro i
  have hm := (hnq.of_dvd (coordLcm_dvd_common d e i)).add_right (h i)
  exact (hm.dvd_iff (dvd_refl _)).mpr (hn₀ i)

/-- The non-reduced root counts are unchanged by imposing a coprime
pre-sieve congruence. -/
theorem extended_roots_card {k : ℕ} {W : ℕ} (hW : 0 < W) (v : ℕ)
    (h d e : Fin k → ℕ) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hcop : Nat.Coprime W (commonModulus d e)) :
    (systemRoots (extendShifts W v h) (extendVector W d) (extendVector W e)).card =
      (systemRoots h d e).card := by
  have hq := commonModulus_pos d e hd he
  have hq' : 0 < commonModulus (extendVector W d) (extendVector W e) := by
    rw [commonModulus_extend]
    exact Nat.lcm_pos hW hq
  apply card_eq_of_le_one_of_nonempty_iff _ _
    (systemRoots_card_le_one _ _ _) (systemRoots_card_le_one _ _ _)
  rw [roots_nonempty_iff_solution _ _ _ hq', roots_nonempty_iff_solution _ _ _ hq]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, ((extend_system_iff hW v h d e n).mp hn).2⟩
  · rintro ⟨n, hn⟩
    obtain ⟨m, _, _, hm⟩ := extend_solution_of_solution hW v h d e hcop hn
    exact ⟨m, hm⟩


/-- Coprimality to a modulus depends only on the residue class. -/
theorem coprime_congr {q a b : ℕ} (h : a ≡ b [MOD q]) :
    Nat.Coprime a q ↔ Nat.Coprime b q := by
  simp only [Nat.coprime_iff_gcd_eq_one, h.gcd_eq]

/-- In a reduced pre-sieve class, the reduced root count is also unchanged. -/
theorem extended_reduced_roots_card {k : ℕ} {W : ℕ} (hW : 0 < W) (v : ℕ)
    (h d e : Fin k → ℕ) (i : Fin k) (hd : ∀ j, 0 < d j) (he : ∀ j, 0 < e j)
    (hcop : Nat.Coprime W (commonModulus d e)) (hred : Nat.Coprime (v + h i) W) :
    (reducedSystemRoots (extendShifts W v h) (extendVector W d)
      (extendVector W e) i.succ).card = (reducedSystemRoots h d e i).card := by
  have hq := commonModulus_pos d e hd he
  have hq' : 0 < commonModulus (extendVector W d) (extendVector W e) := by
    rw [commonModulus_extend]
    exact Nat.lcm_pos hW hq
  apply card_eq_of_le_one_of_nonempty_iff _ _
    (reducedSystemRoots_card_le_one _ _ _ _) (reducedSystemRoots_card_le_one _ _ _ _)
  rw [reduced_roots_nonempty_iff_solution _ _ _ _ hq',
    reduced_roots_nonempty_iff_solution _ _ _ _ hq]
  constructor
  · rintro ⟨n, hn, hc⟩
    have hn' := ((extend_system_iff hW v h d e n).mp hn).2
    simp only [extendShifts, Fin.cons_succ, commonModulus_extend, hcop.lcm_eq_mul] at hc
    have hcq : Nat.Coprime (n + h i) (commonModulus d e) :=
      Nat.Coprime.of_dvd_right (Nat.dvd_mul_left (commonModulus d e) W) hc
    exact ⟨n, hn', hcq⟩
  · rintro ⟨n₀, hn₀, hc₀⟩
    obtain ⟨n, hnW, hnq, hn⟩ := extend_solution_of_solution hW v h d e hcop hn₀
    have hcW : Nat.Coprime (n + h i) W :=
      (coprime_congr (hnW.add_right (h i))).2 hred
    have hcq : Nat.Coprime (n + h i) (commonModulus d e) :=
      (coprime_congr (hnq.add_right (h i))).2 hc₀
    refine ⟨n, hn, ?_⟩
    simpa only [extendShifts, Fin.cons_succ, commonModulus_extend, hcop.lcm_eq_mul] using
      hcW.mul_right hcq

/-- The extended local mass is the old local mass multiplied by `1/W`. -/
theorem massLocal_extend {k : ℕ} {W : ℕ} (hW : 0 < W) (X v : ℕ)
    (h d e : Fin k → ℕ) (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hcop : Nat.Coprime W (commonModulus d e)) :
    massLocal X (extendShifts W v h) (extendVector W d) (extendVector W e) =
      (1 / (W : ℝ)) * massLocal X h d e := by
  unfold massLocal
  rw [extended_roots_card hW v h d e hd he hcop, commonModulus_extend, hcop.lcm_eq_mul]
  simp only [Nat.cast_mul, one_div, div_eq_mul_inv, mul_inv]
  ring

/-- In a reduced pre-sieve class, the extended prime-log local main term is
the old one multiplied by `1/φ(W)`. -/
theorem primeLocal_extend {k : ℕ} {W : ℕ} (hW : 0 < W) (X v : ℕ)
    (h d e : Fin k → ℕ) (i : Fin k) (hd : ∀ j, 0 < d j) (he : ∀ j, 0 < e j)
    (hcop : Nat.Coprime W (commonModulus d e)) (hred : Nat.Coprime (v + h i) W) :
    primeLocal X (extendShifts W v h) (extendVector W d) (extendVector W e) i.succ =
      (1 / (W.totient : ℝ)) * primeLocal X h d e i := by
  unfold primeLocal
  rw [extended_reduced_roots_card hW v h d e i hd he hcop hred,
    commonModulus_extend, hcop.lcm_eq_mul, Nat.totient_mul hcop]
  simp only [Nat.cast_mul, one_div, div_eq_mul_inv, mul_inv]
  ring


/-- Exact pre-sieved mass quadratic form: the old local form divided by
`W`, for arbitrary coefficients with support coprime to `W`. -/
theorem preMassMain_eq {k : ℕ} {W : ℕ} (hW : 0 < W) (X v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hcop : ∀ d ∈ D, Nat.Coprime W (∏ j, d j)) :
    preMassMain X W v D coeff h = (1 / (W : ℝ)) * massMain X D coeff h := by
  classical
  unfold preMassMain massMain extendSupport
  rw [Finset.sum_image (extendVector_injective W).injOn]
  simp_rw [Finset.sum_image (extendVector_injective W).injOn]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  have hcoeff (a : Fin k → ℕ) : extendCoeff coeff (extendVector W a) = coeff a := by
    simp [extendCoeff, extendVector]
  simp only [hcoeff]
  rw [massLocal_extend hW X v h d e (hpos d hd) (hpos e he)
    (coprime_commonModulus W d e (hcop d hd) (hcop e he))]
  ring

/-- Exact pre-sieved reduced prime quadratic form: the old prime local form
divided by `φ(W)`. -/
theorem prePrimeMain_eq {k : ℕ} {W : ℕ} (hW : 0 < W) (X v : ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) (i : Fin k)
    (hpos : ∀ d ∈ D, ∀ j, 0 < d j)
    (hcop : ∀ d ∈ D, Nat.Coprime W (∏ j, d j))
    (hred : Nat.Coprime (v + h i) W) :
    prePrimeMain X W v D coeff h i = (1 / (W.totient : ℝ)) * primeMain X D coeff h i := by
  classical
  unfold prePrimeMain primeMain extendSupport
  rw [Finset.sum_image (extendVector_injective W).injOn]
  simp_rw [Finset.sum_image (extendVector_injective W).injOn]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  have hcoeff (a : Fin k → ℕ) : extendCoeff coeff (extendVector W a) = coeff a := by
    simp [extendCoeff, extendVector]
  simp only [hcoeff]
  rw [primeLocal_extend hW X v h d e i (hpos d hd) (hpos e he)
    (coprime_commonModulus W d e (hcop d hd) (hcop e he)) hred]
  ring

#print axioms commonModulus_extend
#print axioms extend_system_iff
#print axioms coprime_commonModulus
#print axioms reduced_roots_nonempty_iff_solution
#print axioms extended_roots_card
#print axioms extended_reduced_roots_card
#print axioms massLocal_extend
#print axioms primeLocal_extend
#print axioms preMassMain_eq
#print axioms prePrimeMain_eq

end Maynard.PresieveLocal
