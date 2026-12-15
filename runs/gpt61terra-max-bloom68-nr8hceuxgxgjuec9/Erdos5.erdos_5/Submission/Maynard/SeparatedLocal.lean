import Submission.Maynard.SampledRemainders

/-!
# Exact local roots after separating fixed shifts

If the pre-sieve modulus contains every prime dividing a difference between
fixed distinct shifts, and the divisor products are coprime to that modulus,
then the simultaneous divisor system is soluble exactly when its coordinate
lcm moduli are pairwise coprime.  In a soluble system, the prime-coordinate
root is reduced exactly when both divisor entries at that coordinate equal
one.  These are exact finite CRT statements; the cross-coordinate coprimality
restriction has not been estimated or discarded.
-/

open Finset
open scoped BigOperators

namespace Maynard.SeparatedLocal

open Maynard.MultiSieve Maynard.MultiCRT Maynard.MultiProgressions
open Maynard.PresieveLocal Maynard.CoefficientSupport

/-- Every prime dividing a difference of distinct shifts occurs in `W`. -/
def SeparatesDifferences {k : ℕ} (h : Fin k → ℕ) (W : ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ p, p.Prime → p ∣ Nat.dist (h i) (h j) → p ∣ W

/-- The coordinate lcm moduli are pairwise coprime. -/
def PairwiseCoordinates {k : ℕ} (d e : Fin k → ℕ) : Prop :=
  ∀ i j, i ≠ j → Nat.Coprime (coordLcm d e i) (coordLcm d e j)


instance pairwiseCoordinatesDecidable {k : ℕ} (d e : Fin k → ℕ) :
    Decidable (PairwiseCoordinates d e) := by
  unfold PairwiseCoordinates
  infer_instance

/-- A common divisor of two translated values divides their shift distance. -/
theorem dvd_shift_distance {q n a b : ℕ} (ha : q ∣ n + a) (hb : q ∣ n + b) :
    q ∣ Nat.dist a b := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hb ha
  · rw [Nat.dist_eq_sub_of_le_right hba]
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub ha hb

/-- A common prime divisor of the pre-sieve modulus and an old common
modulus contradicts their coprimality. -/
theorem prime_not_dvd_common_of_dvd_W {k : ℕ} {W p : ℕ}
    (d e : Fin k → ℕ) (hp : p.Prime) (hpW : p ∣ W)
    (hcop : Nat.Coprime W (commonModulus d e)) : ¬ p ∣ commonModulus d e := by
  intro hpq
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpW hpq)

/-- A soluble system has pairwise coprime coordinate moduli once the
pre-sieve contains all prime shift collisions. -/
theorem pairwise_of_solution {k W : ℕ} (h d e : Fin k → ℕ)
    (hsep : SeparatesDifferences h W)
    (hcop : Nat.Coprime W (commonModulus d e)) {n : ℕ}
    (hn : DividesShifts h (coordLcm d e) n) : PairwiseCoordinates d e := by
  intro i j hij
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have hpi' : p ∣ n + h i := hpi.trans (hn i)
  have hpj' : p ∣ n + h j := hpj.trans (hn j)
  have hpW : p ∣ W := hsep i j hij p hp (dvd_shift_distance hpi' hpj')
  exact prime_not_dvd_common_of_dvd_W d e hp hpW hcop
    (hpi.trans (coordLcm_dvd_common d e i))

/-- Pairwise coprime coordinate moduli always give a soluble system. -/
theorem solution_of_pairwise {k : ℕ} (h d e : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hpair : PairwiseCoordinates d e) :
    ∃ n, DividesShifts h (coordLcm d e) n := by
  apply (system_solvable_iff h d e hd he).mpr
  intro i j
  by_cases hij : i = j
  · subst j
    exact Nat.ModEq.refl _
  · have hgcd : Nat.gcd (coordLcm d e i) (coordLcm d e j) = 1 :=
      Nat.coprime_iff_gcd_eq_one.mp (hpair i j hij)
    rw [hgcd]
    change h i % 1 = h j % 1
    simp only [Nat.mod_one]

/-- Under difference separation, simultaneous roots exist precisely for
pairwise coprime coordinate lcms. -/
theorem solution_iff_pairwise {k W : ℕ} (h d e : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hsep : SeparatesDifferences h W)
    (hcop : Nat.Coprime W (commonModulus d e)) :
    (∃ n, DividesShifts h (coordLcm d e) n) ↔ PairwiseCoordinates d e := by
  constructor
  · rintro ⟨n, hn⟩
    exact pairwise_of_solution h d e hsep hcop hn
  · exact solution_of_pairwise h d e hd he

/-- The root count is the indicator of the pairwise-coordinate restriction. -/
theorem systemRoots_card_eq_indicator {k W : ℕ} (h d e : Fin k → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (hsep : SeparatesDifferences h W)
    (hcop : Nat.Coprime W (commonModulus d e)) :
    (systemRoots h d e).card = if PairwiseCoordinates d e then 1 else 0 := by
  classical
  by_cases hp : PairwiseCoordinates d e
  · have hs := solution_of_pairwise h d e hd he hp
    have hne := (roots_nonempty_iff_solution h d e (commonModulus_pos d e hd he)).mpr hs
    have hpos := Finset.card_pos.mpr hne
    have hle := systemRoots_card_le_one h d e
    simp only [hp, if_true]
    omega
  · have hn : ¬ (systemRoots h d e).Nonempty := by
      intro hne
      have hs := (roots_nonempty_iff_solution h d e (commonModulus_pos d e hd he)).mp hne
      exact hp ((solution_iff_pairwise h d e hd he hsep hcop).mp hs)
    have hz : (systemRoots h d e).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    simp [hp, hz]

/-- Pairwise coordinate lcms turn the common lcm period into their product. -/
theorem commonModulus_eq_prod {k : ℕ} (d e : Fin k → ℕ)
    (hpair : PairwiseCoordinates d e) :
    commonModulus d e = ∏ i, coordLcm d e i := by
  change Finset.univ.lcm (coordLcm d e) = _
  apply Finset.lcm_eq_prod
  intro i hi j hj hij
  exact hpair i j hij

/-- The totient of a pairwise-coprime finite product is the product of its
totients. -/
theorem totient_prod_pairwise {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℕ)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (q i) (q j)) :
    (∏ i ∈ s, q i).totient = ∏ i ∈ s, (q i).totient := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (q i) (q j) := by
        intro i hi j hj hij
        exact hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have hc : Nat.Coprime (q a) (∏ i ∈ s, q i) := by
        apply Nat.Coprime.prod_right
        intro j hj
        exact hpair a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun h => ha (h ▸ hj))
      rw [Finset.prod_insert ha, Nat.totient_mul hc, ih hs, Finset.prod_insert ha]

/-- In a soluble separated system, the selected translated value is coprime
to every other coordinate modulus. -/
theorem selected_coprime_other {k W : ℕ} (h d e : Fin k → ℕ)
    (hsep : SeparatesDifferences h W)
    (hcop : Nat.Coprime W (commonModulus d e)) {n : ℕ}
    (hn : DividesShifts h (coordLcm d e) n) (i j : Fin k) (hij : i ≠ j) :
    Nat.Coprime (n + h i) (coordLcm d e j) := by
  apply Nat.coprime_of_dvd
  intro p hp hpi hpj
  have hpj' : p ∣ n + h j := hpj.trans (hn j)
  have hpW : p ∣ W := hsep i j hij p hp (dvd_shift_distance hpi hpj')
  exact prime_not_dvd_common_of_dvd_W d e hp hpW hcop
    (hpj.trans (coordLcm_dvd_common d e j))

/-- A soluble separated system has a reduced selected root exactly when the
selected coordinate modulus is one. -/
theorem selected_coprime_iff {k W : ℕ} (h d e : Fin k → ℕ)
    (hsep : SeparatesDifferences h W)
    (hcop : Nat.Coprime W (commonModulus d e)) {n : ℕ}
    (hn : DividesShifts h (coordLcm d e) n) (i : Fin k) :
    Nat.Coprime (n + h i) (commonModulus d e) ↔ coordLcm d e i = 1 := by
  constructor
  · intro hc
    exact Nat.eq_one_of_dvd_coprimes hc (hn i) (coordLcm_dvd_common d e i)
  · intro hi
    have hp := pairwise_of_solution h d e hsep hcop hn
    rw [commonModulus_eq_prod d e hp, Nat.coprime_prod_right_iff]
    intro j hj
    by_cases hij : i = j
    · subst j
      simp [hi]
    · exact selected_coprime_other h d e hsep hcop hn i j hij

/-- The selected coordinate lcm is one precisely when both divisors there
are one. -/
theorem coordLcm_eq_one_iff {k : ℕ} (d e : Fin k → ℕ) (i : Fin k) :
    coordLcm d e i = 1 ↔ d i = 1 ∧ e i = 1 := by
  exact Nat.lcm_eq_one_iff

/-- The reduced-root count is the indicator of pairwise coordinate moduli
and of `dᵢ = eᵢ = 1`. -/
theorem reducedSystemRoots_card_eq_indicator {k W : ℕ} (h d e : Fin k → ℕ)
    (i : Fin k) (hd : ∀ j, 0 < d j) (he : ∀ j, 0 < e j)
    (hsep : SeparatesDifferences h W)
    (hcop : Nat.Coprime W (commonModulus d e)) :
    (reducedSystemRoots h d e i).card =
      if PairwiseCoordinates d e ∧ d i = 1 ∧ e i = 1 then 1 else 0 := by
  classical
  have hq := commonModulus_pos d e hd he
  have hiff : (reducedSystemRoots h d e i).Nonempty ↔
      PairwiseCoordinates d e ∧ d i = 1 ∧ e i = 1 := by
    rw [reduced_roots_nonempty_iff_solution h d e i hq]
    constructor
    · rintro ⟨n, hn, hc⟩
      exact ⟨pairwise_of_solution h d e hsep hcop hn,
        (coordLcm_eq_one_iff d e i).mp ((selected_coprime_iff h d e hsep hcop hn i).mp hc)⟩
    · rintro ⟨hp, hdi, hei⟩
      obtain ⟨n, hn⟩ := solution_of_pairwise h d e hd he hp
      have hc := (selected_coprime_iff h d e hsep hcop hn i).mpr
        ((coordLcm_eq_one_iff d e i).mpr ⟨hdi, hei⟩)
      exact ⟨n, hn, hc⟩
  by_cases hp : PairwiseCoordinates d e ∧ d i = 1 ∧ e i = 1
  · have hn := hiff.mpr hp
    have hpos := Finset.card_pos.mpr hn
    have hle := reducedSystemRoots_card_le_one h d e i
    have hc : (reducedSystemRoots h d e i).card = 1 := by omega
    simp [hp, hc]
  · have hn : ¬ (reducedSystemRoots h d e i).Nonempty := fun hne => hp (hiff.mp hne)
    have hz : (reducedSystemRoots h d e i).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    simp [hp, hz]

/-- A primorial containing the range of a fixed injective tuple separates
all its shift differences. -/
theorem primorial_separates {k H : ℕ} (h : Fin k → ℕ) (hinj : Function.Injective h)
    (hbound : ∀ i, h i ≤ H) : SeparatesDifferences h (primorial H) := by
  intro i j hij p hp hpd
  have hne : h i ≠ h j := fun h => hij (hinj h)
  have hdistpos : 0 < Nat.dist (h i) (h j) := Nat.dist_pos_of_ne hne
  have hpdist : p ≤ Nat.dist (h i) (h j) := Nat.le_of_dvd hdistpos hpd
  have hdistH : Nat.dist (h i) (h j) ≤ H := by
    have hi := hbound i
    have hj := hbound j
    rcases le_total (h i) (h j) with hij' | hji'
    · rw [Nat.dist_eq_sub_of_le hij']
      omega
    · rw [Nat.dist_eq_sub_of_le_right hji']
      omega
  exact hp.dvd_primorial_iff.mpr (hpdist.trans hdistH)

#print axioms dvd_shift_distance
#print axioms pairwise_of_solution
#print axioms solution_iff_pairwise
#print axioms systemRoots_card_eq_indicator
#print axioms commonModulus_eq_prod
#print axioms totient_prod_pairwise
#print axioms selected_coprime_iff
#print axioms reducedSystemRoots_card_eq_indicator
#print axioms primorial_separates

end Maynard.SeparatedLocal
