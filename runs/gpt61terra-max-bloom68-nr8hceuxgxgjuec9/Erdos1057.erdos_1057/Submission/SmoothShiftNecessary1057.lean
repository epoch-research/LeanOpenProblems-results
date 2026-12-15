import Submission.UpperIndep1057
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Prime-factor mass and the Carmichael counting problem

All statements in this file are independent of the admitted propositions in
`Submission.Spec`. The finite estimates are stated for arbitrary sets of
primes; the shifted-prime specialization appears later.
-/

open Nat Real Filter Set Finset
open scoped Topology BigOperators Asymptotics

namespace Erdos1057SmoothNecessary

/-- The part of `n` supported on a set `S`, retaining each prime only once. -/
noncomputable def supportedPart (S : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ∏ p ∈ n.primeFactors.filter (· ∈ S), p

/-- The complementary squarefree part. -/
noncomputable def outsidePart (S : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ∏ p ∈ n.primeFactors.filter (· ∉ S), p

/-- The finite prime set available to an integer at most `N`. -/
noncomputable def supportedPrimes (S : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesBelow (N + 1)).filter (· ∈ S)

/-- Squarefree positive integers at most `N` with supported part at least `Y`. -/
noncomputable def heavySupported (S : Set ℕ) (N : ℕ) (Y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter
    (fun n ↦ n ≠ 0 ∧ Squarefree n ∧ Y ≤ (supportedPart S n : ℝ))

theorem supportedPart_pos (S : Set ℕ) (n : ℕ) : 0 < supportedPart S n := by
  classical
  unfold supportedPart
  exact Finset.prod_pos fun p hp ↦ Nat.Prime.pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1

theorem outsidePart_pos (S : Set ℕ) (n : ℕ) : 0 < outsidePart S n := by
  classical
  unfold outsidePart
  exact Finset.prod_pos fun p hp ↦ Nat.Prime.pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1

theorem supported_mul_outside (S : Set ℕ) {n : ℕ} (hn : Squarefree n) :
    supportedPart S n * outsidePart S n = n := by
  classical
  rw [supportedPart, outsidePart, Finset.prod_filter_mul_prod_filter_not,
    Nat.prod_primeFactors_of_squarefree hn]

theorem supportedPart_dvd (S : Set ℕ) {n : ℕ} (hn : Squarefree n) :
    supportedPart S n ∣ n := by
  conv_rhs => rw [← supported_mul_outside S hn]
  exact dvd_mul_right _ _

theorem supported_factors_subset (S : Set ℕ) {n N : ℕ} (hn : n ≠ 0) (hnN : n ≤ N) :
    (by classical exact n.primeFactors.filter (· ∈ S)) ⊆ supportedPrimes S N := by
  classical
  intro p hp
  obtain ⟨hp, hpS⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  have hpN : p ≤ N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn).trans hnN
  simp only [supportedPrimes, Finset.mem_filter, Nat.mem_primesBelow]
  exact ⟨⟨by omega, hpp⟩, hpS⟩

/-- Rankin's reciprocal inequality in the form needed for large divisors. -/
theorem reciprocal_le_rankin {Y m s : ℝ} (hY : 1 ≤ Y) (hYm : Y ≤ m)
    (hs : s ≤ 1) : 1 / m ≤ Y ^ (-(1 - s)) * m ^ (-s) := by
  have hYpos : 0 < Y := by linarith
  have hmpos : 0 < m := by linarith
  have hexp : 0 ≤ 1 - s := by linarith
  have hpow : Y ^ (1 - s) ≤ m ^ (1 - s) := Real.rpow_le_rpow hYpos.le hYm hexp
  have hpowY : 0 < Y ^ (1 - s) := Real.rpow_pos_of_pos hYpos _
  have hpowm : 0 < m ^ (1 - s) := Real.rpow_pos_of_pos hmpos _
  have hinv : (m ^ (1 - s))⁻¹ ≤ (Y ^ (1 - s))⁻¹ :=
    (inv_le_inv₀ hpowm hpowY).mpr hpow
  have hms : 0 ≤ m ^ (-s) := Real.rpow_nonneg hmpos.le _
  have hmul := mul_le_mul_of_nonneg_right hinv hms
  have hid : (m ^ (1 - s))⁻¹ * m ^ (-s) = 1 / m := by
    rw [← Real.rpow_neg hmpos.le, ← Real.rpow_add hmpos]
    have heq : -(1 - s) + -s = -1 := by ring
    rw [heq, Real.rpow_neg hmpos.le, Real.rpow_one]
    ring
  rw [hid, ← Real.rpow_neg hYpos.le] at hmul
  exact hmul

/-- Finite Rankin estimate for large supported divisors. It applies to *all*
positive squarefree integers, not only Carmichael numbers. -/
theorem heavySupported_card_le (S : Set ℕ) (N : ℕ) (Y s : ℝ)
    (hY : 1 ≤ Y) (hs : s ≤ 1) :
    ((heavySupported S N Y).card : ℝ) ≤
      (N : ℝ) * Y ^ (-(1 - s)) *
        ∏ p ∈ supportedPrimes S N, (1 + (p : ℝ) ^ (-s)) := by
  classical
  let P := supportedPrimes S N
  let F : Finset (Finset ℕ) := P.powerset.filter (fun t ↦ Y ≤ ((∏ p ∈ t, p : ℕ) : ℝ))
  let M : Finset ℕ → Finset ℕ := fun t ↦
    (Finset.range (N + 1)).filter (fun n ↦ n ≠ 0 ∧ (∏ p ∈ t, p) ∣ n)
  have hsub : heavySupported S N Y ⊆ F.biUnion M := by
    intro n hn
    have hn' : n ≤ N ∧ n ≠ 0 ∧ Squarefree n ∧ Y ≤ (supportedPart S n : ℝ) := by
      simpa [heavySupported, Nat.lt_succ_iff] using hn
    let t : Finset ℕ := n.primeFactors.filter (· ∈ S)
    have htP : t ⊆ P := supported_factors_subset S hn'.2.1 hn'.1
    have hF : t ∈ F := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨htP, hn'.2.2.2⟩
    have hm : n ∈ M t := by
      simp only [M, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨hn'.1, hn'.2.1, supportedPart_dvd S hn'.2.2.1⟩
    exact Finset.mem_biUnion.mpr ⟨t, hF, hm⟩
  have hcard : (heavySupported S N Y).card ≤ ∑ t ∈ F, N / (∏ p ∈ t, p) := by
    calc
      (heavySupported S N Y).card ≤ (F.biUnion M).card := Finset.card_le_card hsub
      _ ≤ ∑ t ∈ F, (M t).card := Finset.card_biUnion_le
      _ = ∑ t ∈ F, N / (∏ p ∈ t, p) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact Nat.card_multiples' N _
  have hreal : ((heavySupported S N Y).card : ℝ) ≤
      ∑ t ∈ F, ((N / (∏ p ∈ t, p) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  calc
    ((heavySupported S N Y).card : ℝ) ≤
        ∑ t ∈ F, ((N / (∏ p ∈ t, p) : ℕ) : ℝ) := hreal
    _ ≤ ∑ t ∈ F, (N : ℝ) * (Y ^ (-(1 - s)) *
        ∏ p ∈ t, (p : ℝ) ^ (-s)) := by
      apply Finset.sum_le_sum
      intro t ht
      have htp : t ⊆ P := (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)
      have hp : ∀ p ∈ t, 0 < (p : ℝ) := by
        intro p hp
        have hp' : p ∈ supportedPrimes S N := htp hp
        have hprime : p.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hp').1).2
        exact_mod_cast hprime.pos
      have hprod : (0 : ℝ) < ∏ p ∈ t, (p : ℝ) := Finset.prod_pos hp
      have hYprod : Y ≤ ∏ p ∈ t, (p : ℝ) := by
        have h := (Finset.mem_filter.mp ht).2
        simpa only [Nat.cast_prod] using h
      calc
        ((N / (∏ p ∈ t, p) : ℕ) : ℝ) ≤
            (N : ℝ) / (∏ p ∈ t, (p : ℝ)) := by
          simpa only [Nat.cast_prod] using (Nat.cast_div_le (m := N) (n := ∏ p ∈ t, p))
        _ = (N : ℝ) * (1 / (∏ p ∈ t, (p : ℝ))) := by ring
        _ ≤ (N : ℝ) * (Y ^ (-(1 - s)) * (∏ p ∈ t, (p : ℝ)) ^ (-s)) :=
          mul_le_mul_of_nonneg_left (reciprocal_le_rankin hY hYprod hs) (Nat.cast_nonneg N)
        _ = (N : ℝ) * (Y ^ (-(1 - s)) * ∏ p ∈ t, (p : ℝ) ^ (-s)) := by
          rw [Real.finsetProd_rpow t (fun p ↦ (p : ℝ)) (fun p hp ↦ Nat.cast_nonneg p) (-s)]
    _ = (N : ℝ) * Y ^ (-(1 - s)) *
        ∑ t ∈ F, ∏ p ∈ t, (p : ℝ) ^ (-s) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      ring
    _ ≤ (N : ℝ) * Y ^ (-(1 - s)) *
        ∑ t ∈ P.powerset, ∏ p ∈ t, (p : ℝ) ^ (-s) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _))
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro t ht hnot
      exact Finset.prod_nonneg fun p hp ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ = (N : ℝ) * Y ^ (-(1 - s)) *
        ∏ p ∈ supportedPrimes S N, (1 + (p : ℝ) ^ (-s)) := by
      rw [Finset.prod_one_add]

/-- The prime Dirichlet-series term for an arbitrary support. -/
noncomputable def supportedPrimeTerm (S : Set ℕ) (s : ℝ) (p : ℕ) : ℝ := by
  classical
  exact if p.Prime ∧ p ∈ S then (p : ℝ) ^ (-s) else 0

theorem supportedPrimeTerm_nonneg (S : Set ℕ) (s : ℝ) (p : ℕ) :
    0 ≤ supportedPrimeTerm S s p := by
  classical
  unfold supportedPrimeTerm
  split_ifs <;> positivity

/-- Summability of the prime Dirichlet series gives a uniform finite Euler-product bound. -/
theorem supported_euler_le (S : Set ℕ) (s : ℝ)
    (hsum : Summable (supportedPrimeTerm S s)) (N : ℕ) :
    (∏ p ∈ supportedPrimes S N, (1 + (p : ℝ) ^ (-s))) ≤
      Real.exp (∑' p, supportedPrimeTerm S s p) := by
  classical
  have hsum' : (∑ p ∈ supportedPrimes S N, (p : ℝ) ^ (-s)) ≤
      ∑' p, supportedPrimeTerm S s p := by
    calc
      _ = ∑ p ∈ supportedPrimes S N, supportedPrimeTerm S s p := by
        apply Finset.sum_congr rfl
        intro p hp
        have hp' : p.Prime ∧ p ∈ S := by
          have h := Finset.mem_filter.mp hp
          exact ⟨(Nat.mem_primesBelow.mp h.1).2, h.2⟩
        simp [supportedPrimeTerm, hp']
      _ ≤ ∑' p, supportedPrimeTerm S s p :=
        Summable.sum_le_tsum _ (fun p hp ↦ supportedPrimeTerm_nonneg S s p) hsum
  exact (Real.prod_one_add_le_exp_sum _ (fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _)).trans
    (Real.exp_le_exp.mpr hsum')

/-- A summable set of primes cannot occupy a large prime-factor mass in many squarefree integers. -/
theorem heavySupported_card_le_of_summable (S : Set ℕ) (N : ℕ) (Y s : ℝ)
    (hY : 1 ≤ Y) (hs : s ≤ 1) (hsum : Summable (supportedPrimeTerm S s)) :
    ((heavySupported S N Y).card : ℝ) ≤
      (N : ℝ) * Y ^ (-(1 - s)) * Real.exp (∑' p, supportedPrimeTerm S s p) := by
  exact (heavySupported_card_le S N Y s hY hs).trans <|
    mul_le_mul_of_nonneg_left (supported_euler_le S s hsum N)
      (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _))

/-- Carmichael numbers up to `N` whose outside prime factors have product at least `Z`. -/
noncomputable def roughMass (S : Set ℕ) (N : ℕ) (Z : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter
    (fun n ↦ IsCarmichael n ∧ Z ≤ (outsidePart S n : ℝ))

/-- A finitary split of `C(N)`: small numbers, large outside part, and large supported part.
The three thresholds need only satisfy `Y * Z ≤ A`; no asymptotic estimates are hidden. -/
theorem counting_le_split (S : Set ℕ) (N : ℕ) (A Y Z s : ℝ)
    (hY : 1 ≤ Y) (_hZ : 0 < Z) (hYZ : Y * Z ≤ A) (hs : s ≤ 1) :
    Erdos1057.carmichaelCounting (N : ℝ) ≤
      (⌈A⌉₊ : ℝ) + ((roughMass S N Z).card : ℝ) +
        (N : ℝ) * Y ^ (-(1 - s)) *
          ∏ p ∈ supportedPrimes S N, (1 + (p : ℝ) ^ (-s)) := by
  classical
  let C : Finset ℕ := (Finset.range (N + 1)).filter IsCarmichael
  let L := Finset.range ⌈A⌉₊
  let R := roughMass S N Z
  let H := heavySupported S N Y
  have hcount : Erdos1057.carmichaelCounting (N : ℝ) = (C.card : ℝ) := by
    have hset : ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ (N : ℝ)} : Set ℕ) = (C : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, C, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
        Nat.lt_succ_iff, Nat.cast_le]
      tauto
    unfold Erdos1057.carmichaelCounting
    rw [hset, Set.ncard_coe_finset]
  have hsub : C ⊆ L ∪ R ∪ H := by
    intro n hn
    have hn' : n ≤ N ∧ IsCarmichael n := by
      simpa [C, Nat.lt_succ_iff] using hn
    by_cases hsmall : (n : ℝ) < A
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      simp only [L, Finset.mem_range]
      exact (Nat.lt_ceil).mpr hsmall
    · by_cases hrough : Z ≤ (outsidePart S n : ℝ)
      · apply Finset.mem_union_left
        apply Finset.mem_union_right
        simp only [R, roughMass, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨hn'.1, hn'.2, hrough⟩
      · apply Finset.mem_union_right
        have hsq : Squarefree n := ((Erdos1057Audit.carmichael_iff_korselt n).mp hn'.2).2.2.1
        have hnpos : 0 < n := by have hh := (Erdos1057Audit.carmichael_composite hn'.2).1; omega
        have hprod : (supportedPart S n : ℝ) * (outsidePart S n : ℝ) = (n : ℝ) := by
          exact_mod_cast supported_mul_outside S hsq
        have hpos : 0 < (outsidePart S n : ℝ) := by exact_mod_cast outsidePart_pos S n
        have hgood : Y ≤ (supportedPart S n : ℝ) := by
          by_contra h
          have hg := lt_of_not_ge h
          have hr := lt_of_not_ge hrough
          have hmul : (supportedPart S n : ℝ) * (outsidePart S n : ℝ) < Y * Z :=
            mul_lt_mul hg hr.le hpos (by linarith : 0 ≤ Y)
          linarith
        simp only [H, heavySupported, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨hn'.1, ne_of_gt hnpos, hsq, hgood⟩
  have hcard : C.card ≤ L.card + R.card + H.card := by
    calc
      C.card ≤ (L ∪ R ∪ H).card := Finset.card_le_card hsub
      _ ≤ (L ∪ R).card + H.card := Finset.card_union_le _ _
      _ ≤ L.card + R.card + H.card := by gcongr; exact Finset.card_union_le _ _
  have hcardR : (C.card : ℝ) ≤ (⌈A⌉₊ : ℝ) + (R.card : ℝ) + (H.card : ℝ) := by
    have h : (C.card : ℝ) ≤ (L.card : ℝ) + (R.card : ℝ) + (H.card : ℝ) := by exact_mod_cast hcard
    simpa [L] using h
  rw [hcount]
  refine hcardR.trans ?_
  gcongr
  exact heavySupported_card_le S N Y s hY hs

/-- The split with the supported Euler product replaced by a finite constant. -/
theorem counting_le_split_of_summable (S : Set ℕ) (N : ℕ) (A Y Z s : ℝ)
    (hY : 1 ≤ Y) (hZ : 0 < Z) (hYZ : Y * Z ≤ A) (hs : s ≤ 1)
    (hsum : Summable (supportedPrimeTerm S s)) :
    Erdos1057.carmichaelCounting (N : ℝ) ≤
      (⌈A⌉₊ : ℝ) + ((roughMass S N Z).card : ℝ) +
        (N : ℝ) * Y ^ (-(1 - s)) * Real.exp (∑' p, supportedPrimeTerm S s p) := by
  refine (counting_le_split S N A Y Z s hY hZ hYZ hs).trans ?_
  gcongr
  exact supported_euler_le S s hsum N

/-- Integers simultaneously satisfying a divisor condition and a shifted divisor condition. -/
noncomputable def crtCandidates (N d D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun n ↦ n ≠ 0 ∧ d ∣ n ∧ D ∣ n - 1)

/-- Exact CRT count. If there is a solution, it automatically forces `(d,D)=1`;
all solutions lie in a single residue class modulo `d*D`. -/
theorem crtCandidates_card_le (N d D : ℕ) :
    (crtCandidates N d D).card ≤ N / (d * D) + 1 := by
  classical
  by_cases hne : (crtCandidates N d D).Nonempty
  · obtain ⟨a, ha⟩ := hne
    have ha' : a ≤ N ∧ a ≠ 0 ∧ d ∣ a ∧ D ∣ a - 1 := by
      simpa [crtCandidates, Nat.lt_succ_iff] using ha
    have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha'.2.1
    have hcop : d.Coprime D := by
      have h : a.Coprime (a - 1) := (Nat.coprime_self_sub_right ha1).mpr (Nat.coprime_one_right a)
      exact (h.of_dvd_left ha'.2.2.1).of_dvd_right ha'.2.2.2
    have hmod (b : ℕ) (hb : b ∈ crtCandidates N d D) : b ≡ a [MOD d * D] := by
      have hb' : b ≤ N ∧ b ≠ 0 ∧ d ∣ b ∧ D ∣ b - 1 := by
        simpa [crtCandidates, Nat.lt_succ_iff] using hb
      have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb'.2.1
      apply (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      constructor
      · exact hb'.2.2.1.modEq_zero_nat.trans ha'.2.2.1.zero_modEq_nat
      · have hbD : 1 ≡ b [MOD D] := (Nat.modEq_iff_dvd' hb1).mpr hb'.2.2.2
        have haD : 1 ≡ a [MOD D] := (Nat.modEq_iff_dvd' ha1).mpr ha'.2.2.2
        exact hbD.symm.trans haD
    have hcard := Finset.card_le_card_of_injOn (s := crtCandidates N d D)
      (t := Finset.range (N / (d * D) + 1)) (fun b ↦ b / (d * D)) (by
        intro b hb
        have hbN : b ≤ N := by simpa [crtCandidates, Nat.lt_succ_iff] using (Finset.mem_filter.mp hb).1
        simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
        exact Nat.div_le_div_right hbN) (by
        intro b hb c hc heq
        have hbc : b % (d * D) = c % (d * D) := (hmod b hb).trans (hmod c hc).symm
        have hbdiv := Nat.mod_add_div b (d * D)
        have hcdiv := Nat.mod_add_div c (d * D)
        change b / (d * D) = c / (d * D) at heq
        rw [hbc, heq] at hbdiv
        omega)
    simpa using hcard
  · have hempty : crtCandidates N d D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hempty]

/-- The corresponding real-valued form, including the `+1` remainder. -/
theorem crtCandidates_card_le_real (N d D : ℕ) :
    ((crtCandidates N d D).card : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (D : ℝ)) + 1 := by
  have h : ((crtCandidates N d D).card : ℝ) ≤ ((N / (d * D) : ℕ) : ℝ) + 1 := by
    exact_mod_cast crtCandidates_card_le N d D
  have hdiv : ((N / (d * D) : ℕ) : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (D : ℝ)) := by
    simpa only [Nat.cast_mul] using (Nat.cast_div_le (m := N) (n := d * D))
  linarith

/-- One loc factor: the empty subset pays nothing; a nonempty fiber pays
its label's weight once, however many elements share that label. -/
noncomputable def localFiberWeight (w : ℕ → ℝ) (v : ℝ) (t : Finset ℕ) : ℝ :=
  if t = ∅ then 1 else v * ∏ p ∈ t, w p

/-- The local Euler factor explicitly handles repeated labels. -/
theorem sum_localFiberWeight (F : Finset ℕ) (w : ℕ → ℝ) (v : ℝ) :
    (∑ t ∈ F.powerset, localFiberWeight w v t) =
      1 + v * ((∏ p ∈ F, (1 + w p)) - 1) := by
  classical
  have hempty : (∅ : Finset ℕ) ∈ F.powerset := Finset.empty_mem_powerset F
  have h1 := Finset.sum_erase_add F.powerset (localFiberWeight w v) hempty
  have h2 := Finset.sum_erase_add F.powerset (fun t ↦ ∏ p ∈ t, w p) hempty
  have he : (∑ t ∈ F.powerset.erase ∅, localFiberWeight w v t) =
      v * ∑ t ∈ F.powerset.erase ∅, ∏ p ∈ t, w p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    have htne : t ≠ ∅ := (Finset.mem_erase.mp ht).1
    simp [localFiberWeight, htne]
  rw [he, show localFiberWeight w v ∅ = 1 by simp [localFiberWeight]] at h1
  simp only [Finset.prod_empty] at h2
  rw [← Finset.prod_one_add] at h2
  calc
    (∑ t ∈ F.powerset, localFiberWeight w v t) =
        v * (∑ t ∈ F.powerset.erase ∅, ∏ p ∈ t, w p) + 1 := h1.symm
    _ = 1 + v * ((∏ p ∈ F, (1 + w p)) - 1) := by rw [← h2]; ring

/-- The weight of a subset is the product of its element weights and the
weights of its *distinct* labels. -/
noncomputable def labeledWeight (label : ℕ → ℕ) (w v : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  (∏ p ∈ t, w p) * ∏ q ∈ t.image label, v q

/-- Grouped finite Euler-product bound. No injectivity of `label` is assumed;
in particular, many primes may share the same prime divisor of `p-1`. -/
theorem labeledWeight_sum_le_product (P : Finset ℕ) (label : ℕ → ℕ) (w v : ℕ → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hv : ∀ q, 0 ≤ v q) :
    (∑ t ∈ P.powerset, labeledWeight label w v t) ≤
      ∏ q ∈ P.image label,
        (1 + v q * ((∏ p ∈ P.filter (fun p ↦ label p = q), (1 + w p)) - 1)) := by
  classical
  let Q := P.image label
  let F : Q → Finset ℕ := fun q ↦ P.filter (fun p ↦ label p = q.1)
  let pack : Finset ℕ → (Q → Finset ℕ) := fun t q ↦ t.filter (fun p ↦ label p = q.1)
  let loc : Q → Finset ℕ → ℝ := fun q t ↦ localFiberWeight w (v q.1) t
  let choices : Finset (Q → Finset ℕ) := Fintype.piFinset (fun q ↦ (F q).powerset)
  have hpack (t : Finset ℕ) (ht : t ∈ P.powerset) : pack t ∈ choices := by
    apply Fintype.mem_piFinset.mpr
    intro q
    apply Finset.mem_powerset.mpr
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_powerset.mp ht) hp'.1, hp'.2⟩
  have hinj : Set.InjOn pack (P.powerset : Set (Finset ℕ)) := by
    intro t ht u hu heq
    apply Finset.ext
    intro p
    constructor
    · intro hp
      have hpP : p ∈ P := (Finset.mem_powerset.mp ht) hp
      let q : Q := ⟨label p, Finset.mem_image.mpr ⟨p, hpP, rfl⟩⟩
      have hfilter : p ∈ pack t q := Finset.mem_filter.mpr ⟨hp, rfl⟩
      have hfilter' : p ∈ pack u q := by rw [← heq]; exact hfilter
      exact (Finset.mem_filter.mp hfilter').1
    · intro hp
      have hpP : p ∈ P := (Finset.mem_powerset.mp hu) hp
      let q : Q := ⟨label p, Finset.mem_image.mpr ⟨p, hpP, rfl⟩⟩
      have hfilter : p ∈ pack u q := Finset.mem_filter.mpr ⟨hp, rfl⟩
      have hfilter' : p ∈ pack t q := by rw [heq]; exact hfilter
      exact (Finset.mem_filter.mp hfilter').1
  have heval (t : Finset ℕ) (ht : t ∈ P.powerset) :
      (∏ q : Q, loc q (pack t q)) = labeledWeight label w v t := by
    have htQ : t.image label ⊆ Q := Finset.image_subset_image (Finset.mem_powerset.mp ht)
    have hlocal (q : Q) : loc q (pack t q) =
        (if q.1 ∈ t.image label then v q.1 else 1) *
          (∏ p ∈ t.filter (fun p ↦ label p = q.1), w p) := by
      have hiff : t.filter (fun p ↦ label p = q.1) = ∅ ↔ q.1 ∉ t.image label := by
        simp only [Finset.filter_eq_empty_iff, Finset.mem_image, not_exists, not_and]
      by_cases hq : q.1 ∈ t.image label
      · have hne : t.filter (fun p ↦ label p = q.1) ≠ ∅ := by
          intro he; exact (hiff.mp he) hq
        simp [loc, pack, localFiberWeight, hne, hq]
      · have he : t.filter (fun p ↦ label p = q.1) = ∅ := hiff.mpr hq
        simp [loc, pack, localFiberWeight, he, hq]
    calc
      (∏ q : Q, loc q (pack t q)) =
          ∏ q : Q, ((if q.1 ∈ t.image label then v q.1 else 1) *
            ∏ p ∈ t.filter (fun p ↦ label p = q.1), w p) := by
              apply Finset.prod_congr rfl; intro q hq; exact hlocal q
      _ = (∏ q ∈ Q, ((if q ∈ t.image label then v q else 1) *
            ∏ p ∈ t.filter (fun p ↦ label p = q), w p)) := by
              exact (Finset.prod_subtype Q (fun q ↦ Iff.rfl)
                (fun q ↦ (if q ∈ t.image label then v q else 1) *
                  ∏ p ∈ t.filter (fun p ↦ label p = q), w p)).symm
      _ = (∏ q ∈ t.image label, v q) * ∏ p ∈ t, w p := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_mem,
          Finset.inter_eq_right.mpr htQ]
        congr 1
        exact Finset.prod_fiberwise_of_maps_to
          (fun p hp ↦ htQ (Finset.mem_image_of_mem label hp)) w
      _ = labeledWeight label w v t := by rw [labeledWeight]; ring
  have hnonneg (f : Q → Finset ℕ) : 0 ≤ ∏ q : Q, loc q (f q) := by
    apply Finset.prod_nonneg
    intro q hq
    simp only [loc, localFiberWeight]
    split_ifs
    · norm_num
    · exact mul_nonneg (hv _) (Finset.prod_nonneg fun p hp ↦ hw p)
  have hsub : P.powerset.image pack ⊆ choices := by
    intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
    exact hpack t ht
  calc
    (∑ t ∈ P.powerset, labeledWeight label w v t) =
        ∑ t ∈ P.powerset, ∏ q : Q, loc q (pack t q) := by
      apply Finset.sum_congr rfl; intro t ht; exact (heval t ht).symm
    _ = ∑ f ∈ P.powerset.image pack, ∏ q : Q, loc q (f q) := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ f ∈ choices, ∏ q : Q, loc q (f q) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun f hf hnot ↦ hnonneg f)
    _ = ∏ q : Q, ∑ t ∈ (F q).powerset, loc q t := by
      exact (Finset.prod_univ_sum (fun q : Q ↦ (F q).powerset) loc).symm
    _ = ∏ q : Q, (1 + v q.1 * ((∏ p ∈ F q, (1 + w p)) - 1)) := by
      apply Finset.prod_congr rfl
      intro q hq
      exact sum_localFiberWeight (F q) w (v q.1)
    _ = ∏ q ∈ P.image label,
        (1 + v q * ((∏ p ∈ P.filter (fun p ↦ label p = q), (1 + w p)) - 1)) := by
      exact (Finset.prod_subtype Q (fun q ↦ Iff.rfl)
        (fun q ↦ 1 + v q * ((∏ p ∈ P.filter (fun p ↦ label p = q), (1 + w p)) - 1))).symm

/-- A prime is in this set precisely when every prime divisor of `p-1` is at most `p^ε`.
For prime `p` and positive `ε`, this is the usual `P⁺(p-1) ≤ p^ε` condition. -/
def smoothShifted (ε : ℝ) : Set ℕ :=
  {p | ∀ q : ℕ, q.Prime → q ∣ p - 1 → (q : ℝ) ≤ (p : ℝ) ^ ε}

/-- A canonical choice is not needed; any witness is safe because distinct
witnesses, rather than occurrences, are used in the modulus. -/
noncomputable def roughLabel (ε : ℝ) (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ (p : ℝ) ^ ε < (q : ℝ)
    then Classical.choose h else 1

theorem roughLabel_spec {ε : ℝ} {p : ℕ} (hp : p ∉ smoothShifted ε) :
    (roughLabel ε p).Prime ∧ roughLabel ε p ∣ p - 1 ∧
      (p : ℝ) ^ ε < (roughLabel ε p : ℝ) := by
  classical
  have h : ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ (p : ℝ) ^ ε < (q : ℝ) := by
    simp only [smoothShifted, Set.mem_ofPred_eq] at hp
    push Not at hp
    exact hp
  simp only [roughLabel, dif_pos h]
  exact Classical.choose_spec h

/-- A finite constant for the convergent `1+θ` power series. -/
noncomputable def zetaBound (θ : ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) ^ (-(1 + θ))

theorem zetaBound_nonneg (θ : ℝ) : 0 ≤ zetaBound θ := by
  exact tsum_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _

/-- The elementary termwise estimate behind the rough-prime fiber bound. -/
theorem rough_fiber_term_le (θ : ℝ) (hθ : 0 < θ) {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hk : 0 < k) (hkp : k * q + 1 = p)
    (hrough : (p : ℝ) ^ (4 * θ) < (q : ℝ)) :
    (p : ℝ) ^ (-(1 - θ)) ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 + θ)) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
  have hkpR : (k : ℝ) * (q : ℝ) ≤ (p : ℝ) := by
    have h : k * q ≤ p := by omega
    exact_mod_cast h
  have hhalf : (p : ℝ) ^ (2 * θ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
    calc
      (p : ℝ) ^ (2 * θ) = ((p : ℝ) ^ (4 * θ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hp0.le]
        congr 1
        ring
      _ ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hrough.le (by norm_num)
  have hneg : (p : ℝ) ^ (-(1 + θ)) ≤ ((k : ℝ) * (q : ℝ)) ^ (-(1 + θ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hk0 hq0) hkpR (by linarith)
  have hsplit : (p : ℝ) ^ (-(1 - θ)) =
      (p : ℝ) ^ (2 * θ) * (p : ℝ) ^ (-(1 + θ)) := by
    rw [← Real.rpow_add hp0]
    congr 1
    ring
  calc
    (p : ℝ) ^ (-(1 - θ)) =
        (p : ℝ) ^ (2 * θ) * (p : ℝ) ^ (-(1 + θ)) := hsplit
    _ ≤ (q : ℝ) ^ (1 / 2 : ℝ) * ((k : ℝ) * (q : ℝ)) ^ (-(1 + θ)) :=
      mul_le_mul hhalf hneg (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hq0.le _)
    _ = (q : ℝ) ^ (-(1 / 2 : ℝ) - θ) * (k : ℝ) ^ (-(1 + θ)) := by
      calc
        _ = ((q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (-(1 + θ))) *
            (k : ℝ) ^ (-(1 + θ)) := by
          rw [Real.mul_rpow hk0.le hq0.le]
          ring
        _ = (q : ℝ) ^ (-(1 / 2 : ℝ) - θ) * (k : ℝ) ^ (-(1 + θ)) := by
          have heq : (1 / 2 : ℝ) + (-(1 + θ)) = -(1 / 2 : ℝ) - θ := by ring
          rw [← Real.rpow_add hq0, heq]
    _ ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 + θ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hk0.le _)
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)

/-- All primes in one rough fiber are bounded by a convergent progression
sum. This estimate holds uniformly in the finite set `F`. -/
theorem rough_fiber_sum_le (θ : ℝ) (hθ : 0 < θ) (q : ℕ) (hq : q.Prime)
    (F : Finset ℕ)
    (hf : ∀ p ∈ F, p.Prime ∧ q ∣ p - 1 ∧ (p : ℝ) ^ (4 * θ) < (q : ℝ)) :
    (∑ p ∈ F, (p : ℝ) ^ (-(1 - θ))) ≤
      zetaBound θ * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  let k : ℕ → ℕ := fun p ↦ (p - 1) / q
  have hform (p : ℕ) (hpF : p ∈ F) : k p * q + 1 = p := by
    have hp := (hf p hpF).1
    have hd := (hf p hpF).2.1
    have he := Nat.div_mul_cancel hd
    dsimp [k]
    have hp1 := hp.one_lt
    omega
  have hkpos (p : ℕ) (hpF : p ∈ F) : 0 < k p := by
    have hp := (hf p hpF).1
    have hd := (hf p hpF).2.1
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hqle : q ≤ p - 1 := Nat.le_of_dvd hp1 hd
    exact Nat.div_pos hqle hq.pos
  have hinj : Set.InjOn k (F : Set ℕ) := by
    intro p hp r hr he
    have h1 := hform p hp
    have h2 := hform r hr
    rw [he] at h1
    omega
  have hsum : (∑ p ∈ F, (k p : ℝ) ^ (-(1 + θ))) ≤ zetaBound θ := by
    rw [← Finset.sum_image (f := fun n : ℕ ↦ (n : ℝ) ^ (-(1 + θ))) hinj]
    unfold zetaBound
    apply Summable.sum_le_tsum _ (fun n hn ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact Real.summable_nat_rpow.mpr (by linarith)
  calc
    (∑ p ∈ F, (p : ℝ) ^ (-(1 - θ))) ≤
        ∑ p ∈ F, (q : ℝ) ^ (-(1 / 2 : ℝ)) * (k p : ℝ) ^ (-(1 + θ)) := by
      apply Finset.sum_le_sum
      intro p hp
      exact rough_fiber_term_le θ hθ (hf p hp).1 hq (hkpos p hp) (hform p hp) (hf p hp).2.2
    _ = (q : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ p ∈ F, (k p : ℝ) ^ (-(1 + θ)) := by
      rw [Finset.mul_sum]
    _ ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) * zetaBound θ :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    _ = zetaBound θ * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by ring

/-- A uniform linear bound for `exp u - 1` on `0 ≤ u ≤ B`. -/
theorem exp_sub_one_le_linear {u B : ℝ} (hu : 0 ≤ u) (huB : u ≤ B) :
    Real.exp u - 1 ≤ u * Real.exp B := by
  have he : 0 < Real.exp u := Real.exp_pos u
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) he.le
  rw [Real.exp_neg, inv_mul_cancel₀ (ne_of_gt he)] at h
  have h1 : Real.exp u - 1 ≤ u * Real.exp u := by nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huB) hu)

/-- A completely explicit uniform constant for the grouped rough Euler product. -/
noncomputable def roughEulerBound (θ : ℝ) : ℝ :=
  Real.exp (zetaBound θ * Real.exp (zetaBound θ) * zetaBound (1 / 2))

theorem roughEulerBound_pos (θ : ℝ) : 0 < roughEulerBound θ := Real.exp_pos _

/-- The finite grouped Euler product over all rough-prime subsets is uniformly
bounded. The chosen labels may coincide; the argument pays one reciprocal per
*distinct* label and controls every fiber using a convergent progression sum. -/
theorem rough_labeled_euler_bound (θ : ℝ) (hθ : 0 < θ)
    (P : Finset ℕ) (label : ℕ → ℕ)
    (hspec : ∀ p ∈ P, p.Prime ∧ (label p).Prime ∧ label p ∣ p - 1 ∧
      (p : ℝ) ^ (4 * θ) < (label p : ℝ)) :
    (∑ t ∈ P.powerset,
      labeledWeight label (fun p ↦ (p : ℝ) ^ (-(1 - θ))) (fun q ↦ (q : ℝ)⁻¹) t) ≤
      roughEulerBound θ := by
  classical
  let Q := P.image label
  let w : ℕ → ℝ := fun p ↦ (p : ℝ) ^ (-(1 - θ))
  let fiber : ℕ → Finset ℕ := fun q ↦ P.filter (fun p ↦ label p = q)
  let U : ℕ → ℝ := fun q ↦ ∑ p ∈ fiber q, w p
  let g : ℕ → ℝ := fun q ↦ (q : ℝ)⁻¹ * ((∏ p ∈ fiber q, (1 + w p)) - 1)
  let C : ℝ := zetaBound θ * Real.exp (zetaBound θ)
  have hw (p : ℕ) : 0 ≤ w p := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hU (q : ℕ) : 0 ≤ U q := Finset.sum_nonneg fun p hp ↦ hw p
  have hone (q : ℕ) : 1 ≤ ∏ p ∈ fiber q, (1 + w p) := by
    apply Finset.one_le_prod
    intro p hp
    linarith [hw p]
  have hg (q : ℕ) : 0 ≤ g q := by
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg q)) (sub_nonneg.mpr (hone q))
  have hC : 0 ≤ C := mul_nonneg (zetaBound_nonneg θ) (Real.exp_nonneg _)
  have hpoint (q : ℕ) (hqQ : q ∈ Q) :
      g q ≤ C * (q : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := by
    obtain ⟨p₀, hp₀, hpq⟩ := Finset.mem_image.mp hqQ
    have hqprime : q.Prime := by simpa [hpq] using (hspec p₀ hp₀).2.1
    have hq0 : 0 < (q : ℝ) := by exact_mod_cast hqprime.pos
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqprime.one_le
    have hbound : U q ≤ zetaBound θ * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      apply rough_fiber_sum_le θ hθ q hqprime (fiber q)
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hs := hspec p hp'.1
      refine ⟨hs.1, ?_, ?_⟩
      · simpa [hp'.2] using hs.2.2.1
      · simpa [hp'.2] using hs.2.2.2
    have hUbound : U q ≤ zetaBound θ := by
      calc
        U q ≤ zetaBound θ * (q : ℝ) ^ (-(1 / 2 : ℝ)) := hbound
        _ ≤ zetaBound θ * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)) (zetaBound_nonneg θ)
        _ = zetaBound θ := mul_one _
    have hprod : (∏ p ∈ fiber q, (1 + w p)) ≤ Real.exp (U q) :=
      Real.prod_one_add_le_exp_sum _ hw
    have hlocal : (∏ p ∈ fiber q, (1 + w p)) - 1 ≤ U q * Real.exp (zetaBound θ) :=
      (sub_le_sub_right hprod 1).trans (exp_sub_one_le_linear (hU q) hUbound)
    have hmain : (q : ℝ)⁻¹ * ((∏ p ∈ fiber q, (1 + w p)) - 1) ≤
        (q : ℝ)⁻¹ * ((zetaBound θ * (q : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.exp (zetaBound θ)) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hq0.le)
      exact hlocal.trans (mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _))
    have hpow : (q : ℝ)⁻¹ * (q : ℝ) ^ (-(1 / 2 : ℝ)) =
        (q : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hq0]
      congr 1
      ring
    calc
      g q ≤ (q : ℝ)⁻¹ * ((zetaBound θ * (q : ℝ) ^ (-(1 / 2 : ℝ))) *
          Real.exp (zetaBound θ)) := hmain
      _ = C * ((q : ℝ)⁻¹ * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by dsimp [C]; ring
      _ = C * (q : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := by rw [hpow]
  have hqsum : (∑ q ∈ Q, (q : ℝ) ^ (-(1 + (1 / 2 : ℝ)))) ≤ zetaBound (1 / 2) := by
    unfold zetaBound
    apply Summable.sum_le_tsum _ (fun q hq ↦ Real.rpow_nonneg (Nat.cast_nonneg q) _)
    exact Real.summable_nat_rpow.mpr (by norm_num)
  have hsum : (∑ q ∈ Q, g q) ≤ C * zetaBound (1 / 2) := by
    calc
      _ ≤ ∑ q ∈ Q, C * (q : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := Finset.sum_le_sum hpoint
      _ = C * ∑ q ∈ Q, (q : ℝ) ^ (-(1 + (1 / 2 : ℝ))) := by rw [Finset.mul_sum]
      _ ≤ C * zetaBound (1 / 2) := mul_le_mul_of_nonneg_left hqsum hC
  calc
    (∑ t ∈ P.powerset, labeledWeight label w (fun q ↦ (q : ℝ)⁻¹) t) ≤
        ∏ q ∈ Q, (1 + g q) :=
      labeledWeight_sum_le_product P label w (fun q ↦ (q : ℝ)⁻¹) hw
        (fun q ↦ inv_nonneg.mpr (Nat.cast_nonneg q))
    _ ≤ Real.exp (∑ q ∈ Q, g q) := Real.prod_one_add_le_exp_sum Q hg
    _ ≤ roughEulerBound θ := by
      unfold roughEulerBound
      apply Real.exp_le_exp.mpr
      simpa only [C] using hsum

/-- A greedy subset-product lemma: if all factors are below `V`, one can cross
any threshold `A ≥ 1` with overshoot less than one factor. -/
theorem exists_subset_prod_between (T : Finset ℕ) (A V : ℝ)
    (hA : 1 ≤ A) (hV : 1 < V)
    (hpos : ∀ p ∈ T, 0 < p) (hsmall : ∀ p ∈ T, (p : ℝ) < V)
    (hprod : A ≤ ((∏ p ∈ T, p : ℕ) : ℝ)) :
    ∃ t : Finset ℕ, t ⊆ T ∧ A ≤ ((∏ p ∈ t, p : ℕ) : ℝ) ∧
      ((∏ p ∈ t, p : ℕ) : ℝ) < A * V := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · simpa using hprod
    · simp only [Finset.prod_empty, Nat.cast_one]
      nlinarith
  | @insert p T hp ih =>
    have hposT : ∀ a ∈ T, 0 < a := fun a ha ↦ hpos a (Finset.mem_insert_of_mem ha)
    have hsmallT : ∀ a ∈ T, (a : ℝ) < V := fun a ha ↦ hsmall a (Finset.mem_insert_of_mem ha)
    by_cases hbefore : A ≤ ((∏ a ∈ T, a : ℕ) : ℝ)
    · obtain ⟨t, htT, htlo, hthi⟩ := ih hposT hsmallT hbefore
      exact ⟨t, htT.trans (Finset.subset_insert _ _), htlo, hthi⟩
    · refine ⟨insert p T, Finset.Subset.rfl, hprod, ?_⟩
      have htp : 0 < (∏ a ∈ T, a : ℕ) := Finset.prod_pos hposT
      have htpR : 0 < ((∏ a ∈ T, a : ℕ) : ℝ) := by exact_mod_cast htp
      have hpV := hsmall p (Finset.mem_insert_self p T)
      have hbefore' : ((∏ a ∈ T, a : ℕ) : ℝ) < A := lt_of_not_ge hbefore
      have hmul := mul_lt_mul hpV hbefore'.le htpR (by linarith : 0 ≤ V)
      simpa only [Finset.prod_insert hp, Nat.cast_mul, mul_comm] using hmul

/-- The product of distinct rough labels for a finite prime set. -/
noncomputable def labelModulus (label : ℕ → ℕ) (t : Finset ℕ) : ℕ :=
  ∏ q ∈ t.image label, q

/-- Korselt supplies the shifted modulus, with repeated labels removed. -/
theorem labelModulus_dvd_sub_one {n : ℕ} (hn : IsCarmichael n)
    (label : ℕ → ℕ) (t : Finset ℕ) (ht : t ⊆ n.primeFactors)
    (hlabel : ∀ p ∈ t, (label p).Prime ∧ label p ∣ p - 1) :
    labelModulus label t ∣ n - 1 := by
  classical
  have hprime : ∀ q ∈ t.image label, q.Prime := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (hlabel p hp).1
  have hpair : Set.Pairwise (↑(t.image label) : Set ℕ) (Nat.Coprime.onFun id) := by
    intro q hq r hr hqr
    exact (Nat.coprime_primes (hprime q hq) (hprime r hr)).mpr hqr
  have hlcm : (t.image label).lcm id ∣ n - 1 := by
    apply Finset.lcm_dvd
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hp' := Nat.mem_primeFactors.mp (ht hp)
    have hkor := ((Erdos1057Audit.carmichael_iff_korselt n).mp hn).2.2.2 p hp'.1 hp'.2.1
    exact (hlabel p hp).2.trans hkor
  rw [Finset.lcm_eq_prod hpair] at hlcm
  change (∏ q ∈ t.image label, q) ∣ n - 1 at hlcm
  exact hlcm

/-- The relevant rough primes below the large-prime cutoff. -/
noncomputable def roughPrimesBelow (S : Set ℕ) (y : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesBelow y).filter (· ∉ S)

/-- Rough-prime subsets selected by the greedy lemma. -/
noncomputable def roughWindow (S : Set ℕ) (y : ℕ) (A : ℝ) : Finset (Finset ℕ) := by
  classical
  exact (roughPrimesBelow S y).powerset.filter
    (fun t ↦ A ≤ ((∏ p ∈ t, p : ℕ) : ℝ) ∧ ((∏ p ∈ t, p : ℕ) : ℝ) < A * (y : ℝ))

/-- Unique factorization controls the number of possible overshoot terms. -/
theorem roughWindow_card_le (S : Set ℕ) (y : ℕ) (A : ℝ) :
    (roughWindow S y A).card ≤ ⌈A * (y : ℝ)⌉₊ := by
  classical
  let F := roughWindow S y A
  let prodT : Finset ℕ → ℕ := fun t ↦ ∏ p ∈ t, p
  have hprime (t : Finset ℕ) (ht : t ∈ F) (p : ℕ) (hp : p ∈ t) : p.Prime := by
    have htP : t ⊆ roughPrimesBelow S y := (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)
    have hp' := Finset.mem_filter.mp (htP hp)
    exact (Nat.mem_primesBelow.mp hp'.1).2
  have hinj : Set.InjOn prodT (F : Set (Finset ℕ)) := by
    intro t ht u hu heq
    have ht' := Nat.primeFactors_prod (fun p hp ↦ hprime t ht p hp)
    have hu' := Nat.primeFactors_prod (fun p hp ↦ hprime u hu p hp)
    have h := congrArg Nat.primeFactors heq
    simpa only [prodT, ht', hu'] using h
  have hmap : Set.MapsTo prodT (F : Set (Finset ℕ)) (Finset.range ⌈A * (y : ℝ)⌉₊ : Set ℕ) := by
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_range]
    apply Nat.lt_ceil.mpr
    exact (Finset.mem_filter.mp ht).2.2
  have h := Finset.card_le_card_of_injOn prodT hmap hinj
  simpa [F] using h

/-- The labeled subset weight is exactly `d^(-(1-θ))/D`, with `d` the
prime-subset product and `D` the product of distinct labels. -/
theorem labeledWeight_eq_product_div (θ : ℝ) (label : ℕ → ℕ) (t : Finset ℕ) :
    labeledWeight label (fun p ↦ (p : ℝ) ^ (-(1 - θ))) (fun q ↦ (q : ℝ)⁻¹) t =
      (((∏ p ∈ t, p : ℕ) : ℝ) ^ (-(1 - θ))) *
        ((labelModulus label t : ℕ) : ℝ)⁻¹ := by
  classical
  unfold labeledWeight labelModulus
  rw [Real.finsetProd_rpow t (fun p ↦ (p : ℝ)) (fun p hp ↦ Nat.cast_nonneg p),
    Finset.prod_inv_distrib, ← Nat.cast_prod, ← Nat.cast_prod]

/-- Finitary rough-mass estimate, with every term and constant explicit. It is
uniform for *any* witness choice `label`, even when labels have large overlap. -/
theorem roughMass_card_le (S : Set ℕ) (label : ℕ → ℕ) (θ : ℝ) (hθ : 0 < θ)
    (hlabel : ∀ p : ℕ, p.Prime → p ∉ S →
      (label p).Prime ∧ label p ∣ p - 1 ∧ (p : ℝ) ^ (4 * θ) < (label p : ℝ))
    (N y : ℕ) (A Z : ℝ) (hy : 2 ≤ y) (hA : 1 ≤ A) (hAZ : A ≤ Z) :
    ((roughMass S N Z).card : ℝ) ≤
      (N : ℝ) / ((y : ℝ) - 1) +
      (N : ℝ) * A ^ (-θ) * roughEulerBound θ + (⌈A * (y : ℝ)⌉₊ : ℝ) := by
  classical
  let P := roughPrimesBelow S y
  let F := roughWindow S y A
  let d : Finset ℕ → ℕ := fun t ↦ ∏ p ∈ t, p
  let D : Finset ℕ → ℕ := labelModulus label
  let W : Finset ℕ → ℝ :=
    labeledWeight label (fun p ↦ (p : ℝ) ^ (-(1 - θ))) (fun q ↦ (q : ℝ)⁻¹)
  let L : Finset ℕ := (Finset.range (N + 1)).filter
    (fun n ↦ IsCarmichael n ∧ ∃ p, y ≤ p ∧ p.Prime ∧ p ∣ n)
  let B : Finset ℕ := F.biUnion fun t ↦ crtCandidates N (d t) (D t)
  have hpspec (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ (label p).Prime ∧ label p ∣ p - 1 ∧
        (p : ℝ) ^ (4 * θ) < (label p : ℝ) := by
    have hp' := Finset.mem_filter.mp hp
    have hprime := (Nat.mem_primesBelow.mp hp'.1).2
    exact ⟨hprime, hlabel p hprime hp'.2⟩
  have hlargeSet : (L : Set ℕ) = Erdos1057UpperIndep.largePrimeSet N y := by
    ext n
    simp only [Finset.mem_coe, L, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Erdos1057UpperIndep.largePrimeSet, Set.mem_ofPred_eq]
    tauto
  have hlarge : (L.card : ℝ) ≤ (N : ℝ) / ((y : ℝ) - 1) := by
    have h := Erdos1057UpperIndep.largePrimeSet_ncard_le N y hy
    rw [← hlargeSet, Set.ncard_coe_finset] at h
    exact h
  have hsub : roughMass S N Z ⊆ L ∪ B := by
    intro n hn
    have hn' : n ≤ N ∧ IsCarmichael n ∧ Z ≤ (outsidePart S n : ℝ) := by
      simpa [roughMass, Nat.lt_succ_iff] using hn
    by_cases hbig : ∃ p, y ≤ p ∧ p.Prime ∧ p ∣ n
    · apply Finset.mem_union_left
      simp only [L, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨hn'.1, hn'.2.1, hbig⟩
    · apply Finset.mem_union_right
      let T := n.primeFactors.filter (· ∉ S)
      have hTpos : ∀ p ∈ T, 0 < p := by
        intro p hp
        exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
      have hTsmall : ∀ p ∈ T, (p : ℝ) < (y : ℝ) := by
        intro p hp
        have hp' := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
        have hp_y : p < y := by
          by_contra h
          exact hbig ⟨p, Nat.le_of_not_gt h, hp'.1, hp'.2.1⟩
        exact_mod_cast hp_y
      have hyR : (1 : ℝ) < y := by exact_mod_cast (show 1 < y by omega)
      have hTprod : A ≤ ((∏ p ∈ T, p : ℕ) : ℝ) := hAZ.trans hn'.2.2
      obtain ⟨t, htT, htlo, hthi⟩ := exists_subset_prod_between T A y hA hyR hTpos hTsmall hTprod
      have htPF : t ⊆ n.primeFactors := htT.trans (Finset.filter_subset _ _)
      have htP : t ⊆ P := by
        intro p hp
        have hpT := Finset.mem_filter.mp (htT hp)
        have hpprime := (Nat.mem_primeFactors.mp hpT.1).1
        have hpy : p < y := by exact_mod_cast (hTsmall p (htT hp))
        simp only [P, roughPrimesBelow, Finset.mem_filter, Nat.mem_primesBelow]
        exact ⟨⟨hpy, hpprime⟩, hpT.2⟩
      have htF : t ∈ F := by
        simp only [F, roughWindow, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨htP, htlo, hthi⟩
      have hsq : Squarefree n := ((Erdos1057Audit.carmichael_iff_korselt n).mp hn'.2.1).2.2.1
      have hd : d t ∣ n := by
        calc
          d t ∣ ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ htPF
          _ = n := Nat.prod_primeFactors_of_squarefree hsq
      have hD : D t ∣ n - 1 := by
        apply labelModulus_dvd_sub_one hn'.2.1 label t htPF
        intro p hp
        exact ⟨(hpspec p (htP hp)).2.1, (hpspec p (htP hp)).2.2.1⟩
      have hn0 : n ≠ 0 := by
        have hh := (Erdos1057Audit.carmichael_composite hn'.2.1).1
        omega
      have hcrt : n ∈ crtCandidates N (d t) (D t) := by
        simp only [crtCandidates, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨hn'.1, hn0, hd, hD⟩
      exact Finset.mem_biUnion.mpr ⟨t, htF, hcrt⟩
  have hcard : (roughMass S N Z).card ≤ L.card +
      ∑ t ∈ F, (crtCandidates N (d t) (D t)).card := by
    calc
      (roughMass S N Z).card ≤ (L ∪ B).card := Finset.card_le_card hsub
      _ ≤ L.card + B.card := Finset.card_union_le _ _
      _ ≤ L.card + ∑ t ∈ F, (crtCandidates N (d t) (D t)).card := by
        gcongr
        exact Finset.card_biUnion_le
  have hcardR : ((roughMass S N Z).card : ℝ) ≤ (L.card : ℝ) +
      ∑ t ∈ F, ((crtCandidates N (d t) (D t)).card : ℝ) := by
    exact_mod_cast hcard
  have hWnonneg (t : Finset ℕ) : 0 ≤ W t := by
    unfold W labeledWeight
    exact mul_nonneg (Finset.prod_nonneg fun p hp ↦ Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (Finset.prod_nonneg fun q hq ↦ inv_nonneg.mpr (Nat.cast_nonneg q))
  have hweight (t : Finset ℕ) (ht : t ∈ F) :
      (N : ℝ) / ((d t : ℝ) * (D t : ℝ)) ≤ (N : ℝ) * A ^ (-θ) * W t := by
    have hdA : A ≤ (d t : ℝ) := (Finset.mem_filter.mp ht).2.1
    have hrec : 1 / (d t : ℝ) ≤ A ^ (-θ) * (d t : ℝ) ^ (-(1 - θ)) := by
      have h := reciprocal_le_rankin (s := 1 - θ) hA hdA (by linarith)
      simpa only [sub_sub_cancel] using h
    have hDnonneg : 0 ≤ (D t : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hW : W t = (d t : ℝ) ^ (-(1 - θ)) * (D t : ℝ)⁻¹ :=
      labeledWeight_eq_product_div θ label t
    calc
      (N : ℝ) / ((d t : ℝ) * (D t : ℝ)) =
          (N : ℝ) * ((1 / (d t : ℝ)) * (D t : ℝ)⁻¹) := by
        rw [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ (N : ℝ) * ((A ^ (-θ) * (d t : ℝ) ^ (-(1 - θ))) * (D t : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrec hDnonneg) (Nat.cast_nonneg N)
      _ = (N : ℝ) * A ^ (-θ) * W t := by rw [hW]; ring
  have hEuler : (∑ t ∈ F, W t) ≤ roughEulerBound θ := by
    calc
      _ ≤ ∑ t ∈ P.powerset, W t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun t ht hnot ↦ hWnonneg t)
      _ ≤ roughEulerBound θ := rough_labeled_euler_bound θ hθ P label hpspec
  have hFcard : (F.card : ℝ) ≤ (⌈A * (y : ℝ)⌉₊ : ℝ) := by
    exact_mod_cast roughWindow_card_le S y A
  calc
    ((roughMass S N Z).card : ℝ) ≤ (L.card : ℝ) +
        ∑ t ∈ F, ((crtCandidates N (d t) (D t)).card : ℝ) := hcardR
    _ ≤ (N : ℝ) / ((y : ℝ) - 1) +
        ∑ t ∈ F, ((N : ℝ) / ((d t : ℝ) * (D t : ℝ)) + 1) := by
      gcongr
      exact crtCandidates_card_le_real N (d _) (D _)
    _ ≤ (N : ℝ) / ((y : ℝ) - 1) +
        ∑ t ∈ F, ((N : ℝ) * A ^ (-θ) * W t + 1) := by
      gcongr with t ht
      exact hweight t ht
    _ = (N : ℝ) / ((y : ℝ) - 1) +
        ((N : ℝ) * A ^ (-θ) * ∑ t ∈ F, W t + (F.card : ℝ)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, ← Finset.mul_sum]
    _ ≤ (N : ℝ) / ((y : ℝ) - 1) +
        ((N : ℝ) * A ^ (-θ) * roughEulerBound θ + (⌈A * (y : ℝ)⌉₊ : ℝ)) := by
      gcongr
    _ = _ := by ring

/-- The previous estimate specialized to genuine smooth-shifted primes.
The only analytic parameter is `θ > 0`; the smoothness exponent is `4θ`. -/
theorem smoothShift_roughMass_card_le (θ : ℝ) (hθ : 0 < θ)
    (N y : ℕ) (A Z : ℝ) (hy : 2 ≤ y) (hA : 1 ≤ A) (hAZ : A ≤ Z) :
    ((roughMass (smoothShifted (4 * θ)) N Z).card : ℝ) ≤
      (N : ℝ) / ((y : ℝ) - 1) +
      (N : ℝ) * A ^ (-θ) * roughEulerBound θ + (⌈A * (y : ℝ)⌉₊ : ℝ) := by
  apply roughMass_card_le (smoothShifted (4 * θ)) (roughLabel (4 * θ)) θ hθ
  · intro p hp hpout
    exact roughLabel_spec hpout
  · exact hy
  · exact hA
  · exact hAZ

/-- An explicit positive exponent saving used below. It is not optimized. -/
noncomputable def savingExponent (θ s : ℝ) : ℝ := min (min θ (1 - s)) 1 / 8

theorem savingExponent_pos {θ s : ℝ} (hθ : 0 < θ) (hs : s < 1) :
    0 < savingExponent θ s := by
  unfold savingExponent
  exact div_pos (lt_min (lt_min hθ (by linarith)) (by norm_num)) (by norm_num)

theorem savingExponent_le_theta {θ s : ℝ} : savingExponent θ s ≤ θ / 8 := by
  unfold savingExponent
  exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)

theorem savingExponent_le_gap {θ s : ℝ} : savingExponent θ s ≤ (1 - s) / 8 := by
  unfold savingExponent
  exact div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)

theorem savingExponent_le_eighth {θ s : ℝ} : savingExponent θ s ≤ 1 / 8 := by
  unfold savingExponent
  exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)

/-- If a set of primes has a summable `s`-series and every outside prime has
an appropriately large prime factor of its shift, then the entire Carmichael
count has a fixed power saving. The constant and saving are explicit, but not
optimized. The outside-prime hypothesis is discharged for `smoothShifted` below. -/
theorem eventually_counting_le_power (S : Set ℕ) (label : ℕ → ℕ) (θ s : ℝ)
    (hθ : 0 < θ) (hs : s < 1) (hsum : Summable (supportedPrimeTerm S s))
    (hlabel : ∀ p : ℕ, p.Prime → p ∉ S →
      (label p).Prime ∧ label p ∣ p - 1 ∧ (p : ℝ) ^ (4 * θ) < (label p : ℝ)) :
    ∀ᶠ x : ℝ in atTop,
      Erdos1057.carmichaelCounting x ≤
        (8 + 2 * roughEulerBound θ +
          2 * Real.exp (∑' p, supportedPrimeTerm S s p)) * x ^ (1 - savingExponent θ s) := by
  let h : ℝ := savingExponent θ s
  let v : ℝ := 1 - s
  let B : ℝ := roughEulerBound θ
  let E : ℝ := Real.exp (∑' p, supportedPrimeTerm S s p)
  have hh : 0 < h := savingExponent_pos hθ hs
  have hhθ : h ≤ θ / 8 := savingExponent_le_theta
  have hhv : h ≤ v / 8 := savingExponent_le_gap
  have hh8 : h ≤ 1 / 8 := savingExponent_le_eighth
  have hv : 0 < v := by dsimp [v]; linarith
  have hB : 0 ≤ B := (roughEulerBound_pos θ).le
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hpoly : h ≤ (3 / 4 - h) * v := by
    have hm : (1 / 2 : ℝ) * v ≤ (3 / 4 - h) * v :=
      mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 3 / 4 - h) hv.le
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hh).eventually_ge_atTop 4] with x hx hxpow
  have hxpos : 0 < x := by linarith
  have hxnonneg : 0 ≤ x := hxpos.le
  let N : ℕ := ⌈x⌉₊
  let y : ℕ := ⌊x ^ h⌋₊
  let A : ℝ := x ^ (1 - h)
  let Y : ℝ := x ^ (3 / 4 - h)
  let Z : ℝ := x ^ (1 / 4 : ℝ)
  have hA1 : 1 ≤ A := Real.one_le_rpow hx (by linarith)
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx (by linarith)
  have hZpos : 0 < Z := Real.rpow_pos_of_pos hxpos _
  have hxhp : 0 < x ^ h := Real.rpow_pos_of_pos hxpos _
  have hy2 : 2 ≤ y := by
    dsimp [y]
    apply Nat.le_floor
    norm_num only [Nat.cast_ofNat]
    linarith
  have hyupper : (y : ℝ) ≤ x ^ h := Nat.floor_le (Real.rpow_nonneg hxnonneg _)
  have hyden : x ^ h / 2 ≤ (y : ℝ) - 1 := by
    have hyfloor : x ^ h < (y : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hydenpos : 0 < (y : ℝ) - 1 := by linarith
  have hN : (N : ℝ) ≤ 2 * x := by
    have hceil : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one hxnonneg
    linarith
  have hYZ : Y * Z ≤ A := by
    dsimp [Y, Z, A]
    rw [← Real.rpow_add hxpos]
    have heq : (3 / 4 - h) + (1 / 4 : ℝ) = 1 - h := by ring
    rw [heq]
  have hceilA : (⌈A⌉₊ : ℝ) ≤ 2 * A := by
    have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
    linarith
  have hlarge : (N : ℝ) / ((y : ℝ) - 1) ≤ 4 * A := by
    calc
      (N : ℝ) / ((y : ℝ) - 1) ≤ (2 * x) / (x ^ h / 2) :=
        div_le_div₀ (by positivity : 0 ≤ 2 * x) hN (by positivity) hyden
      _ = 4 * A := by
        dsimp [A]
        rw [Real.rpow_sub hxpos, Real.rpow_one]
        field_simp; ring
  have hroughpow : Z ^ (-θ) = x ^ (-(θ / 4)) := by
    dsimp [Z]
    rw [← Real.rpow_mul hxnonneg]
    congr 1
    ring
  have hpowθ : x ^ (1 - θ / 4) ≤ A := by
    dsimp [A]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith
  have hrough : (N : ℝ) * Z ^ (-θ) * B ≤ 2 * B * A := by
    calc
      (N : ℝ) * Z ^ (-θ) * B ≤ (2 * x) * Z ^ (-θ) * B := by gcongr
      _ = 2 * B * x ^ (1 - θ / 4) := by
        rw [hroughpow]
        have heq : x * x ^ (-(θ / 4)) = x ^ (1 - θ / 4) := by
          simpa only [Real.rpow_one, sub_eq_add_neg] using
            (Real.rpow_add hxpos (1 : ℝ) (-(θ / 4))).symm
        calc
          _ = 2 * B * (x * x ^ (-(θ / 4))) := by ring
          _ = _ := by rw [heq]
      _ ≤ 2 * B * A := mul_le_mul_of_nonneg_left hpowθ (by positivity)
  have hZY : Z * (y : ℝ) ≤ A := by
    calc
      Z * (y : ℝ) ≤ Z * x ^ h := mul_le_mul_of_nonneg_left hyupper hZpos.le
      _ = x ^ ((1 / 4 : ℝ) + h) := by
        dsimp [Z]
        rw [Real.rpow_add hxpos]
      _ ≤ A := by
        dsimp [A]
        apply Real.rpow_le_rpow_of_exponent_le hx
        linarith
  have hceilZY : (⌈Z * (y : ℝ)⌉₊ : ℝ) ≤ 2 * A := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg hZpos.le (Nat.cast_nonneg y))
    linarith
  have hsmoothpow : Y ^ (-(1 - s)) = x ^ (-((3 / 4 - h) * v)) := by
    dsimp [Y, v]
    rw [← Real.rpow_mul hxnonneg]
    congr 1
    ring
  have hpows : x ^ (1 - (3 / 4 - h) * v) ≤ A := by
    dsimp [A]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hsmooth : (N : ℝ) * Y ^ (-(1 - s)) * E ≤ 2 * E * A := by
    calc
      (N : ℝ) * Y ^ (-(1 - s)) * E ≤ (2 * x) * Y ^ (-(1 - s)) * E := by gcongr
      _ = 2 * E * x ^ (1 - (3 / 4 - h) * v) := by
        rw [hsmoothpow]
        have heq : x * x ^ (-((3 / 4 - h) * v)) = x ^ (1 - (3 / 4 - h) * v) := by
          simpa only [Real.rpow_one, sub_eq_add_neg] using
            (Real.rpow_add hxpos (1 : ℝ) (-((3 / 4 - h) * v))).symm
        calc
          _ = 2 * E * (x * x ^ (-((3 / 4 - h) * v))) := by ring
          _ = _ := by rw [heq]
      _ ≤ 2 * E * A := mul_le_mul_of_nonneg_left hpows (by positivity)
  have hsplit := counting_le_split_of_summable S N A Y Z s hY1 hZpos hYZ hs.le hsum
  have hmass := roughMass_card_le S label θ hθ hlabel N y Z Z hy2
    (Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 4)) le_rfl
  have hmono : Erdos1057.carmichaelCounting x ≤ Erdos1057.carmichaelCounting (N : ℝ) :=
    Erdos1057Audit.counting_monotone (Nat.le_ceil x)
  calc
    Erdos1057.carmichaelCounting x ≤ (⌈A⌉₊ : ℝ) + ((roughMass S N Z).card : ℝ) +
        (N : ℝ) * Y ^ (-(1 - s)) * E := hmono.trans hsplit
    _ ≤ 2 * A + (4 * A + 2 * B * A + 2 * A) + 2 * E * A := by linarith
    _ = (8 + 2 * B + 2 * E) * A := by ring
    _ = _ := rfl

/-- Any fixed upper power deficit contradicts the exact logarithmic limit in
`Spec`, even when the upper bound carries an arbitrary constant. -/
theorem fixed_power_saving_refutes_spec {h K : ℝ} (hh : 0 < h)
    (hupper : ∀ᶠ x : ℝ in atTop,
      Erdos1057.carmichaelCounting x ≤ K * x ^ (1 - h)) :
    ¬ (type_of% @Erdos1057.erdos_1057) := by
  intro hlimit
  have hlower : ∀ᶠ x : ℝ in atTop,
      x ^ (1 - h / 2) ≤ Erdos1057.carmichaelCounting x :=
    (Erdos1057Audit.formal_statement_iff_lower_bound.mp hlimit) (h / 2) (by linarith)
  have hgrow : ∀ᶠ x : ℝ in atTop, K < x ^ (h / 2) :=
    (tendsto_rpow_atTop (show 0 < h / 2 by linarith)).eventually_gt_atTop K
  have hfalse : ∀ᶠ x : ℝ in atTop, False := by
    filter_upwards [hupper, hlower, hgrow, eventually_ge_atTop (1 : ℝ)]
      with x hbound hlow hlarge hx
    have hxpos : 0 < x := by linarith
    have hp : 0 < x ^ (1 - h) := Real.rpow_pos_of_pos hxpos _
    have hprod : x ^ (1 - h) * x ^ (h / 2) = x ^ (1 - h / 2) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    have hlt : K * x ^ (1 - h) < x ^ (1 - h / 2) := by
      calc
        _ < x ^ (h / 2) * x ^ (1 - h) := mul_lt_mul_of_pos_right hlarge hp
        _ = x ^ (1 - h / 2) := by rw [mul_comm, hprod]
    linarith
  obtain ⟨x, hx⟩ := hfalse.exists
  exact hx

/-- The general necessary condition: a summable prime set and rough-shift
witnesses force a fixed exponent deficit and refute the formal limit. -/
theorem summable_and_rough_witness_refutes_spec (S : Set ℕ) (label : ℕ → ℕ)
    (θ s : ℝ) (hθ : 0 < θ) (hs : s < 1)
    (hsum : Summable (supportedPrimeTerm S s))
    (hlabel : ∀ p : ℕ, p.Prime → p ∉ S →
      (label p).Prime ∧ label p ∣ p - 1 ∧ (p : ℝ) ^ (4 * θ) < (label p : ℝ)) :
    ¬ (type_of% @Erdos1057.erdos_1057) := by
  apply fixed_power_saving_refutes_spec (savingExponent_pos hθ hs)
  exact eventually_counting_le_power S label θ s hθ hs hsum hlabel

/-- **Conditional upper bound.** If the smooth-shifted prime Dirichlet series
converges at some `s < 1`, then the Carmichael count has a fixed exponent saving.
No assertion is made here that the summability hypothesis holds. -/
theorem shifted_prime_summable_implies_power_saving (ε s : ℝ)
    (hε : 0 < ε) (hs : s < 1)
    (hsum : Summable (supportedPrimeTerm (smoothShifted ε) s)) :
    ∀ᶠ x : ℝ in atTop,
      Erdos1057.carmichaelCounting x ≤
        (8 + 2 * roughEulerBound (ε / 4) +
          2 * Real.exp (∑' p, supportedPrimeTerm (smoothShifted ε) s p)) *
          x ^ (1 - savingExponent (ε / 4) s) := by
  have hθ : 0 < ε / 4 := by positivity
  apply eventually_counting_le_power (smoothShifted ε) (roughLabel ε) (ε / 4) s hθ hs hsum
  intro p hp hpout
  have h := roughLabel_spec hpout
  have heq : 4 * (ε / 4) = ε := by ring
  simpa only [heq] using h

/-- **Conditional implication requested for Erdős 1057.** This does not
establish its hypothesis and therefore is not an unconditional disproof. -/
theorem shifted_prime_summable_implies_not_erdos_1057 (ε s : ℝ)
    (hε : 0 < ε) (hs : s < 1)
    (hsum : Summable (supportedPrimeTerm (smoothShifted ε) s)) :
    ¬ (type_of% @Erdos1057.erdos_1057) := by
  apply fixed_power_saving_refutes_spec (savingExponent_pos (by positivity : 0 < ε / 4) hs)
  exact shifted_prime_summable_implies_power_saving ε s hε hs hsum

/-- **Exact necessary condition.** An affirmative answer to the formal
conjecture forces divergence of every smooth-shifted prime Dirichlet series
with `ε > 0` and `s < 1`. -/
theorem erdos_1057_implies_smoothShift_prime_series_diverges
    (hlimit : type_of% @Erdos1057.erdos_1057) (ε s : ℝ) (hε : 0 < ε) (hs : s < 1) :
    ¬ Summable (supportedPrimeTerm (smoothShifted ε) s) := by
  intro hsum
  exact shifted_prime_summable_implies_not_erdos_1057 ε s hε hs hsum hlimit

/-- Largest prime factor, with the convention `P⁺(1) = 1`. The value at
zero is immaterial below, since `p-1 > 0` for a prime `p`. -/
def greatestPrimeFactor (n : ℕ) : ℕ := max 1 (n.primeFactors.sup id)

@[simp] theorem greatestPrimeFactor_one : greatestPrimeFactor 1 = 1 := by
  simp [greatestPrimeFactor]

/-- The universal-divisor definition of `smoothShifted` is exactly the usual
largest-prime-factor condition, including the prime `p = 2`. -/
theorem smoothShifted_iff_greatestPrimeFactor {ε : ℝ} (hε : 0 ≤ ε)
    {p : ℕ} (hp : p.Prime) :
    p ∈ smoothShifted ε ↔ (greatestPrimeFactor (p - 1) : ℝ) ≤ (p : ℝ) ^ ε := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hpow1 : 1 ≤ (p : ℝ) ^ ε := Real.one_le_rpow hp1 hε
  have hpow0 : 0 ≤ (p : ℝ) ^ ε := by linarith
  have hsub : p - 1 ≠ 0 := by have := hp.one_lt; omega
  constructor
  · intro h
    have hsup : (((p - 1).primeFactors.sup id : ℕ) : ℝ) ≤ (p : ℝ) ^ ε := by
      apply (Nat.le_floor_iff hpow0).mp
      apply Finset.sup_le
      intro q hq
      apply Nat.le_floor
      have hq' := Nat.mem_primeFactors.mp hq
      exact h q hq'.1 hq'.2.1
    simpa only [greatestPrimeFactor, Nat.cast_max, Nat.cast_one, max_le_iff] using ⟨hpow1, hsup⟩
  · intro h q hq hqd
    have hmem : q ∈ (p - 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hsub⟩
    have hle : q ≤ (p - 1).primeFactors.sup id := Finset.le_sup (f := id) hmem
    have hle' : (q : ℝ) ≤ (((p - 1).primeFactors.sup id : ℕ) : ℝ) := by exact_mod_cast hle
    have hmax : (((p - 1).primeFactors.sup id : ℕ) : ℝ) ≤
        (greatestPrimeFactor (p - 1) : ℝ) := by
      exact_mod_cast (le_max_right 1 ((p - 1).primeFactors.sup id))
    exact hle'.trans (hmax.trans h)

/-- The zero-extended series used in the proof is exactly the ordinary series
indexed by the relevant prime subtype. -/
theorem summable_supportedPrimeTerm_iff_subtype (S : Set ℕ) (s : ℝ) :
    Summable (supportedPrimeTerm S s) ↔
      Summable (fun p : {p : ℕ // p.Prime ∧ p ∈ S} ↦ (p.1 : ℝ) ^ (-s)) := by
  classical
  have heq : supportedPrimeTerm S s =
      ({p : ℕ | p.Prime ∧ p ∈ S}.indicator fun p ↦ (p : ℝ) ^ (-s)) := by
    funext p
    by_cases hp : p.Prime ∧ p ∈ S <;> simp [supportedPrimeTerm, hp]
  rw [heq, ← summable_subtype_iff_indicator]
  rfl

/-- The main implication written literally as a series over primes satisfying
`P⁺(p-1) ≤ p^ε`, rather than as a zero-extended series over all naturals. -/
theorem summable_Pplus_shifted_primes_refutes_spec (ε s : ℝ)
    (hε : 0 < ε) (hs : s < 1)
    (hsum : Summable (fun p : {p : ℕ // p.Prime ∧
      (greatestPrimeFactor (p - 1) : ℝ) ≤ (p : ℝ) ^ ε} ↦ (p.1 : ℝ) ^ (-s))) :
    ¬ (type_of% @Erdos1057.erdos_1057) := by
  have hset : {p : ℕ | p.Prime ∧ p ∈ smoothShifted ε} =
      {p : ℕ | p.Prime ∧ (greatestPrimeFactor (p - 1) : ℝ) ≤ (p : ℝ) ^ ε} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hsmooth⟩
      exact ⟨hp, (smoothShifted_iff_greatestPrimeFactor hε.le hp).mp hsmooth⟩
    · rintro ⟨hp, hsmooth⟩
      exact ⟨hp, (smoothShifted_iff_greatestPrimeFactor hε.le hp).mpr hsmooth⟩
  apply shifted_prime_summable_implies_not_erdos_1057 ε s hε hs
  rw [summable_supportedPrimeTerm_iff_subtype]
  change Summable (fun p : ↥{p : ℕ | p.Prime ∧ p ∈ smoothShifted ε} ↦ (p.1 : ℝ) ^ (-s))
  rw [hset]
  exact hsum

/-- Sanity checks: at the threshold `ε=1/2`, the predicate is neither empty
nor the set of all primes. -/
theorem two_is_half_smoothShifted : (2 : ℕ) ∈ smoothShifted (1 / 2 : ℝ) := by
  intro q hq hqd
  have hqone : q ∣ 1 := by simpa using hqd
  exact (hq.not_dvd_one hqone).elim

theorem three_is_not_half_smoothShifted : (3 : ℕ) ∉ smoothShifted (1 / 2 : ℝ) := by
  intro h
  have hs := h 2 (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at hs
  rw [← Real.sqrt_eq_rpow] at hs
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz : 0 ≤ Real.sqrt (3 : ℝ) := Real.sqrt_nonneg _
  nlinarith

theorem five_is_half_smoothShifted : (5 : ℕ) ∈ smoothShifted (1 / 2 : ℝ) := by
  intro q hq hqd
  have hpow : q ∣ 2 ^ 2 := by simpa using hqd
  have hd : q ∣ 2 := hq.dvd_of_dvd_pow hpow
  have hqe : q = 2 := (Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp hd |>.resolve_left hq.ne_one
  subst q
  norm_num only [Nat.cast_ofNat]
  rw [← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hz : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg _
  nlinarith

#print axioms three_is_not_half_smoothShifted
#print axioms five_is_half_smoothShifted
#print axioms smoothShifted_iff_greatestPrimeFactor
#print axioms summable_Pplus_shifted_primes_refutes_spec
#print axioms heavySupported_card_le
#print axioms counting_le_split_of_summable
#print axioms crtCandidates_card_le
#print axioms labeledWeight_sum_le_product
#print axioms rough_fiber_sum_le
#print axioms rough_labeled_euler_bound
#print axioms exists_subset_prod_between
#print axioms labelModulus_dvd_sub_one
#print axioms roughMass_card_le
#print axioms smoothShift_roughMass_card_le
#print axioms eventually_counting_le_power
#print axioms fixed_power_saving_refutes_spec
#print axioms shifted_prime_summable_implies_power_saving
#print axioms shifted_prime_summable_implies_not_erdos_1057
#print axioms erdos_1057_implies_smoothShift_prime_series_diverges

end Erdos1057SmoothNecessary
