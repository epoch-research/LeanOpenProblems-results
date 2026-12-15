import Submission.Maynard.PresieveResidue

/-!
# Positive pre-sieved moments detect prime pairs

The uniform pre-sieved mass and prime-log remainders imply a detector once a
quantitatively positive finite local-main-term margin is supplied.  This
module proves that reduction and the cofinal prime-pair conclusion; it does
not assert that the required local margin exists.
-/

open Filter Finset Real
open scoped Topology BigOperators

namespace Maynard.PresieveDetector

open Maynard.MultiSieve Maynard.MultiProgressions Maynard.PrimeDetector
open Maynard.LocalMargin Maynard.Presieve Maynard.PresieveBV
open GPY.Bridge GPY.ScaleBounds

/-- Prime-log moments on the residue class are bounded by the corresponding
prime-indicator moments. -/
theorem preThetaMoments_le_log_primeMoments {k X W v : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hX : 1 ≤ X) (hshift : ∀ i, h i ≤ X) :
    (∑ i : Fin k, preThetaMoment X W v D coeff h i) ≤
      Real.log (3 * (X : ℝ)) *
        ∑ i : Fin k, primeMoment
          ((Finset.Ioc X (2 * X)).filter (fun n => n ≡ v [MOD W])) D coeff h i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  unfold preThetaMoment primeMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2
  have hb := theta_le_log_mul_indicator hX hn' (hshift i)
  have hw := sieveWeight_nonneg D coeff h n
  have hm := mul_le_mul_of_nonneg_right hb hw
  nlinarith

/-- A positive pre-sieved prime-log moment supplies more than `r` prime
coordinates in the prescribed residue class. -/
theorem more_than_r_primes_of_preThetaMoment {k r X W v : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ)
    (hX : 1 ≤ X) (hshift : ∀ i, h i ≤ X)
    (hwin : (r : ℝ) * Real.log (3 * (X : ℝ)) * preMass X W v D coeff h <
      ∑ i : Fin k, preThetaMoment X W v D coeff h i) :
    ∃ n ∈ Finset.Ioc X (2 * X), n ≡ v [MOD W] ∧
      0 < sieveWeight D coeff h n ∧
      r < (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
  let A := (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v [MOD W])
  have hL : 0 < Real.log (3 * (X : ℝ)) := by
    apply Real.log_pos
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hupper := preThetaMoments_le_log_primeMoments (W := W) (v := v) D coeff h hX hshift
  have hpos : (r : ℝ) * mass A D coeff h < ∑ i : Fin k, primeMoment A D coeff h i := by
    apply (mul_lt_mul_iff_of_pos_left hL).mp
    change (r : ℝ) * Real.log (3 * (X : ℝ)) * mass A D coeff h < _ at hwin
    change _ ≤ Real.log (3 * (X : ℝ)) * ∑ i : Fin k, primeMoment A D coeff h i at hupper
    nlinarith
  obtain ⟨n, hn, hw, hc⟩ := more_than_r_primes_of_moment A D coeff h hpos
  have hn' := Finset.mem_filter.mp hn
  exact ⟨n, hn'.1, hn'.2, hw, hc⟩

/-- The finite pre-sieved local-main-term margin. -/
noncomputable def preLocalMargin {k : ℕ} (X W v : ℕ) (D : Finset (Fin k → ℕ))
    (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ) : ℝ :=
  (∑ i : Fin k, prePrimeMain X W v D coeff h i) -
    Real.log (3 * (X : ℝ)) * preMassMain X W v D coeff h

/-- A sufficient finite pre-sieved local margin forces the actual
prime-log detector to be positive.  The displayed local margin is an
explicit hypothesis, not an asserted asymptotic. -/
theorem eventually_preThetaMoment_of_local_margin (δ : ℝ) (hδ : 0 < δ)
    (hδq : δ < 1 / 4) (k b t w : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ (W v : ℕ) (D : Finset (Fin k → ℕ))
      (coeff : (Fin k → ℕ) → ℝ) (h : Fin k → ℕ),
      0 < W → Squarefree W → (W : ℝ) ≤ logScale X ^ w →
      (∀ d ∈ D, ∀ j, 0 < d j) →
      (∀ d ∈ D, (∏ j, d j) ≤ level δ X) →
      (∀ d ∈ D, Squarefree (∏ j, d j)) →
      (∀ d ∈ D, Nat.Coprime W (∏ j, d j)) →
      (∀ d ∈ D, |coeff d| ≤ logScale X ^ b) →
      (∀ i, h i ≤ X) →
      (4 * (k : ℝ) + 2) * ((X : ℝ) / logScale X ^ t) <
        preLocalMargin X W v D coeff h →
      Real.log (3 * (X : ℝ)) * preMass X W v D coeff h <
        ∑ i : Fin k, preThetaMoment X W v D coeff h i := by
  have hp := eventually_preTheta_error_le δ hδ hδq k b t w
  have hm := eventually_preMass_error_le δ hδ hδq k b (t + 1) w
  filter_upwards [eventually_ge_atTop 1, hp, hm] with X hX hprime hmass
  intro W v D coeff h hW hWsf hWsize hpos hR hsq hcop hcoeff hshift hmargin
  let L := logScale X
  let V := Real.log (3 * (X : ℝ))
  let E : ℝ := (X : ℝ) / L ^ t
  let G : ℝ := (X : ℝ) / L ^ (t + 1)
  have hLp : 0 < L := by have := logScale_ge_one X; dsimp [L]; linarith
  have hV0 : 0 ≤ V := by
    dsimp [V]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (3 * X)
  have hVle : V ≤ 2 * L := log_three_le_two_logScale X hX
  have hG0 : 0 ≤ G := by dsimp [G]; positivity
  have hmasserr := hmass W v D coeff h hW hWsize hpos hR hcoeff
  have hmassle : preMass X W v D coeff h ≤ preMassMain X W v D coeff h + G := by
    have hh := (abs_le.mp hmasserr).2
    linarith
  have hmassmul : V * preMass X W v D coeff h ≤
      V * preMassMain X W v D coeff h + 2 * E := by
    have ha := mul_le_mul_of_nonneg_left hmassle hV0
    have hb := mul_le_mul_of_nonneg_right hVle hG0
    have heq : 2 * L * G = 2 * E := by
      dsimp [G, E]
      rw [pow_succ]
      field_simp
    linarith
  have hprimele : (∑ i : Fin k, prePrimeMain X W v D coeff h i) ≤
      (∑ i : Fin k, preThetaMoment X W v D coeff h i) + (k : ℝ) * (4 * E) := by
    calc
      _ ≤ ∑ i : Fin k, (preThetaMoment X W v D coeff h i + 4 * E) := by
        apply Finset.sum_le_sum
        intro i hi
        have herr := hprime W v D coeff h i hW hWsf hWsize hpos hR hsq hcop hcoeff (hshift i)
        have hlo := (abs_le.mp herr).1
        have hlo' : -(4 * E) ≤ preThetaMoment X W v D coeff h i -
            prePrimeMain X W v D coeff h i := by
          simpa only [E, L, mul_div_assoc] using hlo
        linarith
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (4 * (k : ℝ) + 2) * E <
    (∑ i : Fin k, prePrimeMain X W v D coeff h i) - V * preMassMain X W v D coeff h at hmargin
  change V * preMass X W v D coeff h < _
  nlinarith

/-- A cofinal family of explicit positive local margins supplies cofinally
many translations with two distinct prime tuple values.  The hypothesis is
precisely the missing local-main-term input. -/
theorem cofinal_prime_pairs_of_preLocalMargin {k H b t w : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hδq : δ < 1 / 4) (h : Fin k → ℕ)
    (hinj : Function.Injective h) (hshift : ∀ i, h i ≤ H)
    (hlocal : ∃ᶠ X : ℕ in atTop, ∃ (W v : ℕ) (D : Finset (Fin k → ℕ))
      (coeff : (Fin k → ℕ) → ℝ),
      0 < W ∧ Squarefree W ∧ (W : ℝ) ≤ logScale X ^ w ∧
      (∀ d ∈ D, ∀ j, 0 < d j) ∧
      (∀ d ∈ D, (∏ j, d j) ≤ level δ X) ∧
      (∀ d ∈ D, Squarefree (∏ j, d j)) ∧
      (∀ d ∈ D, Nat.Coprime W (∏ j, d j)) ∧
      (∀ d ∈ D, |coeff d| ≤ logScale X ^ b) ∧
      (4 * (k : ℝ) + 2) * ((X : ℝ) / logScale X ^ t) < preLocalMargin X W v D coeff h) :
    ∀ N : ℕ, ∃ n ≥ N, ∃ i j : Fin k, h i < h j ∧
      (n + h i).Prime ∧ (n + h j).Prime := by
  intro N
  have hevent := eventually_preThetaMoment_of_local_margin δ hδ hδq k b t w
  have hlarge : ∀ᶠ X : ℕ in atTop, max (max N H) 1 ≤ X := eventually_ge_atTop _
  obtain ⟨X, ⟨⟨W, v, D, coeff, hW, hWsf, hWsize, hp, hr, hs, hc, hb, hl⟩, hwin, hX⟩⟩ :=
    (hlocal.and_eventually (hevent.and hlarge)).exists
  have hN : N ≤ X := (le_max_left N H).trans ((le_max_left _ _).trans hX)
  have hH : H ≤ X := (le_max_right N H).trans ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := (le_max_right (max N H) 1).trans hX
  have hsh : ∀ i, h i ≤ X := fun i => (hshift i).trans hH
  have hpositive := hwin W v D coeff h hW hWsf hWsize hp hr hs hc hb hsh hl
  have hpositive' : ((1 : ℕ) : ℝ) * Real.log (3 * (X : ℝ)) * preMass X W v D coeff h <
      ∑ i : Fin k, preThetaMoment X W v D coeff h i := by simpa using hpositive
  obtain ⟨n, hn, _, _, hcard⟩ :=
    more_than_r_primes_of_preThetaMoment (r := 1) D coeff h hX1 hsh hpositive'
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard
  have hpi : (n + h i).Prime := (Finset.mem_filter.mp hi).2
  have hpj : (n + h j).Prime := (Finset.mem_filter.mp hj).2
  have hneq : h i ≠ h j := fun heq => hij (hinj heq)
  have hnN : N ≤ n := hN.trans (Finset.mem_Ioc.mp hn).1.le
  rcases lt_or_gt_of_ne hneq with hij' | hji'
  · exact ⟨n, hnN, i, j, hij', hpi, hpj⟩
  · exact ⟨n, hnN, j, i, hji', hpj, hpi⟩

#print axioms preThetaMoments_le_log_primeMoments
#print axioms more_than_r_primes_of_preThetaMoment
#print axioms eventually_preThetaMoment_of_local_margin
#print axioms cofinal_prime_pairs_of_preLocalMargin

end Maynard.PresieveDetector
