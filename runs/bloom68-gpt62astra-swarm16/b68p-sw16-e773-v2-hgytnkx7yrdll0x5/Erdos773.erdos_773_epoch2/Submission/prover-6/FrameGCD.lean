import Submission.FrameBox

/-!
# The one-frame bad-gcd sieve for a finite box law

This is a sieve by the divisors of one fixed external integer; no independence within a
row or uniformity modulo an external large prime is assumed. Small witnesses use the CRT
residue density, large prime witnesses use only a one-coordinate quotient.
-/

noncomputable section
namespace Erdos773.FrameBox
open Finset
open scoped BigOperators

/-- If `g` is large, either a medium divisor or one sufficiently large prime witnesses it. -/
theorem exists_large_or_prime_dvd {B g : ℕ} (hB : 0 < B) (hg : B ≤ g) :
    ∃ t : ℕ, t ∣ g ∧ B ≤ t ∧ (t ≤ B^2 ∨ t.Prime) := by
  classical
  have he : ∃ t, t ∣ g ∧ B ≤ t := ⟨g, dvd_refl _, hg⟩
  let r := Nat.find he
  obtain ⟨hrg, hBr⟩ : r ∣ g ∧ B ≤ r := Nat.find_spec he
  by_cases hrB : r ≤ B^2
  · exact ⟨r, hrg, hBr, Or.inl hrB⟩
  have h1 : r ≠ 1 := by nlinarith
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd h1
  by_cases hBp : B ≤ p
  · exact ⟨p, hpr.trans hrg, hBp, Or.inr hp⟩
  have hl : r / p < r := Nat.div_lt_self (lt_of_lt_of_le hB hBr) hp.one_lt
  have hd := Nat.find_min he (m := r / p) hl
  have hrp : r / p < B := lt_of_not_ge (fun h ↦ hd ⟨(Nat.div_dvd_of_dvd hpr).trans hrg,h⟩)
  have hw := Nat.mul_le_mul hrp.le (le_of_not_ge hBp)
  rw [Nat.div_mul_cancel hpr] at hw
  exact (hrB (by simpa only [sq] using hw)).elim

/-- Actual bad rows for the absolute frame product against a fixed nonzero modulus `q`. -/
def badRows (U : Finset Row) (B q : ℕ) := U.filter (fun u ↦ B ≤ (key u).gcd q)

private theorem mul_prime_rows_le (U : Finset Row) {B H p : ℕ} (hH : 0 < H)
    (hBH : B ≤ H) (hBp : B ≤ p) (hp : p.Prime) (hbox : U ⊆ box H ×ˢ box H) :
    B * (modRows U p).card ≤ 54 * H^2 := by
  have hq : (2*H/p)*B ≤ 2*H :=
    (Nat.mul_le_mul_left _ hBp).trans (Nat.div_mul_le_self ..)
  have h1 : B*(2*H/p+1) ≤ 3*H := by nlinarith only [hq, hBH]
  calc B * _ ≤ B * (6*(2*H/p+1)*(2*H+1)) := Nat.mul_le_mul_left _ (prime_modRows_card_le U hp hbox)
       _ = 6 * (B*(2*H/p+1)) * (2*H+1) := by ring
       _ ≤ 6 * (3*H) * (3*H) := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) (by omega)
       _ = _ := by ring

private theorem card_divisor_mono {r q : ℕ} (hq : q ≠ 0) (hd : r ∣ q) :
    r.divisors.card ≤ q.divisors.card := card_le_card (Nat.divisors_subset_of_dvd hq hd)

/-- Quantitative upper bound for bad-gcd rows; the modulus `q` need not be ≤ the box radius. -/
theorem key_bad_card (U : Finset Row) {H B q : ℕ} (hB : 0 < B) (hBH : B^2 ≤ H) (hq : q ≠ 0)
    (hbox : U ⊆ box H ×ˢ box H) (hg : ∀ u ∈ U, Good u) :
    B * (badRows U B q).card ≤ 54 * H^2 * q.divisors.card^4 := by
  classical
  let R := q.divisors.filter (fun r ↦ B ≤ r ∧ (r ≤ H ∨ r.Prime))
  have hBH' : B ≤ H := by nlinarith only [hB, hBH]
  have hcov : badRows U B q ⊆ R.biUnion (modRows U) := by
    intro u hu
    obtain ⟨hU, hbig⟩ := mem_filter.mp hu
    obtain ⟨r,hrg,hBr,hr⟩ := exists_large_or_prime_dvd hB hbig
    refine mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrg.trans (Nat.gcd_dvd_right ..),hq⟩,
      hBr,hr.imp (fun h ↦ h.trans hBH) id⟩,mem_filter.mpr ⟨hU,hrg.trans (Nat.gcd_dvd_left ..)⟩⟩
  let A := 54 * H^2 * q.divisors.card^3
  have hlocal (r : ℕ) (hr : r ∈ R) : B * (modRows U r).card ≤ A := by
    obtain ⟨hr',hBr,hs | hp⟩ := mem_filter.mp hr
    · have hτ := card_divisor_mono hq (Nat.mem_divisors.mp hr').1
      calc
        _ ≤ r*(modRows U r).card := Nat.mul_le_mul_right _ hBr
        _ ≤ (2*H+r)^2 * r.divisors.card^3 := mul_modRows_card_le U (lt_of_lt_of_le hB hBr) hbox hg
        _ ≤ (3*H)^2 * q.divisors.card^3 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left hτ 3)
        _ ≤ _ := by dsimp [A]; nlinarith only [Nat.zero_le (H^2*q.divisors.card^3)]
    · apply (mul_prime_rows_le U (lt_of_lt_of_le hB hBH') hBH' hBr hp hbox).trans
      have h1 : 1 ≤ q.divisors.card := one_le_card.mpr ⟨1,Nat.one_mem_divisors.mpr hq⟩
      exact Nat.le_mul_of_pos_right _ (pow_pos h1 3)
  calc
    _ ≤ B * ∑ r ∈ R, (modRows U r).card := Nat.mul_le_mul_left B ((card_le_card hcov).trans card_biUnion_le)
    _ = ∑ r ∈ R, B*(modRows U r).card := mul_sum ..
    _ ≤ ∑ _ ∈ R, A := sum_le_sum hlocal
    _ = R.card * A := by simp
    _ ≤ q.divisors.card * A := Nat.mul_le_mul_right _ (card_filter_le ..)
    _ = _ := by dsimp [A]; ring

/-- The single-frame local mass for a real capped law on a box of radius ≤ `K*M`.
Used by `FlatOverlap.goodFourOverlap` on every `0 < t ≤ M`. -/
theorem mul_modRows_mass (U : Finset Row) {H M t : ℕ} (hM : 0 < M) (ht : 0 < t) (htM : t ≤ M)
    (hbox : U ⊆ box H ×ˢ box H) (hg : ∀ u ∈ U, Good u) (w : Row → ℝ) {K C : ℝ}
    (hK : 1 ≤ K) (hH : (H:ℝ) ≤ K*M) (hC : 0 ≤ C) (hw : ∀ u ∈ U, w u ≤ C / (M:ℝ)^2) :
    (t:ℝ) * ∑ u ∈ modRows U t, w u ≤ 9*K^2*C*(t.divisors.card:ℝ)^3 := by
  have hm : (0:ℝ)< M := by exact_mod_cast hM
  have htM' : (t:ℝ) ≤ M := by exact_mod_cast htM
  have hC' : 0 ≤ C/(M:ℝ)^2 := by positivity
  have hr := mul_modRows_card_le U ht hbox hg
  have hcard : (t:ℝ) * (modRows U t).card ≤ (2*(H:ℝ)+t)^2*(t.divisors.card:ℝ)^3 := by exact_mod_cast hr
  have hgeom : 2*(H:ℝ)+t ≤ 3*K*M := by nlinarith only [hH, htM', mul_le_mul_of_nonneg_right hK hm.le]
  calc
    _ ≤ (t:ℝ) * ((modRows U t).card * (C/(M:ℝ)^2)) := by
      gcongr; exact (sum_le_card_nsmul _ _ _ (fun u hu ↦ hw u (mem_filter.mp hu).1)).trans_eq (nsmul_eq_mul ..)
    _ = ((t:ℝ)*(modRows U t).card)*(C/(M:ℝ)^2) := by ring
    _ ≤ ((3*K*M)^2 * (t.divisors.card:ℝ)^3) * (C/(M:ℝ)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hcard.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- The real bad-gcd marginal of an arbitrary capped short-row law, for each fixed `q`. -/
theorem badRows_mass (U : Finset Row) {H B M q : ℕ} (hM : 0 < M) (hB : 0 < B)
    (hBH : B^2 ≤ H) (hq : q ≠ 0) (hbox : U ⊆ box H ×ˢ box H) (hg : ∀ u ∈ U, Good u)
    (w : Row → ℝ) {K C : ℝ} (_hK : 0 ≤ K) (hH : (H:ℝ) ≤ K*M) (hC : 0 ≤ C)
    (hw : ∀ u ∈ U, w u ≤ C / (M:ℝ)^2) :
    (∑ u ∈ badRows U B q, w u) ≤ 54*K^2*C*(q.divisors.card:ℝ)^4 / B := by
  have hm : (0:ℝ)< M := by exact_mod_cast hM
  have hb' : (0:ℝ)< B := by exact_mod_cast hB
  have hr := key_bad_card U hB hBH hq hbox hg
  have hcard : (B:ℝ) * (badRows U B q).card ≤ 54 * (H:ℝ)^2 * (q.divisors.card:ℝ)^4 := by exact_mod_cast hr
  calc
    _ ≤ (badRows U B q).card * (C/(M:ℝ)^2) := by
      exact (sum_le_card_nsmul _ _ _ (fun u hu ↦ hw u (mem_filter.mp hu).1)).trans_eq (nsmul_eq_mul ..)
    _ ≤ _ := by
      apply (le_div_iff₀ hb').mpr
      rw [mul_comm _ (B:ℝ), ← mul_assoc]
      calc
        _ ≤ (54*(K*M)^2*(q.divisors.card:ℝ)^4)*(C/(M:ℝ)^2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hcard.trans (by gcongr)
        _ = _ := by field_simp

end Erdos773.FrameBox
end
