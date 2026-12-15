import Mathlib

/-!
# Divisor switching into a deep middle band

This file proves finite, injective divisor-switching inequalities.  It does not
assume the admitted specification, any sieve theorem, or any asymptotic.
The factors of the complementary divisor need not be coprime to the original
divisor.  The analytic selection of such factors is a separate question.
-/

open Finset

namespace Erdos975DeepSwitch975

/-- Divisors whose two factors both exceed `n`, and whose first factor is
strictly beyond the deeper cutoff `n * r`. -/
def deepMiddle (m n r : ℕ) : Finset ℕ :=
  m.divisors.filter (fun a => n * r < a ∧ n * a < m)

/-- A divisor `b` of `q` can be switched from `q` to the other side of the
factorization `q * h * w`, provided the displayed strict inequalities hold. -/
def switchSources (q h w n r : ℕ) : Finset ℕ :=
  q.divisors.filter (fun b => n < b * w ∧ n * r * b < q * h)

/-- Switching `b` sends it injectively to `(q / b) * h` in the deeper middle.
The product identity is exact even when the factors have a common prime. -/
theorem switch_sources_card_le_deep_middle
    (q h w n r : ℕ) (hq : 0 < q) (hh : 0 < h) (hw : 0 < w) :
    (switchSources q h w n r).card ≤ (deepMiddle (q * h * w) n r).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun b : ℕ => (q / b) * h)
  · intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hbdvd : b ∣ q := (Nat.mem_divisors.mp hb'.1).1
    have hbpos : 0 < b := Nat.pos_of_mem_divisors hb'.1
    have hcpos : 0 < q / b := Nat.div_pos (Nat.le_of_dvd hq hbdvd) hbpos
    have hfac : q / b * b = q := Nat.div_mul_cancel hbdvd
    have hfac2 : (q / b * h) * b = q * h := by
      calc
        (q / b * h) * b = (q / b * b) * h := by ring
        _ = q * h := by rw [hfac]
    have hmul : (q / b * h) * (b * w) = q * h * w := by
      calc
        (q / b * h) * (b * w) = (q / b * b) * h * w := by ring
        _ = q * h * w := by rw [hfac]
    have hdiv : q / b * h ∣ q * h * w := ⟨b * w, hmul.symm⟩
    have hQpos : 0 < q / b * h := Nat.mul_pos hcpos hh
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hdiv, by positivity⟩, ?_, ?_⟩
    · have hs := hb'.2.2
      rw [← hfac2] at hs
      exact Nat.lt_of_mul_lt_mul_right hs
    · have hs := Nat.mul_lt_mul_of_pos_left hb'.2.1 hQpos
      rw [hmul] at hs
      simpa [Nat.mul_comm] using hs
  · intro b hb c hc heq
    have hb' := Finset.mem_filter.mp hb
    have hc' := Finset.mem_filter.mp hc
    have hbdvd : b ∣ q := (Nat.mem_divisors.mp hb'.1).1
    have hcdvd : c ∣ q := (Nat.mem_divisors.mp hc'.1).1
    have hbpos : 0 < b := Nat.pos_of_mem_divisors hb'.1
    have hquotpos : 0 < q / b := Nat.div_pos (Nat.le_of_dvd hq hbdvd) hbpos
    have hquot : q / b = q / c := Nat.eq_of_mul_eq_mul_right hh heq
    have hfacb : q / b * b = q := Nat.div_mul_cancel hbdvd
    have hfacc : q / c * c = q := Nat.div_mul_cancel hcdvd
    rw [← hquot] at hfacc
    exact Nat.eq_of_mul_eq_mul_left hquotpos (hfacb.trans hfacc.symm)

/-- A simpler source family: small divisors of `q` whose new complementary
factor is already larger than the input. -/
def boundedSources (q w n B : ℕ) : Finset ℕ :=
  q.divisors.filter (fun b => b ≤ B ∧ n < b * w)

/-- If `h` is at least `r * B` and `q > n`, every bounded source is
switchable into the band beyond `n * r`. -/
theorem bounded_sources_card_le_deep_middle
    (q h w n r B : ℕ) (hq : 0 < q) (hh : 0 < h) (hw : 0 < w)
    (hnq : n < q) (hlarge : r * B ≤ h) :
    (boundedSources q w n B).card ≤ (deepMiddle (q * h * w) n r).card := by
  calc
    (boundedSources q w n B).card ≤ (switchSources q h w n r).card := by
      apply Finset.card_le_card
      intro b hb
      have hb' := Finset.mem_filter.mp hb
      apply Finset.mem_filter.mpr
      refine ⟨hb'.1, hb'.2.2, ?_⟩
      calc
        n * r * b ≤ n * r * B := Nat.mul_le_mul_left (n * r) hb'.2.1
        _ = n * (r * B) := by ring
        _ ≤ n * h := Nat.mul_le_mul_left n hlarge
        _ < q * h := Nat.mul_lt_mul_of_pos_right hnq hh
    _ ≤ (deepMiddle (q * h * w) n r).card :=
      switch_sources_card_le_deep_middle q h w n r hq hh hw

/-- Every divisor of a small factor `s | q` above a fixed threshold is a
bounded source.  Thus the deep middle contains at least `tau(s) - (t+1)`
distinct divisors. -/
theorem deep_middle_card_lower_from_small_factor
    (q h w n r B s t : ℕ) (hq : 0 < q) (hh : 0 < h) (hw : 0 < w)
    (hs : 0 < s) (hnq : n < q) (hlarge : r * B ≤ h)
    (hsq : s ∣ q) (hsB : s ≤ B) (hbelow : n ≤ t * w) :
    s.divisors.card - (t + 1) ≤ (deepMiddle (q * h * w) n r).card := by
  classical
  have hsub : s.divisors.filter (fun b => t < b) ⊆ boundedSources q w n B := by
    intro b hb
    have hb' := Finset.mem_filter.mp hb
    have hbs : b ∣ s := (Nat.mem_divisors.mp hb'.1).1
    have hbq : b ∣ q := dvd_trans hbs hsq
    have hbB : b ≤ B := (Nat.le_of_dvd hs hbs).trans hsB
    have hbw : n < b * w := by
      have htw := Nat.mul_lt_mul_of_pos_right hb'.2 hw
      omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hbq, by omega⟩, hbB, hbw⟩
  have hsmall : (s.divisors.filter (fun b => ¬t < b)).card ≤ t + 1 := by
    calc
      (s.divisors.filter (fun b => ¬t < b)).card ≤ (Finset.range (t + 1)).card := by
        apply Finset.card_le_card
        intro b hb
        have hb' := Finset.mem_filter.mp hb
        apply Finset.mem_range.mpr
        omega
      _ = t + 1 := Finset.card_range _
  have hsplit := Finset.card_filter_add_card_filter_not (s := s.divisors) (fun b => t < b)
  have hcard := Finset.card_le_card hsub
  have hdeep := bounded_sources_card_le_deep_middle q h w n r B hq hh hw hnq hlarge
  omega

#print axioms switch_sources_card_le_deep_middle
#print axioms bounded_sources_card_le_deep_middle
#print axioms deep_middle_card_lower_from_small_factor

end Erdos975DeepSwitch975
