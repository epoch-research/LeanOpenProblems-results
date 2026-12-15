import Submission.Base
import Submission.SignalDef
import Submission.Col

/-!
# From the Selberg discrepancy to a residue test

At the distinguished residue modulo `p`, centering the count on an `m`-progression
costs at most `1/p` if `p ∤ m`. We drop the multiples of `p` entirely and charge
one rounding error for each of them.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.SignalAux
open Finset

/-- Both congruences use the same translation, including for negative `u`. -/
private lemma disc_target (x : ℝ) (u : ℤ) {p m : ℕ} (hp : p.Prime) (hpm : ¬p ∣ m) :
    disc x u m p (u % (p:ℤ)).toNat = countMod x u (p*m) - countMod x u m / p := by
  have hmod (n : ℕ) : n % p = (u % (p:ℤ)).toNat ↔ (p:ℤ) ∣ (n:ℤ) - u := by
    rw [← Int.ofNat_inj, Int.natCast_mod,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_pos.mpr hp.pos).ne'), eq_comm]
    exact Int.modEq_iff_dvd
  have hcop := hp.coprime_iff_not_dvd.mpr hpm
  have hdvd (t : ℤ) : ((p*m : ℕ):ℤ) ∣ t ↔ (m:ℤ) ∣ t ∧ (p:ℤ) ∣ t := by
    simp only [Int.natCast_dvd]
    exact ⟨fun h ↦ ⟨(dvd_mul_left m p).trans h, (dvd_mul_right p m).trans h⟩,
      fun h ↦ hcop.mul_dvd_of_dvd_of_dvd h.2 h.1⟩
  unfold disc countMod
  apply congrArg (fun s : Finset ℕ ↦ (s.card:ℝ) - countMod x u m / p)
  ext n
  simp only [mem_filter, hmod, hdvd]

/-- A one-sided comparison, valid for signed weights. The second error term
pays for setting the coefficient to zero when `p ∣ m`. -/
private lemma term_le {x y T z : ℝ} {p m : ℕ} (hx : 0 ≤ x) (he : y = x/p)
    (hp : p.Prime) (hm : 0 < m) (hz : |z| ≤ T) (u : ℤ) :
    z * (countMod x u (p*m) - y/m) ≤
      (if ¬p ∣ m then z * disc x u m p (u % (p:ℤ)).toNat else 0) +
        (T/p + if p ∣ m then T else 0) := by
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  by_cases hpm : p ∣ m
  · rw [if_neg (not_not.mpr hpm), if_pos hpm, zero_add]
    have herr := count_mod_bound hx u _ (Nat.mul_pos hp.pos hm)
    rw [Nat.cast_mul, ← div_div, ← he] at herr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact ((mul_le_of_le_one_right (abs_nonneg _) herr).trans hz).trans
      (le_add_of_nonneg_left (div_nonneg ((abs_nonneg _).trans hz) hp0.le))
  · rw [if_pos hpm, if_neg hpm, add_zero, disc_target x u hp hpm,
      ← sub_le_iff_le_add', ← mul_sub, sub_sub_sub_cancel_left, he, div_right_comm x,
      ← sub_div]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_of_pos hp0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) (count_mod_bound hx u m hm)).trans hz) hp0.le

/-- Among the positive integers up to `Y`, at most `Y/p` are multiples of `p`.
Use the exact change of variables at translation zero, with no sifting. -/
private lemma multiples_le {Y : ℝ} {p : ℕ} {s : Finset ℕ} (hY : 0 ≤ Y)
    (hp : 0 < p) (hs : s ⊆ seg Y) : ((s.filter fun m ↦ p ∣ m).card:ℝ) ≤ Y/p := by
  have he : (((seg Y).filter fun m ↦ p ∣ m).card:ℝ) = ((seg (Y/p)).card:ℝ) := by
    simpa [col, clean, rem, shift, Int.natCast_dvd_natCast] using
      col_factor Y 0 p 1 0 hp (by simp)
  refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans ?_
  rw [he, ColAux.card_seg]
  exact Nat.floor_le (by positivity)

/-- Both sources of error are bounded by `y*T^(2*a+1)/p`. The choice of the
prime block lets us absorb their sum into half of the high-weight signal. -/
private lemma error_sum {T y : ℝ} {a p : ℕ} {s : Finset ℕ} (ht : 4 ≤ T) (hy : 0 < y)
    (hp : 0 < p) (hlarge : T^(2*a+3) ≤ p) (hs : s ⊆ seg (y*T^(2*a))) :
    (∑ m ∈ s, (T/p + if p ∣ m then T else 0)) ≤ y / (2*T) := by
  let Y := y*T^(2*a)
  have ht0 : 0 < T := by linarith
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hcard : (s.card:ℝ) ≤ Y := by
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [ColAux.card_seg]
    exact Nat.floor_le hY
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  calc
    _ ≤ Y * (T/p) + Y/p * T := add_le_add
      (mul_le_mul_of_nonneg_right hcard (by positivity))
      (mul_le_mul_of_nonneg_right (multiples_le hY hp hs) ht0.le)
    _ = 2*y*T^(2*a+1)/p := by dsimp [Y]; rw [pow_succ]; ring
    _ ≤ y / (2*T) := by
      rw [div_le_div_iff₀ hp0 (by positivity)]
      calc
        _ = y * (4 * T^(2*a+2)) := by rw [pow_succ T (2*a+1)]; ring
        _ ≤ y * (T * T^(2*a+2)) := by gcongr
        _ = y * T^(2*a+3) := by rw [pow_succ' T (2*a+2)]
        _ ≤ _ := mul_le_mul_of_nonneg_left hlarge hy.le

/-- Transfer the signed sum, retaining only the moduli prime to `p`. -/
lemma compare {T y x : ℝ} {a p : ℕ} {s : Finset ℕ} {v : ℕ → ℝ}
    (ht : 4 ≤ T) (hy : 0 < y) (hp : p.Prime) (he : y = x/p)
    (hlarge : T^(2*a+3) ≤ p) (hs : s ⊆ seg (y*T^(2*a))) (hv : ∀ m, |v m| ≤ T)
    (u : ℤ) :
    (∑ m ∈ s, v m * (countMod x u (p*m) - y/m)) ≤
      (∑ m ∈ s with ¬p ∣ m, v m * disc x u m p (u % (p:ℤ)).toNat) + y / (2*T) := by
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hx : 0 ≤ x := by rw [← (eq_div_iff hp0.ne').mp he]; positivity
  refine le_trans ?_ (add_le_add le_rfl (error_sum ht hy hp.pos hlarge hs))
  rw [sum_filter, ← sum_add_distrib]
  exact sum_le_sum fun m hm ↦ term_le hx he hp (mem_seg.mp (hs hm)).1 (hv m) u

end E970.Zip.SignalAux
