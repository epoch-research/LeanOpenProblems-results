import Submission.IncDef
import Submission.Col

/-!
# A small centre for a rich line

The reduced slope controls the spacings in both coordinates. For a nonhorizontal
line the second coordinates are distinct too, so the ordinary progression count
bounds both the denominator and the absolute numerator of the slope.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Inc
open Finset

/-- Each point gives the same reduced slope when paired with the reference
point `i` (with the divisibilities trivial at `i` itself). The last equality
expresses that the scaled intercept is constant on the line. -/
private lemma reduced_slope {a : ℤ} {i j : ℕ} {B : Finset ℕ} (hij : i ≠ j)
    (hδ : ∀ d ∈ B, delta a i j d = 0) :
    ∃ q : ℚ, ∀ d ∈ B,
      ((q.den : ℤ) ∣ (d:ℤ) - i) ∧ q.num ∣ rem a i - rem a d ∧
      (q.den:ℤ) * rem a d - q.num * d = (q.den:ℤ) * rem a i - q.num * i := by
  let q := Rat.divInt (rem a i - rem a j) ((i:ℤ)-j)
  have hne : (i:ℤ) - j ≠ 0 := by omega
  refine ⟨q, ?_⟩
  intro d hd
  by_cases hid : i = d
  · subst d; simp
  have hne' : (i:ℤ) - d ≠ 0 := by omega
  have heq : q = Rat.divInt (rem a i - rem a d) ((i:ℤ)-d) :=
    (Rat.divInt_eq_divInt_iff hne hne').mpr (sub_eq_zero.mp (hδ d hd))
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, dvd_sub_comm]
    exact Rat.den_dvd _ _
  · rw [heq]
    exact Rat.num_dvd _ hne'
  · have hcross := (Rat.divInt_eq_divInt_iff (Int.natCast_ne_zero.mpr q.den_ne_zero)
        hne').mp ((Rat.num_divInt_den q).trans heq)
    linear_combination hcross

/-- A progression in `(0,X]` containing at least `X/J^11` distinct entries
has modulus at most `2*J^11`. The factor 2 absorbs the rounding error. -/
private lemma modulus_le {X J : ℝ} (hJ : 10 ≤ J) (hX : J^100 ≤ X)
    {B : Finset ℕ} (hN : X/J^11 ≤ B.card) {m : ℕ} (hm : 0 < m) (u : ℤ)
    (f : ℕ → ℕ) (hf : ∀ d ∈ B, f d ∈ seg X ∧ (m:ℤ) ∣ (f d:ℤ) - u)
    (hi : Set.InjOn f B) : (m:ℝ) ≤ 2*J^11 := by
  have hJ0 : 0 < J := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hcount : (B.card:ℝ) ≤ countMod X u m :=
    Nat.cast_le.mpr (card_le_card_of_injOn f (fun d hd ↦ mem_filter.mpr (hf d hd)) hi)
  have htwo : 2 ≤ X/J^11 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      2*J^11 ≤ J*J^11 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = J^12 := by ring
      _ ≤ X := (pow_le_pow_right₀ (by linarith : 1 ≤ J) (by decide : 12 ≤ 100)).trans hX
  have hub := (abs_le.mp (count_mod_bound hX0.le u m hm)).2
  have hdiv : X/(2*J^11) ≤ X/m := by
    rw [mul_comm, ← div_div]
    linarith only [htwo, hN, hcount, hub]
  exact (div_le_div_iff_of_pos_left hX0 (by positivity) (by positivity)).mp hdiv

/-- Reflect and translate the second coordinates to `1 - rem a d`, so they
lie in `seg X` including when the remainder is zero. -/
private lemma numerator_le {X J : ℝ} (hJ : 10 ≤ J) (hX : J^100 ≤ X)
    {B : Finset ℕ} (hB : B ⊆ seg X) (hN : X/J^11 ≤ B.card)
    {a h U : ℤ} {i V : ℕ} (hdiv : ∀ d ∈ B, h ∣ rem a i - rem a d)
    (haff : ∀ d ∈ B, (V:ℤ) * rem a d - h * d = U) : |(h:ℝ)| ≤ 2*J^11 := by
  by_cases hz : h = 0
  · rw [hz, Int.cast_zero, abs_zero]
    have : 0 < J := by linarith
    positivity
  let f (d : ℕ) := (1 - rem a d).toNat
  have hf (d) (hd : d ∈ B) : (f d:ℤ) = 1 - rem a d := by
    have := rem_le a d (mem_seg.mp (hB hd)).1
    exact Int.toNat_of_nonneg (by omega)
  have hcast : (h.natAbs:ℝ) = |(h:ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rw [← hcast]
  refine modulus_le hJ hX hN (Int.natAbs_pos.mpr hz) (1 - rem a i) f ?_ ?_
  · intro d hd
    have he := hf d hd
    obtain ⟨hd0, hdX⟩ := mem_seg.mp (hB hd)
    have ht := neg_lt_rem a d hd0
    have ht' := rem_le a d hd0
    constructor
    · exact mem_seg.mpr ⟨by omega, (Nat.cast_le.mpr (by omega)).trans hdX⟩
    · rw [he, sub_sub_sub_cancel_left, Int.natAbs_dvd]
      exact hdiv d hd
  · intro d hd e he hde
    have ht : rem a d = rem a e := by
      have heq := Int.ofNat_inj.mpr hde
      rw [hf d hd, hf e he] at heq
      omega
    have hline := (haff d hd).trans (haff e he).symm
    rw [ht] at hline
    exact Int.ofNat_inj.mp (mul_left_cancel₀ hz (by linarith only [hline]))

/-- A rich collinear set aligns with the scaled intercept. The defining pair
need not belong to the set, so evaluate the height at a point of `B`. -/
theorem line : Line := by
  intro X J hJ hX a B hB hN i j hij hδ
  have hJ0 : 0 < J := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  obtain ⟨q, hq⟩ := reduced_slope hij hδ
  let U : ℤ := (q.den:ℤ) * rem a i - q.num * i
  have hU (d) (hd : d ∈ B) : (q.den:ℤ) * rem a d - q.num * d = U := (hq d hd).2.2
  have hV : (q.den:ℝ) ≤ 2*J^11 :=
    modulus_le hJ hX hN q.den_pos i id (fun d hd ↦ ⟨hB hd, (hq d hd).1⟩) (Set.injOn_id _)
  have hh : |(q.num:ℝ)| ≤ 2*J^11 :=
    numerator_le hJ hX hB hN (fun d hd ↦ (hq d hd).2.1) hU
  have hscale : 4*J^11 ≤ J^14 := by
    calc
      _ ≤ J * J^11 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = J^12 := by ring
      _ ≤ J^14 := pow_le_pow_right₀ (by linarith) (by decide)
  refine ⟨(U, q.den), ⟨q.den_pos, ?_, ?_⟩, ?_⟩
  · change (q.den:ℝ) ≤ J^14
    linarith only [hV, hscale, Nat.cast_nonneg (α := ℝ) q.den]
  · change |(U:ℝ)| ≤ X * J^14
    have hpos : (0:ℝ) < B.card := lt_of_lt_of_le (by positivity) hN
    obtain ⟨d, hd⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    obtain ⟨hd0, hdX⟩ := mem_seg.mp (hB hd)
    have ht : |(rem a d:ℝ)| ≤ X := by
      have ht₁ : (rem a d:ℝ) ≤ 0 := by exact_mod_cast rem_le a d hd0
      have ht₂ : -(d:ℝ) < rem a d := by exact_mod_cast neg_lt_rem a d hd0
      rw [abs_of_nonpos ht₁]
      linarith
    rw [← hU d hd]
    push_cast
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    calc
      _ ≤ (2*J^11)*X + (2*J^11)*X := add_le_add
        (mul_le_mul hV ht (abs_nonneg _) (by positivity))
        (mul_le_mul hh hdX (Nat.cast_nonneg _) (by positivity))
      _ = X * (4*J^11) := by ring
      _ ≤ X * J^14 := mul_le_mul_of_nonneg_left hscale hX0.le
  · intro d hd
    change (d:ℤ) ∣ (q.den:ℤ) * a - U
    rw [← hU d hd, rem]
    exact ⟨(q.den:ℤ) * shift a d + q.num, by ring⟩

end E970.Inc
