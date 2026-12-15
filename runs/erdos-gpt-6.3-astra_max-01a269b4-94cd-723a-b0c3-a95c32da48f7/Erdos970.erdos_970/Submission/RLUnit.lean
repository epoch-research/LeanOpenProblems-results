import Submission.Base
import Submission.RLargeDef
import Submission.Col

/-!
# Variation of the complete period over units

Inverting the unit `r` modulo `M = V*d` changes the congruence for `w` into
`a*η + w ≡ 0`, with `a` again ranging over units. Expand coprimality by Möbius
inversion. For each divisor `h` of `M` this leaves the fibres of the map
`a ↦ -a*η` on the multiples of `h` modulo `M`. Its image consists of the
multiples of `gcd(M,h*η)` and all nonempty fibres are translates of the zero
fibre. We only need an upper bound for the latter: every element is divisible
by `V`, so there are at most `d` choices.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {M V d h r : ℕ} {η x y z : ℤ}

/-! ### Inverting units and interchanging the two counts -/

private def unitHits (M : ℕ) (x y : ℤ) :=
  (range M).filter fun r : ℕ ↦ r.Coprime M ∧ (M:ℤ) ∣ r*x + y

private def invRep (M r : ℕ) : ℕ := (r⁻¹ : ZMod M).val

private lemma invRep_spec (hr : r.Coprime M) :
    (invRep M r).Coprime M ∧ invRep M r * r ≡ 1 [MOD M] := by
  have hi : invRep M r * r ≡ 1 [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
    exact ZMod.val_inv_mul hr
  exact ⟨Nat.coprime_of_mul_modEq_one r hi, hi⟩

private lemma invRep_invol [NeZero M] (hr : r ∈ unitHits M x y) :
    invRep M (invRep M r) = r := by
  obtain ⟨hrM, hc, _⟩ := mem_filter.mp hr
  obtain ⟨hci, hi⟩ := invRep_spec hc
  rw [mul_comm] at hi
  have h := (invRep_spec hci).2.trans hi.symm
  exact (h.cancel_right_of_coprime hci.symm).eq_of_lt_of_lt (ZMod.val_lt _) (mem_range.mp hrM)

private lemma invRep_hit [NeZero M] (hr : r ∈ unitHits M x y) :
    invRep M r ∈ unitHits M y x := by
  obtain ⟨_, hc, hd⟩ := mem_filter.mp hr
  obtain ⟨hci, hi⟩ := invRep_spec hc
  refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), hci, ?_⟩
  have he := Int.natCast_modEq_iff.mpr hi
  rw [Nat.cast_mul, Nat.cast_one] at he
  have hmul := dvd_mul_of_dvd_right hd (invRep M r : ℤ)
  rw [mul_add, ← mul_assoc, add_comm] at hmul
  simpa only [one_mul] using
    ((he.mul_right x).add_left ((invRep M r:ℤ)*y)).dvd_iff.mp hmul

private lemma unitHits_swap (hM : 0 < M) (x y : ℤ) :
    (unitHits M x y).card = (unitHits M y x).card := by
  let : NeZero M := ⟨hM.ne'⟩
  exact card_bij' (fun r _ ↦ invRep M r) (fun r _ ↦ invRep M r)
    (fun _ hr ↦ invRep_hit hr) (fun _ hr ↦ invRep_hit hr)
    (fun _ hr ↦ invRep_invol hr) (fun _ hr ↦ invRep_invol hr)

/-- A unit can read at most one integer of a length-`V` window. -/
private lemma unique_read {s w u : ℤ} (hc : r.Coprime (V*d))
    (hw : w ∈ Ico s (s + (V:ℤ))) (hu : u ∈ Ico s (s + (V:ℤ)))
    (hw' : ((V*d:ℕ):ℤ) ∣ r*w + η) (hu' : ((V*d:ℕ):ℤ) ∣ r*u + η) : u = w := by
  have hdiff := dvd_sub hw' hu'
  rw [add_sub_add_right_eq_sub, ← mul_sub] at hdiff
  have he : u ≡ w [ZMOD ((V*d:ℕ):ℤ)] :=
    Int.modEq_iff_dvd.mpr (hc.symm.isCoprime.dvd_of_dvd_mul_left hdiff)
  have hv := he.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_right V d))
  have he' := (hv.sub_right s).eq
  rw [mem_Ico] at hw hu
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at he'
  omega

private lemma periodSum_units (hM : 0 < V*d) (η s : ℤ) :
    periodSum η V d s = ∑ w ∈ Ico s (s + (V:ℤ)), ((unitHits (V*d) η w).card:ℝ) := by
  simp_rw [unitHits_swap hM η]
  simp only [periodSum, unitHits, natCast_card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases hr : reads η V d r s
  · rw [if_pos hr]
    obtain ⟨hc, w, hw, hw'⟩ := hr
    rw [sum_eq_single_of_mem w hw]
    · rw [if_pos ⟨hc, hw'⟩]
    · intro u hu hne
      exact if_neg fun h ↦ hne (unique_read hc hw hu hw' h.2)
  · rw [if_neg hr]
    symm
    exact sum_eq_zero fun w hw ↦ if_neg fun h ↦ hr ⟨h.1, w, hw, h.2⟩

/-! ### Möbius expansion of the unit condition -/

private def hits (M h : ℕ) (x y : ℤ) :=
  (range M).filter fun a : ℕ ↦ h ∣ a ∧ (M:ℤ) ∣ a*x + y

private lemma unit_indicator (hM : 0 < M) (a : ℕ) :
    (∑ h ∈ M.divisors with h ∣ a, (μ h:ℝ)) = if a.Coprime M then 1 else 0 := by
  have he : M.divisors.filter (· ∣ a) = (a.gcd M).divisors := by
    ext h
    simp [Nat.dvd_gcd_iff, hM.ne', (Nat.gcd_pos_of_pos_right a hM).ne', and_comm]
  rw [he]
  have hμ := congrArg (fun f : ArithmeticFunction ℝ ↦ f (a.gcd M))
    (coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [coe_mul_zeta_apply, intCoe_apply, ArithmeticFunction.one_apply,
    Nat.coprime_iff_gcd_eq_one] using hμ

private lemma unitHits_expand (hM : 0 < M) (x y : ℤ) :
    ((unitHits M x y).card:ℝ) = ∑ h ∈ M.divisors, (μ h:ℝ) * ((hits M h x y).card:ℝ) := by
  simp only [unitHits, hits, natCast_card_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases ha : (M:ℤ) ∣ a*x + y
  · simp only [ha, and_true, mul_ite, mul_one, mul_zero]
    rw [← sum_filter, unit_indicator hM]
  · simp [ha]

/-! ### Uniform fibres after restricting to multiples of `h` -/

private def spacing (M h : ℕ) (x : ℤ) : ℕ := Int.gcd M (h*x)

/-- Move from the fibre at `y` to the one at `z` by adding a suitable multiple
of `h`, then reducing modulo `M`. This is injective on representatives. -/
private lemma hits_shift_le (hM : 0 < M) (hh : h ∣ M)
    (hyz : (spacing M h x:ℤ) ∣ y - z) :
    (hits M h x y).card ≤ (hits M h x z).card := by
  -- Bézout gives the translation δ with δ*x ≡ y-z.
  obtain ⟨k, hk⟩ := hyz
  let δ := (h:ℤ) * (Int.gcdB M (h*x) * k)
  have hδ : (h:ℤ) ∣ δ := dvd_mul_right _ _
  have hcon : (M:ℤ) ∣ δ*x + (z-y) := by
    refine ⟨-(Int.gcdA M (h*x) * k), ?_⟩
    rw [spacing, Int.gcd_eq_gcd_ab] at hk
    dsimp only [δ]
    linear_combination -hk
  choose f hf hf' using fun a : ℕ ↦
    Int.existsUnique_equiv_nat ((a:ℤ) + δ) (Int.natCast_pos.mpr hM)
  refine card_le_card_of_injOn f ?_ ?_
  · intro a ha
    obtain ⟨_, hha, hax⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_range.mpr (Int.ofNat_lt.mp (hf a)), ?_, ?_⟩
    · apply Int.natCast_dvd_natCast.mp
      exact ((hf' a).of_dvd (Int.natCast_dvd_natCast.mpr hh)).dvd_iff.mpr
        (dvd_add (Int.natCast_dvd_natCast.mpr hha) hδ)
    · apply (((hf' a).mul_right x).add_right z).dvd_iff.mpr
      rw [show ((a:ℤ) + δ)*x + z = ((a:ℤ)*x + y) + (δ*x + (z-y)) by ring]
      exact dvd_add hax hcon
  · intro a ha b hb he
    have ha' := hf' a
    rw [he] at ha'
    have hab := (ha'.symm.trans (hf' b)).add_right_cancel' δ
    exact (Int.natCast_modEq_iff.mp hab).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)

/-- The image criterion is divisibility by `spacing`, and on that image we
can count the zero fibre instead. -/
private lemma hits_card (hM : 0 < M) (hh : h ∣ M) (x y : ℤ) :
    ((hits M h x y).card:ℝ) =
      if (spacing M h x:ℤ) ∣ y then ((hits M h x 0).card:ℝ) else 0 := by
  split
  next hy =>
    apply congrArg Nat.cast
    exact le_antisymm (hits_shift_le hM hh (by simpa using hy))
      (hits_shift_le hM hh (by simpa using hy))
  next hy =>
    have hempty : hits M h x y = ∅ := by
      apply filter_eq_empty_iff.mpr
      rintro a _ ⟨ha, hax⟩
      have hd : (spacing M h x:ℤ) ∣ (a:ℤ)*x := by
        obtain ⟨i, rfl⟩ := ha
        rw [Nat.cast_mul, mul_right_comm]
        exact dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _
      exact hy ((dvd_add_right hd).mp ((Int.gcd_dvd_left _ _).trans hax))
    rw [hempty, card_empty, Nat.cast_zero]

/-- Since `η` is coprime to `V`, the kernel here is contained in the `d`
multiples of `V` in the period. -/
private lemma hits_zero_le (hV : 0 < V) (hc : V.Coprime η.natAbs) (h d : ℕ) :
    ((hits (V*d) h η 0).card:ℝ) ≤ d := by
  have hdiv (a : ℕ) (ha : a ∈ hits (V*d) h η 0) : V ∣ a := by
    have hd := (mem_filter.mp ha).2.2
    rw [add_zero, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hd
    exact hc.dvd_of_dvd_mul_right ((dvd_mul_right V d).trans hd)
  apply Nat.cast_le.mpr
  calc
    _ ≤ (range d).card := by
      refine card_le_card_of_injOn (fun a ↦ a / V) ?_ ?_
      · intro a ha
        apply mem_range.mpr
        rw [Nat.div_lt_iff_lt_mul hV, mul_comm d V]
        exact mem_range.mp (mem_filter.mp ha).1
      · intro a ha b hb he
        exact (Nat.div_mul_cancel (hdiv a ha)).symm.trans
          ((congrArg (· * V) he).trans (Nat.div_mul_cancel (hdiv b hb)))
    _ = d := card_range _

/-! ### Translating the window and summing the errors -/

/-- The bijection `n ↦ n - (1-s)` identifies `[1,V]` with `[s,s+V)`;
this lets us use the usual progression count, including for negative `s`. -/
private lemma window_count (s : ℤ) (V g : ℕ) :
    (((Ico s (s + (V:ℤ))).filter fun w ↦ (g:ℤ) ∣ w).card:ℝ) =
      countMod V (1-s) g := by
  rw [countMod, seg, Nat.floor_natCast]
  apply congrArg Nat.cast
  symm
  refine card_bij (fun n _ ↦ (n:ℤ) - (1-s)) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    rw [mem_Ioc] at hn
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), hd⟩
  · intro n _ m _ he
    exact Int.ofNat_inj.mp (sub_left_inj.mp he)
  · intro w hw
    obtain ⟨hw, hd⟩ := mem_filter.mp hw
    rw [mem_Ico] at hw
    have he : ((w + (1-s)).toNat:ℤ) - (1-s) = w := by omega
    refine ⟨(w + (1-s)).toNat, mem_filter.mpr ⟨mem_Ioc.mpr (by omega), ?_⟩, he⟩
    rwa [he]

private lemma periodSum_expand (hM : 0 < V*d) (η s : ℤ) :
    periodSum η V d s = ∑ h ∈ (V*d).divisors, (μ h:ℝ) *
      (countMod V (1-s) (spacing (V*d) h η) * ((hits (V*d) h η 0).card:ℝ)) := by
  rw [periodSum_units hM]
  simp_rw [unitHits_expand hM]
  rw [sum_comm]
  refine sum_congr rfl fun h hh ↦ ?_
  rw [← mul_sum]
  rw [sum_congr rfl (fun w _ ↦ hits_card hM (Nat.dvd_of_mem_divisors hh) η w)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, window_count]

private lemma count_diff (a b : ℤ) (V : ℕ) {g : ℕ} (hg : 0 < g) :
    |countMod V a g - countMod V b g| ≤ 2 := by
  refine (abs_sub_le _ ((V:ℝ)/g) _).trans ?_
  rw [abs_sub_comm ((V:ℝ)/g)]
  exact (add_le_add (count_mod_bound (Nat.cast_nonneg V) a g hg)
    (count_mod_bound (Nat.cast_nonneg V) b g hg)).trans (by norm_num)

/-- Changing the start of the interval costs at most `2*d` per divisor of
`V*d`, more than sufficient for `UnitDiff`. -/
theorem unit_diff : UnitDiff := by
  intro η V d hV hd hc s t
  have hM := Nat.mul_pos hV hd
  rw [periodSum_expand hM, periodSum_expand hM, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _h ∈ (V*d).divisors, 2 * (d:ℝ) := by
      refine sum_le_sum fun h _ ↦ ?_
      have hμ : |(μ h:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := h)
      have hg : 0 < spacing (V*d) h η :=
        Int.gcd_pos_of_ne_zero_left _ (Int.natCast_pos.mpr hM).ne'
      rw [← mul_sub, ← sub_mul, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (hits (V*d) h η 0).card)]
      calc
        _ ≤ 1 * (2 * (d:ℝ)) :=
          mul_le_mul hμ (mul_le_mul (count_diff _ _ V hg) (hits_zero_le hV hc h d)
            (Nat.cast_nonneg _) (by norm_num)) (by positivity) zero_le_one
        _ = _ := one_mul _
    _ ≤ 4 * d * ((V*d).divisors.card:ℝ)^2 := by
      have hτ : (1:ℝ) ≤ (V*d).divisors.card := by
        exact_mod_cast (one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hM.ne'⟩ :
          1 ≤ (V*d).divisors.card)
      rw [sum_const, nsmul_eq_mul, mul_comm _ (2 * (d:ℝ)), sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
        (le_mul_of_one_le_right (Nat.cast_nonneg _) hτ) (Nat.cast_nonneg _) (by positivity)

end E970.RatCol
