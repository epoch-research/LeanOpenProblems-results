import Submission.Kloosterman

/-!
# Rectangle counts on a modular hyperbola

Complete both intervals by additive characters. In the error term at least one frequency
is nonzero, so we can charge the gcd loss in the Kloosterman bound to just one of the
two interval sums. Grouping its frequencies by gcd costs one divisor factor.
-/

noncomputable section
namespace E821

open Finset

namespace KloostRect

variable {n : ℕ} [NeZero n]

/-- Normalized Fourier coefficient of the multiset of residues of `s`. -/
private def coeff (s : Finset ℕ) (a : ZMod n) : ℂ :=
  (∑ i ∈ s, ZMod.stdAddChar (-(i • a))) / (n : ℂ)

private lemma coeff_zero (s : Finset ℕ) :
    coeff s (0 : ZMod n) = (s.card : ℂ) / n := by
  simp [coeff]

private lemma norm_coeff (s : Finset ℕ) (a : ZMod n) :
    ‖coeff s a‖ = ‖∑ i ∈ s, ZMod.stdAddChar a ^ i‖ / (n : ℝ) := by
  simp only [coeff, norm_div, Complex.norm_natCast, AddChar.map_neg_eq_conj,
    AddChar.map_nsmul_eq_pow, ← map_sum, Complex.norm_conj]

private lemma norm_coeff_neg (s : Finset ℕ) (a : ZMod n) :
    ‖coeff s (-a)‖ = ‖coeff s a‖ := by
  simp only [norm_coeff, AddChar.map_neg_eq_conj, ← map_pow, ← map_sum, Complex.norm_conj]

open Real in
private lemma chord (a : ZMod n) (ha : a ≠ 0) (hle : a.val ≤ (-a).val) :
    4 * ((a.val : ℝ) / n) ≤ ‖ZMod.stdAddChar a - 1‖ := by
  let : NeZero a := ⟨ha⟩
  rw [ZMod.val_neg_of_ne_zero] at hle
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h : 2 * ((a.val : ℝ) / n) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hn, one_mul]
    exact_mod_cast (show 2 * a.val ≤ n by have := a.val_lt; omega)
  have hs := le_sin_mul (by positivity) h
  rw [show π / 2 * (2 * ((a.val : ℝ) / n)) = π * (a.val / n) by ring] at hs
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply,
    show 2 * (π : ℂ) * Complex.I * a.val / n =
        Complex.I * ↑(2 * π * (a.val / (n : ℝ))) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * π * ((a.val : ℝ) / n) / 2 = π * (a.val / n) by ring]
  exact le_trans (by linarith only [hs]) (le_abs_self _)

/-- Bound on the lower half of the frequency range by a geometric progression. -/
private lemma coeff_half (A B : ℕ) (a : ZMod n) (ha : a ≠ 0) (hle : a.val ≤ (-a).val) :
    ‖coeff (Ico A B) a‖ ≤ (a.val : ℝ)⁻¹ / 2 := by
  rw [norm_coeff]
  have hz : ‖ZMod.stdAddChar a‖ = 1 := Circle.norm_coe _
  have h : ‖∑ i ∈ Ico A B, ZMod.stdAddChar a ^ i‖ * (4 * ((a.val : ℝ) / n)) ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (chord a ha hle) (norm_nonneg _)).trans ?_
    by_cases hAB : A ≤ B
    · rw [← norm_mul, geom_sum_Ico_mul _ hAB]
      refine (norm_sub_le _ _).trans ?_
      norm_num [norm_pow, hz]
    · simp [Ico_eq_empty_of_le (le_of_not_ge hAB)]
  have hp : 0 < (a.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha))
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), ← one_div, le_div_iff₀ hp]
  apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)).mp
  convert! h using 1 <;> ring

/-- Reciprocal of one representative; zero at the zero frequency. -/
private def side (a : ZMod n) : ℝ := (a.val : ℝ)⁻¹

private lemma coeff_bound (A B : ℕ) (a : ZMod n) (ha : a ≠ 0) :
    ‖coeff (Ico A B) a‖ ≤ (side a + side (-a)) / 2 := by
  unfold side
  rcases le_total a.val (-a).val with h | h
  · exact (coeff_half A B a ha h).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · rw [← norm_coeff_neg]
    refine (coeff_half A B (-a) (neg_ne_zero.mpr ha) (by rwa [neg_neg])).trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)

/-- The reciprocal sum over any injectively indexed subset of `[0,n]`, taking `0⁻¹ = 0`. -/
private lemma sum_inv {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hi : Set.InjOn f ↑s) (hle : ∀ i ∈ s, f i ≤ n) :
    ∑ i ∈ s, (f i : ℝ)⁻¹ ≤ 1 + Real.log n := by
  calc
    _ = ∑ j ∈ s.image f, (j : ℝ)⁻¹ := (sum_image hi).symm
    _ ≤ ∑ j ∈ range (n + 1), (j : ℝ)⁻¹ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro j hj
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (hle i hi'))
    _ ≤ _ := by
      rw [sum_range_succ']
      simpa [harmonic] using harmonic_le_one_add_log n

private def wt (a : ZMod n) : ℝ := if a = 0 then 0 else (n.gcd a.val : ℝ)

omit [NeZero n] in
private lemma wt_nonneg (a : ZMod n) : 0 ≤ wt a := by unfold wt; split <;> positivity

private lemma wt_neg (a : ZMod n) : wt (-a) = wt a := by
  by_cases h : a = 0
  · simp [h]
  let : NeZero a := ⟨h⟩
  simp only [wt, if_neg h, if_neg (neg_ne_zero.mpr h), ZMod.val_neg_of_ne_zero,
    Nat.gcd_self_sub_right a.val_lt.le]

/-- On the fiber `gcd(n,a) = d`, the weight times the reciprocal is `1/(a/d)`. -/
private lemma sum_wt_side (n : ℕ) [NeZero n] :
    ∑ a : ZMod n, wt a * side a ≤ tau n * (1 + Real.log n) := by
  have hm (a : ZMod n) (_ : a ∈ (univ : Finset (ZMod n))) : n.gcd a.val ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, NeZero.ne n⟩
  rw [← sum_fiberwise_of_maps_to hm, tau, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd ↦ ?_
  let s := univ.filter fun a : ZMod n ↦ n.gcd a.val = d
  have hdiv (a : ZMod n) (ha : a ∈ s) : d * (a.val / d) = a.val := by
    apply Nat.mul_div_cancel'
    rw [← (mem_filter.mp ha).2]
    exact Nat.gcd_dvd_right _ _
  have hi : Set.InjOn (fun a : ZMod n ↦ a.val / d) ↑s := by
    intro a ha b hb hab
    apply ZMod.val_injective n
    exact (hdiv a ha).symm.trans ((congrArg (d * ·) hab).trans (hdiv b hb))
  refine le_trans ?_ (sum_inv s _ n hi (fun a _ ↦ (Nat.div_le_self _ _).trans a.val_lt.le))
  refine le_of_eq (sum_congr rfl fun a ha ↦ ?_)
  by_cases h : a = 0
  · simp [h, wt, side]
  have hdn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
  have heq : (a.val : ℝ) = d * (↑(a.val / d) : ℝ) := by exact_mod_cast (hdiv a ha).symm
  rw [wt, if_neg h, (mem_filter.mp ha).2, side, heq, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hdn, one_mul]

/-- Fold the two halves of the frequency range together for an even weight. -/
private lemma mass (A B : ℕ) (w : ZMod n → ℝ) (hw : ∀ a, 0 ≤ w a)
    (he : ∀ a, w (-a) = w a) :
    ∑ a : ZMod n, w a * ‖coeff (Ico A B) a‖ ≤
      w 0 * ((Ico A B).card / (n : ℝ)) + ∑ a : ZMod n, w a * side a := by
  let f (a : ZMod n) := w a * side a
  calc
    _ ≤ ∑ a : ZMod n, ((if a = 0 then w 0 * ((Ico A B).card / (n : ℝ)) else 0) +
          (f a + f (-a)) / 2) := by
      refine sum_le_sum fun a _ ↦ ?_
      by_cases ha : a = 0
      · simp [ha, f, side, coeff_zero]
      rw [if_neg ha, zero_add]
      simpa only [f, he, ← mul_add, mul_div_assoc] using
        mul_le_mul_of_nonneg_left (coeff_bound A B a ha) (hw a)
    _ = _ := by
      have hs : ∑ a : ZMod n, f (-a) = ∑ a : ZMod n, f a := Equiv.sum_comp (Equiv.neg _) f
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _), ← sum_div, sum_add_distrib,
        hs, add_self_div_two]

private lemma mass_one (n : ℕ) [NeZero n] (A B : ℕ) :
    ∑ a : ZMod n, ‖coeff (Ico A B) a‖ ≤
      (1 + Real.log n) * (1 + (Ico A B).card / (n : ℝ)) := by
  have h := mass A B (fun _ : ZMod n ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ rfl)
  simp only [one_mul] at h
  refine h.trans ?_
  rw [mul_add, mul_one, add_comm]
  refine add_le_add ?_ (le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_right (Real.log_natCast_nonneg n)))
  exact sum_inv univ ZMod.val n (ZMod.val_injective n).injOn (fun a _ ↦ a.val_lt.le)

private lemma mass_wt (n : ℕ) [NeZero n] (A B : ℕ) :
    ∑ a : ZMod n, wt a * ‖coeff (Ico A B) a‖ ≤ tau n * (1 + Real.log n) := by
  have h := mass A B (wt (n := n)) wt_nonneg wt_neg
  rw [show wt (0 : ZMod n) = 0 by simp [wt], zero_mul, zero_add] at h
  exact h.trans (sum_wt_side n)

/-- Orthogonality recovers the multiplicity of each residue, even for long intervals. -/
private lemma inversion (s : Finset ℕ) (x : ZMod n) :
    ∑ a : ZMod n, coeff s a * ZMod.stdAddChar (a * x) =
      ∑ i ∈ s, if (i : ZMod n) = x then (1 : ℂ) else 0 := by
  simp only [coeff, div_mul_eq_mul_div, sum_mul, ← sum_div]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  have h (a : ZMod n) : -(i • a) + a * x = a * (x - i) := by rw [nsmul_eq_mul]; ring
  simp only [← AddChar.map_add_eq_mul, h, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n),
    ZMod.card, sub_eq_zero]
  by_cases hi : (i : ZMod n) = x
  · simp [hi, NeZero.ne n]
  · simp [hi, Ne.symm hi]

/-- The residue pairs on the hyperbola are exactly `(x,u/x)` for units `x`. -/
private lemma graph (u i j : ℕ) (hu : Nat.Coprime u n) :
    ∑ x : (ZMod n)ˣ, (if (i : ZMod n) = ↑x then (1 : ℂ) else 0) *
      (if (j : ZMod n) = (u : ZMod n) * ↑x⁻¹ then 1 else 0) =
        if i * j ≡ u [MOD n] then 1 else 0 := by
  simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
  by_cases hi : IsUnit (i : ZMod n)
  · obtain ⟨x, hx⟩ := hi
    simp only [← hx, Units.val_inj, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
    have he : (j : ZMod n) = (u : ZMod n) * ↑x⁻¹ ↔ (x : ZMod n) * j = u := by
      rw [mul_comm (u : ZMod n)]
      constructor
      · intro h; rw [h, Units.mul_inv_cancel_left]
      · intro h; rw [← h, Units.inv_mul_cancel_left]
    simp only [he]
  · have h : (i : ZMod n) * j ≠ u := by
      intro h'
      apply hi
      apply isUnit_of_mul_isUnit_left (y := (j : ZMod n))
      rwa [h', ZMod.isUnit_iff_coprime]
    rw [if_neg h]
    refine sum_eq_zero fun x _ ↦ ?_
    rw [if_neg (show (i : ZMod n) ≠ ↑x from fun e ↦ hi ⟨x, e.symm⟩), zero_mul]

private def klSum (u : ℕ) (a b : ZMod n) : ℂ :=
  ∑ x : (ZMod n)ˣ, ZMod.stdAddChar (a * (x : ZMod n) + b * ((u : ZMod n) * (↑x⁻¹ : ZMod n)))

private lemma expansion (s t : Finset ℕ) (u : ℕ) (hu : Nat.Coprime u n) :
    ∑ a : ZMod n, ∑ b : ZMod n, coeff s a * coeff t b * klSum u a b =
      (#{p ∈ s ×ˢ t | p.1 * p.2 ≡ u [MOD n]} : ℂ) := by
  calc
    _ = ∑ x : (ZMod n)ˣ, (∑ a : ZMod n, coeff s a * ZMod.stdAddChar (a * (x : ZMod n))) *
        ∑ b : ZMod n, coeff t b * ZMod.stdAddChar (b * ((u : ZMod n) * (↑x⁻¹ : ZMod n))) := by
      conv_lhs => simp only [klSum, mul_sum]
      rw [← sum_product', sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_product, sum_mul_sum]
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
      rw [AddChar.map_add_eq_mul]
      ring
    _ = _ := by
      simp only [inversion, sum_mul_sum, ← sum_product' s t]
      rw [sum_comm, ← sum_boole]
      exact sum_congr rfl fun p _ ↦ graph u p.1 p.2 hu

private def err (u : ℕ) (a b : ZMod n) : ℂ :=
  klSum u a b - if b = 0 then (if a = 0 then (n.totient : ℂ) else 0) else 0

/-- Removing the zero pair of frequencies subtracts exactly the expected count. -/
private lemma error_identity (s t : Finset ℕ) (u : ℕ) (hu : Nat.Coprime u n) :
    ‖∑ a : ZMod n, ∑ b : ZMod n, coeff s a * coeff t b * err u a b‖ =
      |(#{p ∈ s ×ˢ t | p.1 * p.2 ≡ u [MOD n]} : ℝ) -
        (n.totient : ℝ) / (n : ℝ) ^ 2 * ((s.card : ℝ) * t.card)| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  simp only [err, mul_sub, sum_sub_distrib, expansion s t u hu, mul_ite, mul_zero,
    Fintype.sum_ite_eq', coeff_zero]
  push_cast
  ring

/-- Off the origin one of the two ordinary gcds absorbs the fourth-root loss.
The multiplier `u` does not change the gcd of the second frequency. -/
private lemma gcd_bound (u : ℕ) (hu : Nat.Coprime u n) (a b : ZMod n)
    (h : a ≠ 0 ∨ b ≠ 0) :
    (n.gcd (a.val.gcd (b.val * u)) : ℝ) ^ ((1 : ℝ) / 4) ≤ wt a + wt b := by
  have hp (m : ℕ) : 0 < n.gcd m := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
  refine (Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr (hp _)) (by norm_num)).trans ?_
  rcases h with ha | hb
  · refine le_add_of_le_of_nonneg ?_ (wt_nonneg _)
    rw [wt, if_neg ha, Nat.cast_le]
    exact Nat.le_of_dvd (hp _) (Nat.gcd_dvd_gcd_of_dvd_right n (Nat.gcd_dvd_left _ _))
  · rw [add_comm]
    refine le_add_of_le_of_nonneg ?_ (wt_nonneg _)
    rw [wt, if_neg hb, Nat.cast_le]
    have he : n.gcd (b.val * u) = n.gcd b.val := by
      rw [Nat.gcd_comm, hu.gcd_mul_right_cancel, Nat.gcd_comm]
    rw [← he]
    exact Nat.le_of_dvd (hp _) (Nat.gcd_dvd_gcd_of_dvd_right n (Nat.gcd_dvd_right _ _))

private lemma err_bound (ho : Odd n) (u : ℕ) (hu : Nat.Coprime u n) (a b : ZMod n) :
    ‖err u a b‖ ≤ 4 * (n : ℝ) ^ ((3 : ℝ) / 4) * tau n * (wt a + wt b) := by
  by_cases h : a = 0 ∧ b = 0
  · simp [err, klSum, h.1, h.2, wt, ZMod.card_units_eq_totient]
  have h' : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp h
  have he : err u a b = klSum u a b := by
    rcases h' with ha | hb
    · simp [err, ha]
    · simp [err, hb]
  rw [he]
  have ht := tau_nonneg n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (gcd_bound u hu a b h') (by positivity))
  simpa only [klSum, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc] using
    kloost n ho a.val (b.val * u)

private lemma sum_err (ho : Odd n) (u : ℕ) (hu : Nat.Coprime u n) (s t : Finset ℕ) :
    ‖∑ a : ZMod n, ∑ b : ZMod n, coeff s a * coeff t b * err u a b‖ ≤
      4 * (n : ℝ) ^ ((3 : ℝ) / 4) * tau n *
        ((∑ a : ZMod n, wt a * ‖coeff s a‖) * (∑ b : ZMod n, ‖coeff t b‖) +
         (∑ a : ZMod n, ‖coeff s a‖) * (∑ b : ZMod n, wt b * ‖coeff t b‖)) := by
  rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_)
  rw [← sum_add_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
  rw [norm_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left (err_bound ho u hu a b) (by positivity)).trans_eq ?_
  ring

end KloostRect

open KloostRect in
/-- For an odd modulus and a unit right-hand side, count pairs of natural numbers
on the modular hyperbola in a half-open rectangle. Neither interval needs to be
contained in a single period. -/
theorem kloost_rect (n : ℕ) (ho : Odd n) (u : ℕ) (hu : Nat.Coprime u n) (A B C D : ℕ) :
    |(#{p ∈ Ico A B ×ˢ Ico C D | p.1 * p.2 ≡ u [MOD n]} : ℝ) -
      (n.totient : ℝ) / (n : ℝ) ^ 2 * (((Ico A B).card : ℝ) * (Ico C D).card)| ≤
      8 * (n : ℝ) ^ ((3 : ℝ) / 4) * tau n ^ 2 * (1 + Real.log n) ^ 2 *
        (1 + (Ico A B).card / (n : ℝ)) * (1 + (Ico C D).card / (n : ℝ)) := by
  let : NeZero n := ⟨ho.pos.ne'⟩
  have ht := tau_nonneg n
  have hl := Real.log_natCast_nonneg n
  have hw (i j : ℕ) : ∑ a : ZMod n, wt a * ‖coeff (Ico i j) a‖ ≤
      tau n * (1 + Real.log n) * (1 + (Ico i j).card / (n : ℝ)) :=
    (mass_wt n i j).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity)))
  have h := add_le_add
    (mul_le_mul (hw A B) (mass_one n C D) (by positivity) (by positivity))
    (mul_le_mul (mass_one n A B) (hw C D)
      (sum_nonneg fun a _ ↦ mul_nonneg (wt_nonneg a) (norm_nonneg _)) (by positivity))
  rw [← error_identity _ _ u hu]
  refine (sum_err ho u hu _ _).trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)
  ring

end E821
