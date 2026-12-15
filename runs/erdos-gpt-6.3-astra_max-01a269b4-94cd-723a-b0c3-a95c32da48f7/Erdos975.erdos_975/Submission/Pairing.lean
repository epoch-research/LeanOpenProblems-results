import Submission.SmallMean

/-!
# Pairing divisors

The cutoff `n / 2` is eventually strictly below `√(f n)` for every
polynomial in the problem of degree at least two. We can pair the divisors
below the cutoff with their complements without any overlap.
-/

noncomputable section

open Filter Finset Real Polynomial
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975

lemma smallDiv_all {m y : ℕ} (h : m ≤ y) : smallDiv m y = σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply, smallDiv, filter_eq_self.mpr]
  intro d hd
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
    (Nat.mem_divisors.mp hd).1).trans h

lemma smallDiv_le (m y : ℕ) : smallDiv m y ≤ σ 0 m := by
  rw [ArithmeticFunction.sigma_zero_apply]
  exact card_le_card (filter_subset _ _)

private lemma smallDiv_double (m y : ℕ) :
    2 * smallDiv m y = ∑ d ∈ m.divisors,
      ((if d ≤ y then 1 else 0) + (if m / d ≤ y then 1 else 0)) := by
  rw [two_mul, smallDiv, sum_add_distrib,
    Nat.sum_div_divisors m (fun d => if d ≤ y then 1 else 0)]
  simp only [Finset.sum_boole, Nat.cast_id]

lemma sigma_zero_le_twice {m y : ℕ} (h : m ≤ y ^ 2) :
    σ 0 m ≤ 2 * smallDiv m y := by
  rw [smallDiv_double, ArithmeticFunction.sigma_zero_apply, card_eq_sum_ones]
  refine sum_le_sum fun i hi => ?_
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1
  have hl : i ≤ y ∨ m / i ≤ y := by
    by_contra! h'
    have := Nat.mul_lt_mul_of_lt_of_lt h'.1 h'.2
    rw [he, ← pow_two] at this
    exact this.not_ge h
  split_ifs <;> omega

lemma sigma_zero_decomp {m y : ℕ} (h : y ^ 2 < m) :
    σ 0 m = 2 * smallDiv m y + middleDiv m y := by
  rw [smallDiv_double, middleDiv, ArithmeticFunction.sigma_zero_apply, card_eq_sum_ones,
    card_eq_sum_ones, Finset.sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hi).1
  have hl : y < i ∨ y < m / i := by
    by_contra! h'
    have := Nat.mul_le_mul h'.1 h'.2
    rw [he, ← pow_two] at this
    exact h.not_ge this
  split_ifs <;> omega

/-- The natural number polynomial values have positive leading term. -/
lemma tends_leading {f : ℤ[X]} (hd : f.natDegree ≠ 0) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    Tendsto (fun n : ℕ => (polyVal f n : ℝ) / (n : ℝ) ^ f.natDegree) atTop
      (𝓝 (f.leadingCoeff : ℝ)) := by
  have hf : f ≠ 0 := fun e => hd (by simp [e])
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  have h := (f.map (Int.castRingHom ℝ)).div_tendsto_atTop_leadingCoeff_div_of_degree_eq
    (X ^ f.natDegree) (by rw [degree_map_eq_of_injective hinj, degree_eq_natDegree hf, degree_X_pow])
  rw [leadingCoeff_X_pow, div_one, leadingCoeff_map_of_injective hinj] at h
  refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hpos] with n hn
  simp only [Function.comp_apply, eval_natCast_map, eval_pow, eval_X, polyVal, Nat.floor_int]
  congr 1
  change (↑(f.eval (n : ℤ)) : ℝ) = _
  rw [← Int.cast_natCast (R := ℝ) (f.eval (n : ℤ)).toNat, Int.toNat_of_nonneg (by omega)]

lemma polyVal_bound {f : ℤ[X]} (hd : f.natDegree ≠ 0) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ n in atTop, polyVal f n ≤ C * n ^ f.natDegree := by
  obtain ⟨C,hC⟩ := exists_nat_gt (max (f.leadingCoeff : ℝ) 0)
  obtain ⟨hf, hC'⟩ := max_lt_iff.mp hC
  refine ⟨C, Nat.cast_pos.mp hC', ?_⟩
  filter_upwards [(tends_leading hd hpos).eventually (gt_mem_nhds hf),
    eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have he := ((div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ f.natDegree)).mp hn).le
  exact_mod_cast he

lemma half_lt_sqrt {f : ℤ[X]} (hd : 2 ≤ f.natDegree) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    ∀ᶠ n in atTop, (n / 2) ^ 2 < polyVal f n := by
  have hm := tends_leading (by omega : f.natDegree ≠ 0) hpos
  have hl : 0 ≤ (f.leadingCoeff : ℝ) := ge_of_tendsto hm (Eventually.of_forall fun n =>
    div_nonneg (Nat.cast_nonneg _) (by positivity))
  have hgn : 1 ≤ f.leadingCoeff := by
    have hne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun e => by simp [e] at hd
    have h0 : 0 ≤ f.leadingCoeff := by exact_mod_cast hl
    omega
  have hg : (1/4 : ℝ) < f.leadingCoeff := by
    have : (1 : ℝ) ≤ f.leadingCoeff := by exact_mod_cast hgn
    linarith
  filter_upwards [hm.eventually (lt_mem_nhds hg), eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hu : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ f.natDegree :=
    pow_le_pow_right₀ (by exact_mod_cast hn') hd
  have ht := (lt_div_iff₀ (show 0 < (n : ℝ) ^ f.natDegree by positivity)).mp hn
  have hb : (↑(n / 2 : ℕ) : ℝ) ≤ n / 2 := by
    simpa using (Nat.cast_div_le (m := n) (n := 2) (α := ℝ))
  have hh : (↑(n / 2 : ℕ) : ℝ) ^ 2 < (polyVal f n : ℝ) := by
    calc
      _ ≤ ((n : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hb _
      _ = (1 / 4 : ℝ) * (n : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 1 / 4)
      _ < _ := ht
  exact_mod_cast hh

private lemma sum_le_const {u v : ℕ → ℝ} (h : ∀ᶠ n in atTop, u n ≤ v n) :
    ∃ b : ℝ, ∀ᶠ N in atTop, ∑ n ∈ Iic N, u n ≤ ∑ n ∈ Iic N, v n + b := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨(∑ n ∈ Iic M, u n) - ∑ n ∈ Iic M, v n, ?_⟩
  filter_upwards [eventually_ge_atTop M] with N hN
  have hs : Iic M ⊆ Iic N := Iic_subset_Iic.mpr hN
  rw [← sum_sdiff hs (f := u), ← sum_sdiff hs (f := v)]
  rw [add_assoc (∑ n ∈ Iic N \ Iic M, v n), add_sub_cancel]
  exact add_le_add_left (sum_le_sum fun n hn => hM _
    (le_of_not_ge (fun hg => (mem_sdiff.mp hn).2 (mem_Iic.mpr hg)))) _

/-- Comparison of normalized partial sums ignores any initial segment. -/
theorem sum_limit_squeeze {u v w : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto (fun N => (∑ n ∈ Iic N, u n) / scale N) atTop (𝓝 c))
    (hw : Tendsto (fun N => (∑ n ∈ Iic N, w n) / scale N) atTop (𝓝 c))
    (h₁ : ∀ᶠ n in atTop, u n ≤ v n) (h₂ : ∀ᶠ n in atTop, v n ≤ w n) :
    Tendsto (fun N => (∑ n ∈ Iic N, v n) / scale N) atTop (𝓝 c) := by
  obtain ⟨a,ha⟩ := sum_le_const h₁
  obtain ⟨b,hb⟩ := sum_le_const h₂
  have hl := hu.sub ((tendsto_const_nhds (x := a)).div_atTop scale_atTop)
  have hr := hw.add ((tendsto_const_nhds (x := b)).div_atTop scale_atTop)
  rw [sub_zero] at hl
  rw [add_zero] at hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [ha] with n hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hn) (scale_nonneg _)
  · filter_upwards [hb] with n hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right hn (scale_nonneg _)

theorem sum_limit_congr {u v : ℕ → ℝ} {c : ℝ} (h : ∀ᶠ n in atTop, u n = v n) :
    Tendsto (fun N => (∑ n ∈ Iic N, u n) / scale N) atTop (𝓝 c) ↔
    Tendsto (fun N => (∑ n ∈ Iic N, v n) / scale N) atTop (𝓝 c) := by
  have h₁ := h.mono (fun _ he => he.le)
  have h₂ := h.mono (fun _ he => he.ge)
  exact ⟨fun h' => sum_limit_squeeze h' h' h₁ h₂, fun h' => sum_limit_squeeze h' h' h₂ h₁⟩

variable {f : ℤ[X]} {c : ℝ}

lemma linear_mean (hd : f.natDegree = 1) (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    Tendsto (fun N => tauSum f N / scale N) atTop (𝓝 c) := by
  obtain ⟨r, hr, ht⟩ := polyVal_bound (by omega : f.natDegree ≠ 0) hpos
  have hl := multiple_mean hm hpos hr
  unfold smallSum at hl
  unfold tauSum
  refine (sum_limit_congr ?_).mp hl
  filter_upwards [ht] with n hn
  rw [hd, pow_one] at hn
  rw [smallDiv_all hn]

lemma twice_small_mean {Y : ℕ → ℕ}
    (h : Tendsto (fun N => smallSum f Y N / scale N) atTop (𝓝 c)) :
    Tendsto (fun N => (∑ n ∈ Iic N, 2 * (smallDiv (polyVal f n) (Y n) : ℝ)) / scale N)
      atTop (𝓝 (2 * c)) := by
  simpa only [← mul_sum, mul_div_assoc, smallSum] using h.const_mul 2

lemma quadratic_mean (hd : f.natDegree = 2) (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    Tendsto (fun N => tauSum f N / scale N) atTop (𝓝 (2 * c)) := by
  obtain ⟨r, hr, ht⟩ := polyVal_bound (by omega : f.natDegree ≠ 0) hpos
  refine sum_limit_squeeze (twice_small_mean (half_mean hm hpos))
    (twice_small_mean (multiple_mean hm hpos hr)) ?_ ?_
  · filter_upwards [half_lt_sqrt hd.ge hpos] with n hn
    rw [sigma_zero_decomp hn, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · filter_upwards [ht] with n hn
    rw [hd] at hn
    have h := hn.trans (show r * n ^ 2 ≤ (r * n) ^ 2 by
      rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) r))
    exact_mod_cast sigma_zero_le_twice h

/-- For every degree at least two, the unknown term is exactly the part
where both members of the divisor pair exceed `n/2`. -/
theorem middle_equiv (hd : 2 ≤ f.natDegree) (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c))
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (L : ℝ) :
    Tendsto (fun N => tauSum f N / scale N) atTop (𝓝 L) ↔
    Tendsto (fun N => middleSum f N / scale N) atTop (𝓝 (L - 2 * c)) := by
  have he : ∀ᶠ n in atTop, (σ 0 (polyVal f n) : ℝ) =
      2 * (smallDiv (polyVal f n) (n/2) : ℝ) + middleDiv (polyVal f n) (n/2) := by
    filter_upwards [half_lt_sqrt hd hpos] with n hn
    exact_mod_cast sigma_zero_decomp hn
  unfold tauSum middleSum
  rw [sum_limit_congr he]
  simp only [sum_add_distrib, add_div]
  have hs := twice_small_mean (half_mean hm hpos)
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using h.sub hs
  · intro h
    simpa only [add_sub_cancel] using hs.add h

theorem poly_mean_of_middle (hd : 2 ≤ f.natDegree) (hc : 0 < c)
    (hm : Tendsto (avg (rhoFun f)) atTop (𝓝 c)) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n)
    (h : ∃ b : ℝ, Tendsto (fun N => middleSum f N / scale N) atTop (𝓝 b)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun N => tauSum f N / scale N) atTop (𝓝 L) := by
  obtain ⟨b,hb⟩ := h
  have hnon : 0 ≤ b := ge_of_tendsto hb (Eventually.of_forall fun N =>
    div_nonneg (by unfold middleSum; positivity) (scale_nonneg _))
  refine ⟨b + 2 * c, by positivity, (middle_equiv hd hm hpos _).mpr ?_⟩
  simpa only [add_sub_cancel_right] using hb

end Erdos975
