import Submission.SmoothUpper
import Submission.PrimeTuples

/-!
# Removing a middle range of prime factors

For `x=t^m` use the residue zero at every prime strictly above `t^114`
and at most `x/B`. The number left in `[0,Kx]` is small compared to `x/m`.
For fixed `m` this holds for any fixed `B`, however large.
-/

open Filter Finset Real

namespace Erdos5.Sift

def middle (N z w : ℕ) := (Icc 0 N).filter fun h => ∀ p ∈ band z w, ¬ p ∣ h

/-- Apart from zero and smooth numbers, only small multiples of large primes
can survive this stage. -/
lemma middle_card {z x B K : ℕ} (hB : 0 < B) :
    (middle (K*x) z (x/B)).card ≤ (smooth (range (K*x+1)) z).card +
      1 + (small (K*x)).card * (K*B) := by
  let D := ((small (K*x)) ×ˢ range (K*B)).image fun y => y.1 * y.2
  let U := smooth (range (K*x+1)) z
  have hsub : middle (K*x) z (x/B) ⊆ (U ∪ {0}) ∪ D := by
    intro n hn
    obtain ⟨hn, hs⟩ := mem_filter.mp hn
    have hn' := (mem_Icc.mp hn).2
    by_cases hz : n = 0
    · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr hz))
    by_cases hm : n ∈ Nat.smoothNumbers (z+1)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn'), hm⟩))
    rw [Nat.mem_smoothNumbers'] at hm
    push Not at hm
    obtain ⟨p, hp, hd, hzp⟩ := hm
    have hw : x / B < p := by
      by_contra! h
      exact hs p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzp, h⟩, hp⟩) hd
    have hn0 : 0 < n := Nat.pos_of_ne_zero hz
    have hk : 0 < K := Nat.pos_of_ne_zero (by rintro rfl; simp at hn'; omega)
    have hdiv : n / p < K*B := by
      rw [Nat.div_lt_iff_lt_mul hp.pos, mul_assoc, mul_comm B p]
      exact hn'.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_of_div_lt hw hB) hk)
    exact mem_union_right _ (mem_image.mpr ⟨(p, n/p), mem_product.mpr
      ⟨mem_small.mpr ⟨hp, (Nat.le_of_dvd hn0 hd).trans hn'⟩, mem_range.mpr hdiv⟩,
      Nat.mul_div_cancel' hd⟩)
  refine (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · simpa using card_union_le U {0}
  · simpa only [card_product, card_range] using (card_image_le (f := fun y : ℕ × ℕ => y.1*y.2)
      (s := (small (K*x)) ×ˢ range (K*B)))

theorem small_eq (N : ℕ) : (small N).card = N.primeCounting :=
  Nat.primesLE_card_eq_primeCounting N

theorem small_bound : ∀ᶠ N : ℕ in atTop,
    ((small N).card : ℝ) ≤ 4 * N / log N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))] with N hn
  rw [Nat.floor_natCast] at hn
  rw [small_eq]
  refine hn.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (log_natCast_nonneg _))
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]

private lemma large_smooth {t m N : ℕ} (ht : 1 < t) (hm : 0 < m) {D : ℝ}
    (hD : ∀ (N z : ℕ), 1 < z →
      ∑ n ∈ smooth (range (N+1)) z, (log (n : ℝ))^2 ≤ D * N * (log z)^2) :
    ((smooth (range (N+1)) (t^114)).card : ℝ) ≤ (t : ℝ)^m + D * N * 114^2 / m^2 := by
  let U := smooth (range (N+1)) (t^114)
  let V := U.filter (fun n => t^m ≤ n)
  have hc : U.card ≤ t^m + V.card := by
    have hs : U ⊆ range (t^m) ∪ V := by
      intro n hn
      exact (lt_or_ge n (t^m)).elim (fun h => mem_union_left _ (mem_range.mpr h))
        (fun h => mem_union_right _ (mem_filter.mpr ⟨hn,h⟩))
    exact (card_le_card hs).trans ((card_union_le ..).trans_eq (by rw [card_range]))
  have hl := log_pos (show (1 : ℝ) < t by exact_mod_cast ht)
  have hh : (V.card : ℝ) * ((m : ℝ)*log t)^2 ≤ D * N * (114 * log t)^2 := by
    have hu := hD N (t^114) (ht.trans_le (Nat.le_self_pow (by norm_num) _))
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at hu
    refine le_trans ?_ hu
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ U)
      (fun _ _ _ => sq_nonneg (log _)))
    intro n hn
    refine pow_le_pow_left₀ (by positivity) ?_ _
    simpa [log_pow] using log_le_log (show 0 < ((t^m : ℕ) : ℝ) by positivity)
      (Nat.cast_le.mpr (mem_filter.mp hn).2)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add, Nat.cast_pow]
  refine add_le_add le_rfl ((le_div_iff₀ (by positivity : 0 < (m : ℝ)^2)).mpr ?_)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  linarith only [hh]

lemma middle_supply {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 114 < m ∧ ∀ B : ℕ, 0 < B → ∀ᶠ t : ℕ in atTop,
      (m : ℝ) * (middle (K*t^m) (t^114) (t^m/B)).card ≤ ε * (t : ℝ)^m := by
  obtain ⟨D, hD, hu⟩ := smooth_log_sq
  obtain ⟨m, hm⟩ := exists_nat_gt (114 + 2 * D * K * 114^2 / (ε/3))
  have hm₁ : 114 < m := by
    have : 114 < (m : ℝ) := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hm
    exact_mod_cast this
  have hm₀ : 0 < m := by omega
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm₀
  have hsmall : ((m : ℝ)+1) * (D * K * 114^2) / (m:ℝ)^2 ≤ ε/3 := by
    have h : 2 * D * K * 114^2 ≤ ε/3 * m := by
      rw [mul_comm _ (m : ℝ), ← div_le_iff₀ (by positivity : 0 < ε/3)]
      linarith only [hm]
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right hm' (show 0 ≤ D*K*114^2 by positivity)]
  refine ⟨m+1, by omega, fun B hB => ?_⟩
  have hlim : Tendsto (fun t : ℕ => K*t^(m+1)) atTop atTop :=
    tendsto_atTop_mono (fun t => (Nat.le_self_pow (by omega : m+1 ≠ 0) t).trans
      (Nat.le_mul_of_pos_left _ hK)) tendsto_id
  let M := (m : ℝ) + 1
  let E := M * 4 * K * (K*B : ℝ)
  filter_upwards [hlim.eventually small_bound, eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M * 2 / (ε/3))),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hlim)).eventually
      (eventually_ge_atTop (E / (ε/3)))] with t ht ht₁ ht₂ ht₃
  let x := t^(m+1)
  have hℓ : 0 < log (↑(K*x) : ℝ) := log_pos (Nat.one_lt_cast.mpr
    (ht₁.trans_le ((Nat.le_self_pow (by omega : m+1 ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hK))))
  have hm0 : 0 ≤ M := by unfold M; positivity
  have ht₄ := (div_le_iff₀ (by positivity : 0 < ε/3)).mp ht₂
  have ht₅ : E ≤ log (↑(K*x) : ℝ) * (ε/3) := (div_le_iff₀ (by positivity : 0 < ε/3)).mp ht₃
  have ha : M * ((t:ℝ)^m + 1) ≤ ε/3 * x := by
    have h1 : 1 ≤ (t:ℝ)^m := one_le_pow₀ (Nat.one_le_cast.mpr ht₁.le)
    rw [show (x : ℝ) = t^m * (t:ℝ) by rw [show x = t^(m+1) from rfl, Nat.cast_pow, pow_succ]]
    linarith only [mul_le_mul_of_nonneg_right h1 hm0,
      mul_le_mul_of_nonneg_right ht₄ (by positivity : 0 ≤ (t:ℝ)^m)]
  have hb : M * (D * ↑(K*x) * 114^2 / (m:ℝ)^2) ≤ ε/3 * x := by
    rw [Nat.cast_mul]
    exact le_trans (le_of_eq (by unfold M; ring)) (mul_le_mul_of_nonneg_right hsmall
      (Nat.cast_nonneg x))
  have hc : M * ((small (K*x)).card * ((K:ℝ)*B)) ≤ ε/3 * x := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ (K:ℝ)*B)) hm0) ?_
    change M * (4 * (↑(K*x) : ℝ) / log (↑(K*x) : ℝ) * _) ≤ _
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hℓ]
    have := mul_le_mul_of_nonneg_right ht₅ (Nat.cast_nonneg x)
    unfold E at this
    rw [Nat.cast_mul K x]
    rw [Nat.cast_mul K x] at this
    linarith only [this]
  have hmid := Nat.cast_le (α := ℝ) |>.mpr (middle_card (K := K) (z := t^114) (x := x) hB)
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul] at hmid
  have hsm := large_smooth (N := K*x) ht₁ hm₀ hu
  rw [Nat.cast_add_one, ← Nat.cast_pow]
  change M * _ ≤ ε * x
  linarith only [ha, hb, hc, mul_le_mul_of_nonneg_left hmid hm0,
    mul_le_mul_of_nonneg_left hsm hm0]

end Erdos5.Sift
