import Submission.Base
import Submission.HighWRad

/-!
# Mass at the high sieve level

Between `X = √y / T^(a+4)` and `D = √y * T^a`, demand `k` distinct prime
divisors above `L = T^(3*a+5)`. The loss in the harmonic sum is small on
each dyadic block, uniformly from `X` onwards. The same lower bound for
sieve mass follows by grouping the retained harmonic sum by radicals.
-/

set_option autoImplicit false
noncomputable section
namespace E970.HighW
open Real Finset Filter

/-- At the lower endpoint `X` itself the prime factor condition is required. -/
def family (D X L : ℝ) (k : ℕ) : Finset ℕ :=
  (seg D).filter fun n ↦ Squarefree n ∧ ((n:ℝ) < X ∨
    k ≤ (n.primeFactors.filter (fun q : ℕ ↦ L < (q:ℝ))).card)

private def bad (L : ℝ) (k : ℕ) (X D : ℝ) : Finset ℕ :=
  (prFreeBad L k D).filter (fun n ↦ X ≤ (n:ℝ))

private lemma bad_mono {L X D E : ℝ} {k : ℕ} (h : D ≤ E) :
    bad L k X D ⊆ bad L k X E := by
  intro n hn
  obtain ⟨hn, hx⟩ := mem_filter.mp hn
  obtain ⟨hn, hk⟩ := mem_filter.mp hn
  obtain ⟨hn, hd⟩ := mem_seg.mp hn
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_seg.mpr ⟨hn, hd.trans h⟩, hk⟩, hx⟩

/-- Each dyadic block costs at most `2/1000`, including a block for the
possible contribution of the left endpoint. -/
private lemma bad_dyadic {L X : ℝ} {k : ℕ} (hx : 0 < X)
    (hfew : ∀ t : ℝ, X ≤ t → ((prFreeBad L k t).card:ℝ) ≤ t/1000) (N : ℕ) :
    ∑ n ∈ bad L k X (X*2^N), (1:ℝ)/n ≤ ((N:ℝ)+1)/500 := by
  have hblock {Y : ℝ} (hy : X ≤ Y) (S : Finset ℕ) (hs : S ⊆ bad L k X (Y*2))
      (hmin : ∀ n ∈ S, Y ≤ (n:ℝ)) : ∑ n ∈ S, (1:ℝ)/n ≤ 1/500 := by
    have hy0 := hx.trans_le hy
    have hsub : S ⊆ prFreeBad L k (Y*2) := hs.trans (filter_subset _ _)
    have hc : (S.card:ℝ) ≤ Y*2/1000 :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans (hfew _ (by linarith))
    calc
      _ ≤ ∑ _ ∈ S, (1:ℝ)/Y := sum_le_sum fun n hn ↦ one_div_le_one_div_of_le hy0 (hmin n hn)
      _ = (S.card:ℝ) * (1/Y) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Y*2/1000 * (1/Y) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp; ring
  induction N with
  | zero =>
    rw [pow_zero, mul_one, Nat.cast_zero, zero_add]
    exact hblock le_rfl _ (bad_mono (by linarith)) (fun _ hn ↦ (mem_filter.mp hn).2)
  | succ N ih =>
    let Y := X * 2^N
    have hy : X ≤ Y := le_mul_of_one_le_right hx.le (one_le_pow₀ (by norm_num))
    have hsub : bad L k X Y ⊆ bad L k X (Y*2) := bad_mono (by linarith)
    have hdiff : ∑ n ∈ bad L k X (Y*2) \ bad L k X Y, (1:ℝ)/n ≤ 1/500 := by
      refine hblock hy _ sdiff_subset ?_
      intro n hn
      obtain ⟨hm, hn⟩ := mem_sdiff.mp hn
      obtain ⟨hm, hlow⟩ := mem_filter.mp hm
      obtain ⟨hm, hk⟩ := mem_filter.mp hm
      by_contra! hlt
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_seg.mpr ⟨(mem_seg.mp hm).1, hlt.le⟩, hk⟩,
        hlow⟩)
    rw [pow_succ, ← mul_assoc, ← sum_sdiff hsub, Nat.cast_succ]
    linarith only [ih, hdiff]

private lemma bad_harmonic {L X D : ℝ} {k : ℕ} (hx : 0 < X) (hxd : X ≤ D)
    (hfew : ∀ t : ℝ, X ≤ t → ((prFreeBad L k t).card:ℝ) ≤ t/1000) :
    ∑ n ∈ bad L k X D, (1:ℝ)/n ≤ (2*(log D - log X) + 2)/500 := by
  let N := ⌈2*(log D - log X)⌉₊
  have hN : (N:ℝ) < 2*(log D - log X) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (sub_nonneg.mpr (log_le_log hx hxd)))
  have hcover : D ≤ X*2^N := by
    apply (log_le_log_iff (hx.trans_le hxd) (by positivity)).mp
    rw [log_mul hx.ne' (by positivity), log_pow]
    have hle : 2*(log D - log X) ≤ (N:ℝ) := Nat.le_ceil _
    linarith only [hle, mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith [log_two_gt_d9])
      (Nat.cast_nonneg (α := ℝ) N)]
  calc
    _ ≤ ∑ n ∈ bad L k X (X*2^N), (1:ℝ)/n :=
      sum_le_sum_of_subset_of_nonneg (bad_mono hcover) (by intros; positivity)
    _ ≤ ((N:ℝ)+1)/500 := bad_dyadic hx hfew N
    _ ≤ _ := by linarith only [hN]

private lemma mass_family {L X D : ℝ} {k : ℕ} (hx : 0 < X) (hxd : X ≤ D)
    (hfew : ∀ t : ℝ, X ≤ t → ((prFreeBad L k t).card:ℝ) ≤ t/1000) :
    log D - (2*(log D - log X) + 2)/500 ≤ mass (family D X L k) := by
  let B := bad L k X D
  have hB : B ⊆ seg D := (filter_subset _ _).trans (filter_subset _ _)
  -- The radical can decrease the size of the integer, but not its prime count.
  have hmap (n : ℕ) (hn : n ∈ seg D \ B) : rad n ∈ family D X L k := by
    obtain ⟨hn, hnb⟩ := mem_sdiff.mp hn
    obtain ⟨hn0, hnD⟩ := mem_seg.mp hn
    have hr : (rad n:ℝ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
    refine mem_filter.mpr ⟨mem_seg.mpr ⟨Nat.pos_of_ne_zero (rad_sf n).ne_zero, hr.trans hnD⟩,
      rad_sf n, ?_⟩
    rcases lt_or_ge (n:ℝ) X with h | h
    · exact .inl (hr.trans_lt h)
    · right
      rw [factors_rad]
      exact le_of_not_gt fun he ↦ hnb (mem_filter.mpr ⟨mem_filter.mpr ⟨hn, he⟩, h⟩)
  have harm : log D ≤ ∑ n ∈ seg D, (1:ℝ)/n := by
    have he : seg D = Icc 1 ⌊D⌋₊ := by
      ext n
      simp only [seg, mem_Ioc, mem_Icc]; omega
    simpa only [he, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      using log_le_harmonic_floor D (hx.le.trans hxd)
  have hloss := bad_harmonic hx hxd hfew
  rw [← sum_sdiff hB] at harm
  refine le_trans ?_ (harmonic_le_mass (x := D) sdiff_subset
    (fun _ hd ↦ (mem_filter.mp hd).2.1) hmap)
  linarith only [harm, hloss]

/-- A sufficiently large lower exponent makes the entire high part of the
family accessible to `many_factors`, independently of the upper exponent. -/
lemma mass_large (a k : ℕ) (ha : 1 ≤ a) : ∀ᶠ b : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
    ∀ y : ℝ, T^b ≤ y → 1 < √y / T^(a+4) ∧
    log y/2 + a*log T/2 ≤ mass (family (√y*T^a) (√y/T^(a+4)) (T^(3*a+5)) k) := by
  -- Fix an integer exponent for the counting estimate before choosing `b`.
  obtain ⟨r, hr, hm⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually (many_factors k))).exists
  filter_upwards [eventually_ge_atTop (((3*a+5)*r + (a+4))*2)] with b hb
  filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_pow_atTop (by omega : 3*a+5 ≠ 0)).eventually hm] with T hT hlog hcount y hy
  have ht : 0 < T := zero_lt_one.trans hT
  have hy0 : 0 < y := (pow_pos ht b).trans_le hy
  let X := √y / T^(a+4)
  let D := √y * T^a
  let L := T^(3*a+5)
  have hL : L^r ≤ X := by
    apply (le_div_iff₀ (pow_pos ht _)).mpr
    apply le_sqrt_of_sq_le
    rw [show L = T^(3*a+5) from rfl, ← pow_mul, ← pow_add, ← pow_mul]
    exact (pow_le_pow_right₀ hT.le hb).trans hy
  have hx : 1 < X := (one_lt_pow₀ (one_lt_pow₀ hT (by omega : 3*a+5 ≠ 0))
    (by omega : r ≠ 0)).trans_le hL
  have hxd : X ≤ D := (div_le_self (sqrt_nonneg y) (one_le_pow₀ hT.le)).trans
    (le_mul_of_one_le_right (sqrt_nonneg y) (one_le_pow₀ hT.le))
  have hfew (t : ℝ) (htx : X ≤ t) : ((prFreeBad L k t).card:ℝ) ≤ t/1000 := by
    apply hcount
    rw [rpow_natCast]
    exact hL.trans htx
  refine ⟨hx, le_trans ?_ (mass_family (zero_lt_one.trans hx) hxd hfew)⟩
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_sqrt hy0.le, log_pow, log_pow, Nat.cast_add, Nat.cast_ofNat]
  have ha' : 1 ≤ (a:ℝ) := by exact_mod_cast ha
  linarith only [hlog, mul_le_mul_of_nonneg_right ha' (log_nonneg hT.le)]

end E970.HighW
