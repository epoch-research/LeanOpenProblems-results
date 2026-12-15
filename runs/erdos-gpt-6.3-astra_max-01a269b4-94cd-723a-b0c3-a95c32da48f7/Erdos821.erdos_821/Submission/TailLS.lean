import Submission.Plane
import Submission.Spacing

/-! Large sieve control of the high-denominator part of the projection energy. -/
noncomputable section
namespace E821.Frame
open Finset Real
open scoped Classical
variable {a : Frame} {N M R H c : ℕ}

private lemma int_gap {t d : ℝ} {k : ℤ} (hd : 0 < d) (hk : k ≠ 0)
    (he : t * d = (k : ℝ)) : 1 / d ≤ |t| := by
  rw [div_le_iff₀ hd, ← abs_of_pos hd, ← abs_mul, he]
  exact_mod_cast Int.one_le_abs hk

/-- Distinct reduced fractions in the filter are separated modulo one. -/
private lemma freq_sep {Q : ℕ} {u v : ℕ × ℕ} (hu : u ∈ freq Q) (hv : v ∈ freq Q)
    (huv : u ≠ v) (a : ℤ) : 1 / (Q : ℝ)^2 ≤ |ratf u - ratf v - a| := by
  simp only [freq, mem_filter, mem_product, mem_Icc, mem_range] at hu hv
  obtain ⟨⟨⟨hu₀,huQ⟩,_⟩,hu₁,huc⟩ := hu
  obtain ⟨⟨⟨hv₀,hvQ⟩,_⟩,hv₁,hvc⟩ := hv
  have hpu : 0 < (u.1 : ℝ) := by exact_mod_cast hu₀
  have hpv : 0 < (v.1 : ℝ) := by exact_mod_cast hv₀
  have hne : ratf u - ratf v - a ≠ 0 := by
    intro h
    have hu' : ratf u < 1 := (div_lt_one hpu).mpr (by exact_mod_cast hu₁)
    have hv' : ratf v < 1 := (div_lt_one hpv).mpr (by exact_mod_cast hv₁)
    have hau : 0 ≤ ratf u := by unfold ratf; positivity
    have hav : 0 ≤ ratf v := by unfold ratf; positivity
    have ha : |(a : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
    have ha' : a = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast ha)
    rw [ha', Int.cast_zero, sub_zero, sub_eq_zero] at h
    have he : (↑(u.2 : ℤ) : ℚ) / ↑(u.1 : ℤ) = ↑(v.2 : ℤ) / ↑(v.1 : ℤ) := by
      apply Rat.cast_injective (α := ℝ)
      push_cast
      exact h
    obtain ⟨h₂,h₁⟩ := Rat.div_int_inj (by exact_mod_cast hu₀) (by exact_mod_cast hv₀)
      (by simpa) (by simpa) he
    exact huv (Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂))
  let k : ℤ := (u.2 : ℤ) * v.1 - (v.2 : ℤ) * u.1 - a * u.1 * v.1
  have he : (ratf u - ratf v - a) * ((u.1 : ℝ) * v.1) = k := by
    unfold ratf k
    push_cast
    field_simp
  have hk : k ≠ 0 := by
    intro hk
    rw [hk, Int.cast_zero] at he
    exact (mul_ne_zero hne (by positivity)) he
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (int_gap (by positivity) hk he)
  rw [sq]
  gcongr

private lemma freq_resize {z : ℕ × ℕ} {B D : ℕ} (hz : z ∈ freq B) (hd : z.1 ≤ D) :
    z ∈ freq D := by
  obtain ⟨_, hlt, hc⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨(freq_pos hz).1, hd⟩,
    mem_range.mpr (hlt.trans_le hd)⟩, hlt, hc⟩

private lemma fourN (s : a.Span N M R H c) : 4*N ≤ a.X^8 := by
  have hx : 4 ≤ a.X := le_trans (by decide) (a.kbig.trans a.kx)
  calc
    _ ≤ a.X * a.X := Nat.mul_le_mul hx s.nx
    _ = a.X^2 := (sq _).symm
    _ ≤ _ := Nat.pow_le_pow_right a.xpos (by decide)

private lemma pool_sq (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α) :
    ∑ n ∈ a.pool N, (α n)^2 ≤ 2*(N:ℝ)*a.K^3 := by
  have sub : a.pool N ⊆ Icc 1 (2*N) := fun n hn =>
    mem_Icc.mpr ⟨(a.pool_rough hn).1, (mem_Ico.mp (a.pool_dy N hn)).2.le⟩
  have hm := a.moments.sum (2*N) (le_trans (by omega) (fourN s)) 2 (by decide)
  calc
    _ ≤ ∑ n ∈ a.pool N, (a.K:ℝ)^2 * tau n^2 := by
      refine sum_le_sum fun n hn => ?_
      rw [← mul_pow, ← sq_abs (α n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha n hn) _
    _ ≤ (a.K:ℝ)^2 * (↑(2*N) * a.K) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
        fun _ _ _ => sq_nonneg _).trans hm) (sq_nonneg _)
    _ = _ := by push_cast; ring

private lemma hat_sieve (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (Q : ℕ) (hq : 0 < Q) (hQ : Q ≤ a.X^8) :
    ∑ z ∈ freq Q, ‖hat (a.pool N) α z‖^2 ≤
      (2*(N:ℝ) + (a.K:ℝ)^2 * Q^2) * (2*N*(a.K:ℝ)^3) := by
  let f (n : ℕ) : ℂ := if n ∈ a.pool N then (α n : ℂ) else 0
  have hf : (range (2*N)).filter (· ∈ a.pool N) = a.pool N := by
    ext n
    exact mem_filter.trans (and_iff_right_of_imp fun hn =>
      mem_range.mpr (mem_Ico.mp (a.pool_dy N hn)).2)
  have he (z : ℕ × ℕ) : hat (a.pool N) α z =
      ∑ n ∈ range (2*N), f n * e ((n:ℝ) * ratf z) := by
    simp only [hat, f, ite_mul, zero_mul, ← sum_filter, hf]
  have hn : ∑ n ∈ range (2*N), ‖f n‖^2 ≤ 2*(N:ℝ)*a.K^3 := by
    refine le_trans (le_of_eq ?_) (pool_sq s α ha)
    rw [← hf, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n ∈ a.pool N <;> simp [f, h, Complex.norm_real, sq_abs]
  have hδ : 1 / (Q:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr
    (one_le_pow₀ (by exact_mod_cast hq))
  simp_rw [he]
  refine (spacing (freq Q) ratf _ (by positivity) hδ
    (fun _ hu _ hv => freq_sep hu hv) (2*N) f).trans ?_
  simp only [one_div, inv_inv, div_inv_eq_mul, log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hl : 100 * (1 + 2 * log Q) ≤ (a.K:ℝ)^2 := by nlinarith [a.k100, a.log_le hQ]
  gcongr

/-- Each reduced frequency is charged once for every multiple of its denominator. -/
private def charge (R : ℕ) (I : Finset ℕ) (α : ℕ → ℝ) (z : ℕ × ℕ) : ℝ :=
  (#{r ∈ dy R | z.1 ∣ r} : ℝ) * ‖hat I α z‖^2

private lemma sum_power (R D : ℕ) (I : Finset ℕ) (α : ℕ → ℝ) :
    ∑ r ∈ dy R, power r D I α = ∑ z ∈ freq D, charge R I α z := by
  simp only [power, modesQ, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, charge]

private lemma mult_bound {q d : ℕ} (hr : 0 < R) (hd : 0 < d) (hq : d ≤ q) :
    (#{r ∈ dy R | q ∣ r} : ℝ) ≤ 2*(R:ℝ)/d := by
  have h : #{r ∈ dy R | q ∣ r} ≤ 2*R/q := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply card_le_card
    intro r h
    obtain ⟨hr', hv⟩ := mem_filter.mp h
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hr'
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr.trans_le hlo, hhi.le⟩, hv⟩
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast (Nat.mul_le_mul h hq).trans (Nat.div_mul_le_self (2*R) q)

private lemma block_cost (s : a.Span N M R H c) {d : ℕ} (hd : 0 < d)
    (lo : a.K^1000 ≤ 2*d) (hi : d ≤ 2*R) :
    3*(c:ℝ) * (2*(R:ℝ)/d * ((2*(N:ℝ) + (a.K:ℝ)^2 * (2*d:ℝ)^2) * (2*N*(a.K:ℝ)^3))) ≤
      scale N M / (a.K:ℝ)^900 / a.K := by
  have hK := a.kr
  have hr : 0 < R := s.rp
  have hc : 0 < c := s.cp
  have hp := s.hp
  have h3 : 3 ≤ (a.K:ℝ) := by linarith [a.k100]
  have h1 : (a.K:ℝ)^1000 ≤ 2*d := by exact_mod_cast lo
  have h2 : (d:ℝ) ≤ 2*R := by exact_mod_cast hi
  have hh : (a.K:ℝ)^2000 ≤ H := by exact_mod_cast s.hlo
  rw [scale, s.mr, s.nr, add_mul, mul_add, mul_add]
  push_cast
  refine (add_le_add ?_ ?_).trans (add_halves _).le <;> grow [a.k2, h3, h1, h2, hh]

/-- Pay for one dyadic interval of denominators using spacing at its upper
endpoint and the multiplicity bound at its lower endpoint. -/
private lemma block_charge (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α)
    (i : ℕ) (T : Finset (ℕ × ℕ))
    (ht : ∀ z ∈ T, z ∈ freq (2*R) ∧ a.K^1000 < z.1 ∧ z.1.log2 = i) :
    3*(c:ℝ) * (∑ z ∈ T, charge R (a.pool N) α z) ≤ scale N M / (a.K:ℝ)^900 / a.K := by
  rcases T.eq_empty_or_nonempty with h | ⟨w, hw⟩
  · rw [h, sum_empty, mul_zero, scale]; positivity
  let d := 2^i
  have hd : 0 < d := by unfold d; positivity
  have hb (z : ℕ × ℕ) (hz : z ∈ T) : d ≤ z.1 ∧ z.1 < 2*d := by
    obtain ⟨hf, _, he⟩ := ht z hz
    simpa only [pow_succ, mul_comm (2^i)] using
      (Nat.log2_eq_iff (Nat.ne_of_gt (freq_pos hf).1)).mp he
  have hi := (hb w hw).1.trans (freq_pos (ht w hw).1).2
  have lo := ((ht w hw).2.1.trans (hb w hw).2).le
  have hQ : 2*d ≤ a.X^8 := le_trans (by have := s.leN; omega) (fourN s)
  have sub : T ⊆ freq (2*d) := fun z hz => freq_resize (ht z hz).1 (hb z hz).2.le
  have hs := hat_sieve s α ha (2*d) (by positivity) hQ
  rw [Nat.cast_mul, Nat.cast_ofNat] at hs
  refine le_trans ?_ (block_cost s hd lo hi)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ z ∈ T, 2*(R:ℝ)/d * ‖hat (a.pool N) α z‖^2 := by
      refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_right
        (mult_bound s.rp hd (hb z hz).1) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
        fun _ _ _ => sq_nonneg _).trans hs) (by positivity)

theorem ls_error (s : a.Span N M R H c) (α : ℕ → ℝ) (ha : a.Small N α) :
    3*(c:ℝ) * (∑ r ∈ dy R, power r (2*R) (a.pool N) α) ≤
      a.spec N R c α + scale N M / (a.K:ℝ)^900 := by
  rw [spec, sum_power, sum_power,
    ← sum_filter_add_sum_filter_not (freq (2*R)) (fun z => z.1 ≤ a.K^1000), mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) ?_
  · refine sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) (fun _ _ _ => by
      unfold charge; positivity)
    exact freq_resize (mem_filter.mp hz).1 (mem_filter.mp hz).2
  let T := (freq (2*R)).filter fun z => ¬ z.1 ≤ a.K^1000
  have hm : ∀ z ∈ T, z.1.log2 ∈ range a.K := by
    intro z hz
    obtain ⟨hp, hq⟩ := freq_pos (mem_filter.mp hz).1
    apply mem_range.mpr
    apply (Nat.log2_lt (Nat.ne_of_gt hp)).mpr
    exact lt_of_lt_of_le (by have := s.leN; have := s.np; omega : z.1 < 4*N)
      ((fourN s).trans a.logSize)
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  calc
    _ ≤ ∑ _i ∈ range a.K, scale N M / (a.K:ℝ)^900 / a.K := by
      refine sum_le_sum fun i _ => block_charge s α ha i _ fun z hz => ?_
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      obtain ⟨hf, hl⟩ := mem_filter.mp hz
      exact ⟨hf, lt_of_not_ge hl, he⟩
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_range, mul_div_cancel₀ _ a.kr.ne']

end E821.Frame
