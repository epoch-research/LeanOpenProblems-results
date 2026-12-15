import Submission.AntiConcentration

/-!
# Reduction to fixed, separated powers of the summation limit

For degrees `k ≥ 3`, it is sufficient to obtain convergence in the strips
`N^(1+α) < d ≤ N^(k/2-α)` for arbitrarily small fixed `α > 0`.
-/

noncomputable section
open Filter Finset Polynomial Real
open scoped Topology ArithmeticFunction.sigma

namespace Erdos975

variable {f : ℤ[X]} {ε α : ℝ} {r m N : ℕ}

lemma log_poly (hd : f.natDegree ≠ 0) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n)
    (hr : 0 < r) (hα : 0 < α) : ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, N ≤ r*n →
      (f.natDegree - α : ℝ) * log N ≤ log (polyVal f n) ∧
      log (polyVal f n) ≤ (f.natDegree + α : ℝ) * log N := by
  have hf : f ≠ 0 := fun h => hd (by simp [h])
  have ht := ((tends_leading hd hpos).log (Int.cast_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf))).abs
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  obtain ⟨L,hL⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hpos :
    ∀ᶠ n : ℕ in atTop, 1 ≤ f.eval (n : ℤ))
  filter_upwards [eventually_gt_atTop (r*L),
    log_N_atTop.eventually_ge_atTop ((C + f.natDegree * log r)/α)] with N hN hN'
  intro n hn hn'
  have hn₀ : L < n := lt_of_mul_lt_mul_left (hN.trans_le hn') (Nat.zero_le _)
  have hn₁ : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm : polyVal f n ≠ 0 := by
    have := hL n hn₀.le
    rw [polyVal,Nat.floor_int]; omega
  have h := hC ⟨n,rfl⟩
  change |log ((polyVal f n : ℝ) / (n : ℝ) ^ f.natDegree)| ≤ C at h
  rw [log_div (Nat.cast_ne_zero.mpr hm) (by positivity), log_pow, abs_le] at h
  have h₁ := log_le_log hn₁ (Nat.cast_le.mpr hn)
  have h₂ := log_le_log (hn₁.trans_le (Nat.cast_le.mpr hn)) (Nat.cast_le.mpr hn')
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h₂
  have h₃ := (div_le_iff₀ hα).mp hN'
  have h₄ : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ h₄, mul_le_mul_of_nonneg_left h₂ h₄,
    mul_nonneg h₄ (log_natCast_nonneg r)]

lemma initial_small (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Iic N, if r*n < N then (σ 0 (polyVal f n) : ℝ) else 0) ≤ ε * scale N := by
  obtain ⟨_,B,_,hB⟩ := tauSum_order hd hi hpos
  obtain ⟨r,hr'⟩ := exists_nat_gt (max 0 (B / ε))
  obtain ⟨hr₀, hr₁⟩ := max_lt_iff.mp hr'
  have hr := Nat.cast_pos.mp hr₀
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hB.and (scale_atTop.eventually_gt_atTop 0))
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_ge_atTop (L*r), eventually_ge_atTop r] with N hN hN'
  obtain ⟨h,h'⟩ := hL _ ((Nat.le_div_iff_mul_le hr).mpr hN)
  have hd' := Nat.div_pos hN' hr
  calc
    _ ≤ tauSum f (N/r) := by
      rw [← sum_filter, tauSum]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
      intro n hn
      apply mem_Iic.mpr
      rw [Nat.le_div_iff_mul_le hr,mul_comm]
      exact (mem_filter.mp hn).2.le
    _ ≤ B * scale (N/r) := (div_le_iff₀ h').mp h.2
    _ ≤ ε * (r * scale (N/r)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [(div_lt_iff₀ hε).mp hr₁]) h'.le
    _ ≤ _ := by
      unfold scale
      rw [← mul_assoc (r : ℝ)]
      apply mul_le_mul_of_nonneg_left _ hε.le
      refine mul_le_mul ?_ (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.div_le_self _ _)))
        (log_natCast_nonneg _) (Nat.cast_nonneg _)
      rw [mul_comm]
      exact_mod_cast Nat.div_mul_le_self N r

private def below (u : ℝ) (m : ℕ) := m.divisors.filter (fun d : ℕ => log d ≤ u)

def band (u v : ℝ) (m : ℕ) := m.divisors.filter (fun d : ℕ => u < log d ∧ log d ≤ v)

private lemma pair_error {u v : ℝ} (h₁ : 2*u < log m) (h₂ : log m ≤ u+v) :
    |(σ 0 m : ℝ) - 2 * #(below u m)| ≤ #(band u v m) := by
  have he : σ 0 m = 2 * #(below u m) +
      #(m.divisors.filter (fun d : ℕ => u < log d ∧ u < log (m/d : ℕ))) := by
    have hd : 2 * #(below u m) = ∑ d ∈ m.divisors,
        ((if log d ≤ u then 1 else 0) + (if log (m / d : ℕ) ≤ u then 1 else 0)) := by
      rw [sum_add_distrib,Nat.sum_div_divisors m (fun d => if log d ≤ u then 1 else 0)]
      simp [below, two_mul, sum_boole]
    rw [hd, ArithmeticFunction.sigma_zero_apply, card_eq_sum_ones, card_eq_sum_ones, sum_filter,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    have hm := (Nat.mem_divisors.mp hd).2
    have hd' := Nat.pos_of_mem_divisors hd
    have hl : log (m / d : ℕ) = log m - log d := by
      rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd), log_div (by positivity) (by positivity)]
    have : u < log d ∨ u < log (m/d : ℕ) := by by_contra! h; linarith
    simp only [← not_le] at this ⊢
    split_ifs <;> first | decide | tauto
  rw [he, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_sub_cancel_left,
    abs_of_nonneg (Nat.cast_nonneg _)]
  apply Nat.cast_le.mpr
  refine card_le_card fun d hd => ?_
  obtain ⟨hd,hd₁,hd₂⟩ := mem_filter.mp hd
  refine mem_filter.mpr ⟨hd,hd₁,?_⟩
  have hm := (Nat.mem_divisors.mp hd).2
  have hd' := Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd), log_div (by positivity) (by positivity)] at hd₂
  linarith

private lemma below_split {x y : ℝ} (hN : 0 < N) (hx : log N ≤ x) (hy : x ≤ y) :
    #(below y m) = smallDiv m N + #(band (log N) x m) + #(band x y m) := by
  unfold below smallDiv band
  simp only [card_eq_sum_ones,sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' := Nat.pos_of_mem_divisors hd
  have he : d ≤ N ↔ log d ≤ log N := by
    rw [log_le_log_iff (by positivity) (by positivity), Nat.cast_le]
  simp only [he, ← not_le]
  split_ifs <;> first | decide | tauto | (push Not at *; grind)

lemma band_bound (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hε : 0 < ε) :
    ∃ α > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ u v : ℝ, v - u ≤ α * log N →
      ∑ n ∈ Iic N, (#(band u v (polyVal f n)) : ℝ) ≤ ε * scale N := by
  obtain ⟨α,hα,h⟩ := narrow_divisor_bound hd hi hpos hε
  refine ⟨α,hα,?_⟩
  filter_upwards [h] with N hN
  intro u v huv
  apply hN
  intro n hn
  refine ⟨filter_subset ..,?_⟩
  intro d hd e he
  exact (sub_le_sub (mem_filter.mp hd).2.2 (mem_filter.mp he).2.1.le).trans huv

/-- Number of divisors between the indicated powers of the summation limit,
summed over the polynomial values. -/
def strip (f : ℤ[X]) (a b : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Iic N, (#(band (a*log N) (b*log N) (polyVal f n)) : ℝ)

/-- Uniform approximation by the small divisors and a separated strip.
The choice of `α` is independent of the summation limit. -/
theorem separated_approx (hd : 3 ≤ f.natDegree) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hε : 0 < ε) :
    ∃ β > (0 : ℝ), ∀ α : ℝ, 0 < α → α < β → ∀ᶠ N : ℕ in atTop,
      |tauSum f N - 2 * (smallSum f (fun _ => N) N +
        strip f (1+α) (f.natDegree / 2 - α) N)| ≤ ε * scale N := by
  have hd' : f.natDegree ≠ 0 := by omega
  obtain ⟨r,hr,hinit⟩ := initial_small hd' hi hpos (show 0 < ε / 4 by positivity)
  obtain ⟨γ,hγ,hband⟩ := band_bound hd' hi hpos (show 0 < ε / 4 by positivity)
  refine ⟨min (γ / 3) (1/4), by positivity, ?_⟩
  intro α hα hα'
  obtain ⟨hγ',hα''⟩ := lt_min_iff.mp hα'
  filter_upwards [hinit,hband,log_poly hd' hpos hr hα, eventually_gt_atTop (1 : ℕ)]
    with N hN hb hp hN₀
  have hl : 0 < log N := log_pos (by exact_mod_cast hN₀)
  let x := (1+α) * log N
  let y := (f.natDegree / 2 - α) * log N
  let z := (f.natDegree / 2 + 2*α) * log N
  have hx : log N ≤ x := by unfold x; nlinarith
  have hy : x ≤ y := by
    apply mul_le_mul_of_nonneg_right _ hl.le
    linarith [show (3:ℝ) ≤ f.natDegree by exact_mod_cast hd]
  have hx' := hb (log N) x (by unfold x; nlinarith)
  have hz' := hb y z (by unfold y z; nlinarith)
  have hpoint (n : ℕ) (hn : n ≤ N) :
      |(σ 0 (polyVal f n) : ℝ) - 2 * ((smallDiv (polyVal f n) N : ℝ) +
          #(band x y (polyVal f n)))| ≤
        ((if r*n < N then (σ 0 (polyVal f n) : ℝ) else 0) + #(band y z (polyVal f n))) +
          2 * #(band (log N) x (polyVal f n)) := by
    have h : |(σ 0 (polyVal f n) : ℝ) - 2 * #(below y (polyVal f n))| ≤
        ((if r*n < N then (σ 0 (polyVal f n) : ℝ) else 0) + #(band y z (polyVal f n))) := by
      split_ifs with he
      · refine le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _))
        rw [ArithmeticFunction.sigma_zero_apply,abs_le]
        have : (#(below y (polyVal f n)) : ℝ) ≤ #((polyVal f n).divisors) :=
          Nat.cast_le.mpr (card_le_card (filter_subset ..))
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) #(below y (polyVal f n))]
      · rw [zero_add]
        obtain ⟨h₁,h₂⟩ := hp n hn (le_of_not_gt he)
        refine pair_error ?_ ?_
        · unfold y; nlinarith
        · unfold y z; linarith
    rw [below_split (Nat.zero_lt_of_lt hN₀) hx hy, Nat.cast_add,Nat.cast_add,abs_le] at h
    rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) #(band (log N) x (polyVal f n))]
  unfold tauSum smallSum strip
  rw [← sum_add_distrib, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun n hn => hpoint n (mem_Iic.mp hn))).trans ?_)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  exact (add_le_add (add_le_add hN hz') (mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℝ) ≤ 2))).trans
    (by apply le_of_eq; ring)

/-- The only required convergence here concerns large divisors strictly
below the square-root scale, and only arbitrarily small margins are needed. -/
theorem reduce_separated
    (H : ∀ f : ℤ[X], 3 ≤ f.natDegree → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
      ∀ β > (0 : ℝ), ∃ α > (0 : ℝ), α < β ∧ ∃ b : ℝ,
        Tendsto (fun N => strip f (1+α) (f.natDegree / 2 - α) N / scale N) atTop (𝓝 b)) :
    ∀ f : ℤ[X], f.natDegree ≠ 0 → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
      ∃ c > (0 : ℝ), Tendsto (fun x : ℝ => tauSum f ⌊x⌋₊ / (x * log x)) atTop (𝓝 c) := by
  intro f hd hi hpos
  by_cases hd' : f.natDegree ≤ 2
  · exact degree_le_two f hd hd' hi hpos
  have hk : 3 ≤ f.natDegree := by omega
  obtain ⟨c,_,hc⟩ := rho_mean f hd hi
  let u (N) := tauSum f N / scale N
  have hu : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have he : 0 < ε / 3 := by positivity
    obtain ⟨β,hβ,ha⟩ := separated_approx hk hi hpos he
    obtain ⟨α,hα,hα',b,hb⟩ := H f hk hi hpos β hβ
    let v (N) := 2 * (smallSum f (fun _ => N) N / scale N +
      strip f (1+α) (f.natDegree / 2 - α) N / scale N)
    have hv : Tendsto v atTop (𝓝 (2 * (c+b))) := ((prefix_mean hc hpos).add hb).const_mul 2
    have ht : ∀ᶠ N in atTop, dist (u N) (v N) ≤ ε / 3 := by
      filter_upwards [ha α hα hα', scale_atTop.eventually_gt_atTop 0] with N hN hN'
      unfold u v
      rw [Real.dist_eq, ← add_div, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hN']
      exact (div_le_iff₀ hN').mpr hN
    obtain ⟨A,hA⟩ := eventually_atTop.mp ht
    obtain ⟨B,hB⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq _ he
    refine ⟨max A B,?_⟩
    intro m hm n hn
    obtain ⟨hm₁,hm₂⟩ := max_le_iff.mp hm
    obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
    linarith [hA m hm₁, hA n hn₁, hB m hm₂ n hn₂, dist_triangle (u m) (v m) (u n),
      dist_triangle (v m) (v n) (u n), dist_comm (v n) (u n)]
  obtain ⟨c',hc'⟩ := cauchySeq_tendsto_of_complete hu
  obtain ⟨a,_,ha,h⟩ := tauSum_order hd hi hpos
  exact ⟨c',ha.trans_le (ge_of_tendsto hc' (h.mono fun _ h => h.1)),
    (tendsto_floor_iff _ _).mpr hc'⟩

end Erdos975
