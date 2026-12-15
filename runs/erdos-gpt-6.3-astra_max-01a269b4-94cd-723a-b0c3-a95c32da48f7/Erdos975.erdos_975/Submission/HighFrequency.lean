import Submission.PhaseMean
import Submission.ShortPrimes
import Submission.PrimeLower

/-!
# Logarithmic Fourier twists

For `|t|` bounded but `|t| log N → ∞`, verify the divergence condition
for the phases `d ↦ exp(i t log d)`, and hence their cancellation in
all logarithmic bands of divisors.
-/

noncomputable section
open Finset Filter Real Polynomial

namespace Erdos975

def wave (t : ℝ) (d : ℕ) : ℂ := Complex.exp (↑(t * log d) * Complex.I)

lemma wave_isTwist (t : ℝ) : IsTwist (wave t) := by
  refine ⟨fun d _ => (Complex.norm_exp_ofReal_mul_I _).le,?_⟩
  intro p d hp hd
  unfold wave
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity), mul_add, Complex.ofReal_add,
    add_mul, Complex.exp_add]

lemma wave_cost (t : ℝ) (p : ℕ) : phaseCost (wave t) p = 1 - cos (|t| * log p) := by
  rw [phaseCost,wave,Complex.exp_ofReal_mul_I_re]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,neg_mul,cos_neg]

variable {f : ℤ[X]} {α T b t : ℝ} {N : ℕ}

private lemma small_resonant {δ ε : ℝ} {D : ℕ} (hα : 0 < α)
    (hN : 0 < log N) (hD : ∀ p : ℕ, p.Prime → rho f p ≤ D)
    (h : ∑ p ∈ (abovePrimes α N).filter (fun p : ℕ => cos δ < cos (|t| * log p)),
      log p / p ≤ ε * log N) :
    ∑ p ∈ (abovePrimes α N).filter (fun p : ℕ => cos δ < cos (|t| * log p)),
      rootWt f p ≤ D * ε / α := by
  apply (mul_le_mul_iff_left₀ (mul_pos hα hN)).mp
  calc
    _ ≤ D * (∑ p ∈ (abovePrimes α N).filter (fun p : ℕ => cos δ < cos (|t| * log p)),
        log p / p) := by
      rw [sum_mul,mul_sum]
      refine sum_le_sum fun p hp => ?_
      obtain ⟨-,hp,hp'⟩ := mem_abovePrimes.mp (mem_filter.mp hp).1
      rw [rootWt,div_mul_eq_mul_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr (hD p hp)) hp'.le
        (by positivity) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ D * (ε * log N) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by field_simp

/-- A whole band of the root primes contributes a positive amount to the
prime cost, uniformly in the given range of frequencies. -/
private lemma high_cost_band (hd : f.natDegree ≠ 0) (hi : Irreducible f) (hT : 0 < T) :
    ∃ α c : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ t : ℝ,
      |t| ≤ T → 1 ≤ |t| * log N →
      c ≤ ∑ p ∈ abovePrimes α N, phaseCost (wave t) p * rootWt f p := by
  obtain ⟨α,b,hα,hα',hb,h⟩ := prime_lower hd hi
  obtain ⟨D,hD⟩ := rho_prime_pow_bound f hd hi
  let ε := α * b / (2 * (D+1 : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have he : (D : ℝ) * ε / α ≤ b/2 := by
    calc
      _ ≤ (D+1 : ℝ) * ε / α := by gcongr; linarith
      _ = _ := by unfold ε; field_simp
  obtain ⟨δ,hδ,hδ',hres⟩ := resonant_primes hT hε
  have hcos : 0 < 1 - cos δ := sub_pos.mpr (by
    simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (show δ ≤ π by linarith [pi_gt_three]) hδ)
  refine ⟨α,(1-cos δ)*(b/2), hα,hα',by positivity,?_⟩
  filter_upwards [h, log_N_atTop.eventually_gt_atTop 0,
    (log_N_atTop.const_mul_atTop hα).eventually_ge_atTop (log (1/δ))] with N hN hL hcut
  intro t ht ht'
  have ht₀ : 0 < |t| := by nlinarith
  let P := abovePrimes α N
  let Q := P.filter (fun p : ℕ => cos δ < cos (|t| * log p))
  have hQ : ∑ p ∈ Q, rootWt f p ≤ b/2 := by
    refine le_trans (small_resonant hα hL (fun p hp => ?_) (hres Q |t| (log N) ht₀ ht ht' ?_)) he
    · simpa using hD p hp 1
    intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    obtain ⟨hpN,hp,hp'⟩ := mem_abovePrimes.mp hp
    exact ⟨hp,(log_le_log_iff (by positivity) (Nat.cast_pos.mpr hp.pos)).mp (hcut.trans hp'.le),
      log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hpN),hc⟩
  have hgood : b / 2 ≤ ∑ p ∈ P \ Q, rootWt f p := by
    have h' : Q ⊆ P := filter_subset ..
    rw [← sum_sdiff h'] at hN
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left hgood hcos.le) ?_
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := P) (t := Q))
    (fun p _ _ => mul_nonneg (by rw [wave_cost]; exact sub_nonneg.mpr (cos_le_one _))
    (rootWt_nonneg ..)))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  apply mul_le_mul_of_nonneg_right _ (rootWt_nonneg ..)
  rw [wave_cost]
  exact sub_le_sub_left (le_of_not_gt fun h => hp' (mem_filter.mpr ⟨hp,h⟩)) _

def shrink (α : ℝ) (n : ℕ) := ⌊exp (α * log n)⌋₊

private lemma shrink_cost (hα' : α ≤ 1) (hN : 0 < N) (f : ℤ[X]) (t : ℝ) :
    primeMass f (phaseCost (wave t)) (shrink α N) +
      ∑ p ∈ abovePrimes α N, phaseCost (wave t) p * rootWt f p ≤
        primeMass f (phaseCost (wave t)) N := by
  have hsmall (p : ℕ) (hp : p ∈ (shrink α N).primesLE) : log p ≤ α * log N := by
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact exp_le_exp.mp (by
      rw [exp_log (Nat.cast_pos.mpr hp.pos)]; exact (Nat.le_floor_iff (exp_pos _).le).mp hle)
  have h : Disjoint (shrink α N).primesLE (abovePrimes α N) := by
    rw [disjoint_left]
    exact fun p hp hp' => (mem_abovePrimes.mp hp').2.2.not_ge (hsmall p hp)
  rw [primeMass,← sum_union h]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
    mul_nonneg (phaseCost_mem (wave_isTwist t) (Nat.mem_primesLE.mp hp).2).1 (rootWt_nonneg ..)
  intro p hp
  rcases mem_union.mp hp with hp|hp
  · have hp' := (Nat.mem_primesLE.mp hp).2
    refine Nat.mem_primesLE.mpr ⟨Nat.cast_le (α := ℝ) |>.mp ?_,hp'⟩
    apply (log_le_log_iff (Nat.cast_pos.mpr hp'.pos) (Nat.cast_pos.mpr hN)).mp
    exact (hsmall p hp).trans (mul_le_of_le_one_left (log_natCast_nonneg _) hα')
  · exact (mem_filter.mp hp).1

lemma shrink_atTop (hα : 0 < α) : Tendsto (shrink α) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp (log_N_atTop.const_mul_atTop hα))

lemma log_shrink (hα : 0 < α) (n : ℕ) : α * log n ≤ log (shrink α n) + log 2 := by
  have hn : 1 ≤ (shrink α n : ℝ) := by
    suffices 1 ≤ shrink α n from by exact_mod_cast this
    exact (Nat.one_le_floor_iff _).mpr (one_le_exp (mul_nonneg hα.le (log_natCast_nonneg _)))
  have h : 0 < (shrink α n : ℝ) := by linarith
  rw [← log_mul h.ne' (by norm_num),le_log_iff_exp_le (by positivity)]
  refine (Nat.lt_floor_add_one _).le.trans ?_
  change ↑(shrink α n) + (1 : ℝ) ≤ _
  linarith

private lemma wave_prime_steps {c : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (h : ∀ᶠ N : ℕ in atTop, ∀ t : ℝ, |t| ≤ T → 1 ≤ |t| * log N →
      c ≤ ∑ p ∈ abovePrimes α N, phaseCost (wave t) p * rootWt f p) (j : ℕ)
    {M : ℕ → ℕ} {a : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    (ha : ∀ᶠ n in atTop, |a n| ≤ T)
    (ht : Tendsto (fun n => |a n| * log (M n)) atTop atTop) :
    ∀ᶠ n in atTop, j * c ≤ primeMass f (phaseCost (wave (a n))) (M n) := by
  induction j generalizing M with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact Eventually.of_forall fun n => sum_nonneg fun p hp =>
      mul_nonneg (phaseCost_mem (wave_isTwist (a n)) (Nat.mem_primesLE.mp hp).2).1 (rootWt_nonneg ..)
  | succ j ih =>
    have h₁ : Tendsto (fun n => |a n| * log (shrink α (M n))) atTop atTop := by
      rw [tendsto_atTop]
      intro b
      filter_upwards [ha, (ht.const_mul_atTop hα).eventually_ge_atTop (b + T*log 2)] with n hn hb
      linarith [mul_le_mul_of_nonneg_left (log_shrink hα (M n)) (abs_nonneg (a n)),
        mul_le_mul_of_nonneg_right hn (log_pos (show (1:ℝ) < 2 by norm_num)).le]
    filter_upwards [hM.eventually h, ha, ht.eventually_ge_atTop 1, hM.eventually_gt_atTop 0,
      ih ((shrink_atTop hα).comp hM) h₁] with n h hT ht hn ih
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (add_le_add ih (h _ hT ht)).trans (shrink_cost hα' hn _ _)

/-- The divergence criterion holds if the bounded angular frequency
times `log N` grows in absolute value. -/
theorem wave_prime_divergence (hd : f.natDegree ≠ 0) (hi : Irreducible f) (hT : 0 < T)
    {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, |a n| ≤ T)
    (ht : Tendsto (fun n : ℕ => |a n| * log n) atTop atTop) :
    Tendsto (fun n => primeMass f (phaseCost (wave (a n))) n) atTop atTop := by
  obtain ⟨α,c,hα,hα',hc,h⟩ := high_cost_band hd hi hT
  rw [tendsto_atTop]
  intro b
  obtain ⟨j,hj⟩ := exists_nat_gt (b/c)
  exact (wave_prime_steps hα hα' h j tendsto_id ha ht).mono fun _ h =>
    ((div_lt_iff₀ hc).mp hj).le.trans h

/-- Uniform cancellation on polynomial values for all logarithmic cutoff
intervals, even when they can vary with the argument `n`. -/
theorem high_frequency (hd : f.natDegree ≠ 0) (hi : Irreducible f)
    (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) (hT : 0 < T)
    {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, |a n| ≤ T)
    (ht : Tendsto (fun n : ℕ => |a n| * log n) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u v : ℕ → ℝ,
      ∑ n ∈ Iic N, ‖∑ d ∈ band (u n) (v n) (polyVal f n), wave (a N) d‖ ≤ ε * scale N :=
  phase_band_bound hd hi hpos (fun _ => wave_isTwist _) (wave_prime_divergence hd hi hT ha ht) hε

end Erdos975
