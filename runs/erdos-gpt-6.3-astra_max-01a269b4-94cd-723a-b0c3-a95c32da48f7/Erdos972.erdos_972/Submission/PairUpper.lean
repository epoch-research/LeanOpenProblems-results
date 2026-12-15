import Submission.PrimeRough
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
An upper bound for prime pairs. The exceptional set for the bound is
contained in an explicit finite union of short intervals around rationals.
-/

noncomputable section
set_option exponentiation.threshold 8192
namespace Erdos972
open Finset Fourier
namespace Sieve

private def survivors (z : ℕ) (s : Finset ℕ) :=
  (Icc 1 z).filter fun n => ∀ p ∈ s, ¬p ∣ n

private lemma harmonic_mono (z : ℕ) (s : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (1 - model p) * (∑ n ∈ survivors z s, (n : ℝ)⁻¹) ≤
      ∑ n ∈ survivors z (insert p s), (n : ℝ)⁻¹ := by
  let t := survivors z s
  let a := t.filter fun n => p ∣ n
  have h : survivors z (insert p s) = t.filter fun n => ¬p ∣ n := by
    ext n
    simp [t,survivors,and_assoc,and_comm,and_left_comm]
  have hin : Set.InjOn (fun n : ℕ => n/p) ↑a := by
    intro u hu v hv he
    exact (Nat.div_mul_cancel (mem_filter.mp hu).2).symm.trans
      ((congrArg (· * p) he).trans (Nat.div_mul_cancel (mem_filter.mp hv).2))
  have ha : a.image (· / p) ⊆ t := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp h₁
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) hp,
      (Nat.div_le_self ..).trans hr⟩, fun q hq h' => h₂ q hq (h'.trans (Nat.div_dvd_of_dvd hd))⟩
  have hh : ∑ n ∈ a, (n:ℝ)⁻¹ ≤ model p * ∑ n ∈ t, (n:ℝ)⁻¹ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)))
      (show 0 ≤ model p by unfold model; positivity))
    rw [sum_image hin, mul_sum]
    refine sum_le_sum fun n hn => le_of_eq ?_
    rw [model, ← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (mem_filter.mp hn).2]
  rw [h, sub_mul, one_mul]
  have he := sum_filter_add_sum_filter_not t (fun n => p ∣ n) (fun n => (n:ℝ)⁻¹)
  dsimp [a,t] at he hh ⊢
  linarith only [he, hh]

private lemma harmonic_sieve {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (z : ℕ) :
    sift s model * (harmonic z : ℝ) ≤ ∑ n ∈ survivors z s, (n:ℝ)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp [survivors, sift, harmonic_eq_sum_Icc]
  | @insert p s hp ih =>
    have hs' : ∀ q ∈ s, Nat.Prime q := fun _ h => hs _ (mem_insert_of_mem h)
    have hp' := hs _ (mem_insert_self p s)
    have hl := (model_unit hs _ (mem_insert_self p s)).2
    rw [sift, prod_insert hp, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hs') (sub_nonneg.mpr hl)).trans
      (harmonic_mono z s hp'.pos)

lemma sift_upper {z : ℕ} (hz : 1 ≤ z) : sift z.primesLE model * Real.log z ≤ 1 := by
  have he : survivors z z.primesLE = {1} := by
    ext n
    simp only [survivors, mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨hn,hl⟩,h⟩
      by_contra h₀
      exact h n.minFac (Nat.mem_primesLE.mpr ⟨(Nat.minFac_le hn).trans hl,
        Nat.minFac_prime h₀⟩) (Nat.minFac_dvd _)
    · rintro rfl
      exact ⟨⟨le_rfl,hz⟩,fun _ h => (Nat.prime_of_mem_primesLE h).not_dvd_one⟩
  have hs : ∀ p ∈ z.primesLE, p.Prime := fun _ h => Nat.prime_of_mem_primesLE h
  have hh := harmonic_sieve hs z
  rw [he,sum_singleton,Nat.cast_one,inv_one] at hh
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sift_nonneg (fun p hp =>
    (model_unit hs p hp).2))) hh
  apply le_trans _ (log_add_one_le_harmonic z)
  apply Real.log_le_log (by exact_mod_cast hz)
  exact_mod_cast Nat.le_succ _

end Sieve
open Sieve

/-- Prime inputs in the range of sizes used for counting pairs. -/
def inputs (T : ℕ) := (primes T).filter fun p => T ≤ p

/-- Count of genuine prime pairs on the scale `T`. -/
def pairs (T : ℕ) (α : ℝ) : ℝ :=
  ∑ p ∈ inputs T, if Nat.Prime ⌊α*p⌋₊ then 1 else 0

variable {α : ℝ} {T : ℕ}

lemma inputs_size (hT : 10000 ≤ T) : (↑(#(primes T)) : ℝ) ≤ 2 * #(inputs T) := by
  have hs : (primes T).filter (fun p => ¬T ≤ p) ⊆ range T :=
    fun _ hp => mem_range.mpr (not_le.mp (mem_filter.mp hp).2)
  have h := (card_le_card hs).trans (card_range T).le
  have hh := card_filter_add_card_filter_not (s := primes T) (fun p => T ≤ p)
  have h' : 2*T ≤ #(primes T) := by
    apply le_trans _ (prime_card_lower hT)
    apply le_trans _ (Nat.pow_le_pow_right (show 0 < T by omega) (by decide : 2 ≤ 1493))
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast (show #(primes T) ≤ 2 * #(inputs T) by unfold inputs; omega)

lemma pairs_nonneg (T : ℕ) (α : ℝ) : 0 ≤ pairs T α :=
  sum_nonneg fun _ _ => by split <;> simp

lemma pairs_le (T : ℕ) (α : ℝ) : pairs T α ≤ #(inputs T) := by
  rw [pairs]
  simpa using sum_le_card_nsmul (inputs T)
    (fun p => if Nat.Prime ⌊α*p⌋₊ then (1:ℝ) else 0) 1 (fun _ _ => by split <;> simp)

private lemma upper_count {z : ℕ} (hα : 1 < α) (h : PrimeDistributed α T)
    (hz : 2 ≤ z) (ht : z^247 ≤ T) {A D : Weight}
    (hs : Major z.primesLE (1/4) ((z:ℝ)^122) A D) :
    pairs T α * Real.log z ≤ 3 * #(primes T) := by
  classical
  have hz' : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hz₁ : (1:ℝ) ≤ z := by linarith
  have hl := Real.log_nonneg hz₁
  have hs' (n : ℕ) := hs.approx (sample n) (fun _ _ => sample_unit _ _)
  have h₀ (p : ℕ) : 0 ≤ A (sample ⌊α*p⌋₊) :=
    (sift_nonneg (fun q _ => (sample_unit _ q).2)).trans (hs' _).1
  have h₁ : pairs T α ≤ tested α T A := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p => T ≤ p) (primes T))
      (fun p _ _ => h₀ p))
    apply sum_le_sum
    intro p hp
    split
    next hpp =>
      have he : z < T := by
        simpa using (Nat.pow_lt_pow_right (by omega : 1 < z)
          (by decide : 1 < 247)).trans_le ht
      have he' := (he.trans_le (mem_filter.mp hp).2).trans_le (beatty_ge_self hα p)
      have hr : Rough z ⌊α*p⌋₊ := by
        intro q hq hle hd
        exact ((hle.trans_lt he').ne) ((Nat.prime_dvd_prime_iff_eq hq hpp).mp hd)
      have h' := (hs' ⌊α*p⌋₊).1
      rwa [sift_sample, if_pos hr] at h'
    next => exact h₀ p
  have hp : ∀ p ∈ z.primesLE, Nat.Prime p := fun _ h => Nat.prime_of_mem_primesLE h
  have h₂ := (hs.approx model (model_unit hp)).2
  have h₃ := mul_le_mul_of_nonneg_right (show 3/4 * A model ≤ sift z.primesLE model by
    linarith only [hs.small, h₂]) hl
  have hm : A model * Real.log z ≤ 2 := by linarith only [h₃,sift_upper (show 1 ≤ z by omega)]
  have he : (z:ℝ)^122 * Real.log z ≤ T := by
    apply le_trans _ (show (z:ℝ)^247 ≤ T by exact_mod_cast ht)
    apply (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg z))
      (by positivity : 0 ≤ (z:ℝ)^122)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ hz₁ (by decide)
  have ht' : 0 < (T:ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < z) 247).trans_le ht
  have h₄ : #(primes T)/(T:ℝ) * ((z:ℝ)^122 * Real.log z) ≤ #(primes T) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ht']
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have ha := (abs_le.mp (test_bound h hs.costA)).2
  refine le_trans (mul_le_mul_of_nonneg_right h₁ hl) ?_
  linarith only [mul_le_mul_of_nonneg_right ha hl, h₄,
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) #(primes T))]

theorem upper_pairs (hα : 1 < α) (h : PrimeDistributed α T) (hT : 4^1500 ≤ T) :
    pairs T α * Real.log T ≤ 3000 * #(inputs T) := by
  obtain ⟨i,hi,hu⟩ := cutoff_bracket T (by omega)
  obtain ⟨A,D,hs⟩ := weights i
  have h₁ := upper_count hα h (cutoff_ge i) hi hs
  have h₂ : Real.log T ≤ 494 * Real.log (cutoff i) := by
    have h₀ := Real.log_le_log (show 0 < (T:ℝ) by exact_mod_cast (show 0 < T by omega))
      (show (T:ℝ) ≤ (cutoff i:ℝ)^494 by exact_mod_cast hu.le)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h₀
  linarith only [mul_le_mul_of_nonneg_left h₂ (pairs_nonneg T α), h₁, inputs_size (by omega : 10000 ≤ T),
    Nat.cast_nonneg (α := ℝ) #(inputs T)]

open MeasureTheory

/-- Short intervals around rationals with small denominator. -/
def arcs (B T : ℕ) : Set ℝ :=
  ⋃ q ∈ Ico 1 (T^1000), ⋃ a ∈ range ((B+2)*q),
    Metric.closedBall ((a:ℝ)/q) (1/((T:ℝ)^1001*q))

lemma compact_arcs (B T : ℕ) : IsCompact (arcs B T) := by
  apply Set.Finite.isCompact_biUnion (finite_toSet _)
  intro q _
  apply Set.Finite.isCompact_biUnion (finite_toSet _)
  exact fun _ _ => isCompact_closedBall ..

lemma arcs_small (B : ℕ) (hT : 0 < T) : volume.real (arcs B T) ≤ 2*(B+2)/(T:ℝ) := by
  have hT' : 0 < (T:ℝ) := by exact_mod_cast hT
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_trans (b := ∑ _ ∈ Ico 1 (T^1000), 2*(B+2)/(T:ℝ)^1001)
  · refine sum_le_sum fun q hq => (measureReal_biUnion_finset_le _ _).trans ?_
    have hq' : 0 < (q:ℝ) := by exact_mod_cast (mem_Ico.mp hq).1
    simp only [measureReal_def, Real.volume_closedBall,
      ENNReal.toReal_ofReal (show 0 ≤ 2*(1/((T:ℝ)^1001*q)) by positivity),
      sum_const, nsmul_eq_mul, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    apply le_of_eq
    field_simp
  · rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    apply le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity))
    rw [Nat.cast_pow]
    apply le_of_eq
    field_simp

/-- Outside the rational neighborhoods we have a sieve upper bound
of the expected order, uniform in the slope. -/
theorem pairs_bound {B : ℕ} (hα : 1 < α) (hB : α ≤ B) (hT : 4^1500 ≤ T)
    (h : α ∉ arcs B T) : pairs T α * Real.log T ≤ 3000 * #(inputs T) := by
  have ht : 0 < T := by omega
  obtain ⟨r, hr, hl⟩ := Real.exists_rat_abs_sub_le_and_den_le α (pow_pos ht 1001)
  rw [Rat.cast_def, Nat.cast_pow] at hr
  have hq : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have he : (r.den:ℝ) ≤ T^1001 := by exact_mod_cast hl
  have hc : |α - r.num/(r.den:ℝ)| ≤ 1/((T:ℝ)^1001*r.den) := by
    exact hr.trans (one_div_le_one_div_of_le (by positivity) (by gcongr; linarith))
  have hc' : |α - r.num/(r.den:ℝ)| ≤ 1/(r.den:ℝ)^2 := by
    apply hc.trans
    rw [sq]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h₁ : (1:ℝ) ≤ (r.den:ℝ)^2 := one_le_pow₀ (by exact_mod_cast r.pos)
  have h₂ := abs_le.mp (hc'.trans (div_le_self (by norm_num) h₁))
  have ha : (0:ℤ) ≤ r.num := by
    have hh : (0:ℝ) ≤ r.num/(r.den:ℝ) := by linarith
    simpa using (le_div_iff₀ hq).mp hh
  have ha' : (↑r.num.toNat : ℝ) = r.num := by exact_mod_cast Int.toNat_of_nonneg ha
  have h₃ : T^1000 ≤ r.den := by
    by_contra! hh
    refine h (Set.mem_iUnion₂.mpr ⟨r.den,mem_Ico.mpr ⟨r.pos,hh⟩,
      Set.mem_iUnion₂.mpr ⟨r.num.toNat,mem_range.mpr ?_,?_⟩⟩)
    · have hu : r.num/(r.den:ℝ) < (B:ℝ)+2 := by linarith
      have hu' := (div_lt_iff₀ hq).mp hu
      rw [← ha'] at hu'
      exact_mod_cast hu'
    · rwa [Metric.mem_closedBall, Real.dist_eq, ha']
  have hc₀ := r.isCoprime_num_den
  rw [← Int.toNat_of_nonneg ha] at hc₀
  rw [← ha'] at hc'
  apply upper_pairs hα _ hT
  apply prime_distributed (by omega)
  intro d hd hd'
  exact distribution (by omega) hT h₃ hl hc₀.natCoprime (by linarith) hc' hd hd'

end Erdos972
