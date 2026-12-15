import FormalConjecturesUtil

/-!
# Passage from dyadic intervals to indices

The estimates in this file use only the elementary Chebyshev bound. In particular,
normalization of gaps by log of the index does not require the prime number theorem.
-/

open Filter Real
open scoped Topology

namespace Erdos5

/-- A pair in increasing order, with no primes strictly in between. -/
def Consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

theorem Consecutive.gap {p q : ℕ} (h : Consecutive p q) :
    (primeGap p.primeCounting' : ℝ) = (q : ℝ) - p := by
  obtain ⟨hp, hq, hpq, hnone⟩ := h
  have h₁ : Nat.nth Nat.Prime p.primeCounting' = p := Nat.nth_count hp
  have h₂ : Nat.nth Nat.Prime q.primeCounting' = q := Nat.nth_count hq
  have hlt : p.primeCounting' < q.primeCounting' := by
    rw [← Nat.nth_lt_nth Nat.infinite_setOfPred_prime, h₁, h₂]
    exact hpq
  have he : Nat.nth Nat.Prime (p.primeCounting' + 1) = q := by
    refine le_antisymm ((Nat.nth_monotone Nat.infinite_setOfPred_prime hlt).trans_eq h₂) ?_
    by_contra! hbad
    exact hnone _ (h₁.symm.trans_lt (Nat.nth_strictMono Nat.infinite_setOfPred_prime
       (Nat.lt_succ_self p.primeCounting'))) hbad (Nat.prime_nth_prime _)
  rw [primeGap, he, h₁, Nat.cast_sub hpq.le]

/-- Chebyshev gives an eventual lower bound with room for subtracting one prime. -/
lemma lower_pi : ∀ᶠ p : ℕ in atTop,
    log 2 / 2 * p / log p ≤ (p.primeCounting' : ℝ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ho := tendsto_natCast_atTop_atTop.eventually
    (isLittleO_log_id_atTop.def (show 0 < log 2 / 4 by positivity))
  filter_upwards [ho, eventually_ge_atTop 4] with p h hp
  have h4 : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p : ℝ) := by linarith
  have hl : 0 < log p := log_pos (by linarith)
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos h1, abs_of_pos hl] at h
  have hp' : 1 < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < p - 1 by omega)
  have hm := (div_le_iff₀ (log_pos hp')).mp (Chebyshev.pi_ge (p - 1))
  rw [Nat.primeCounting_sub_one, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one,
    sub_add_cancel] at hm
  refine (div_le_iff₀ hl).mpr ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_le_log (by linarith : 0 < (p : ℝ) - 1)
    (by linarith : (p : ℝ) - 1 ≤ p)) (Nat.cast_nonneg (α := ℝ) p.primeCounting'))
  nlinarith [mul_nonneg (sub_nonneg.mpr h4) h2.le]

/-- Asymptotic equivalence of the two logarithms. -/
theorem log_index_ratio :
    Tendsto (fun p : ℕ => log p.primeCounting' / log p) atTop (𝓝 1) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have ht : Tendsto (fun p : ℕ => log p) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun p : ℕ => log (log p) / log p) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hc : Tendsto (fun p : ℕ => log (log 2 / 2) / log p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hlow : Tendsto (fun p : ℕ => log (log 2 / 2) / log p + 1 - log (log p) / log p)
      atTop (𝓝 1) := by simpa using (hc.add (tendsto_const_nhds (x := 1))).sub hsmall
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [lower_pi, eventually_gt_atTop 1] with p h hp
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    have hl := log_pos hp'
    have h' := log_le_log (by positivity) h
    rw [log_div (by positivity) hl.ne', log_mul (by positivity) (by positivity)] at h'
    simpa only [sub_div, add_div, div_self hl.ne'] using
      (div_le_div_of_nonneg_right h' hl.le)
  · filter_upwards [eventually_gt_atTop 1, Nat.tendsto_primeCounting'.eventually
        (eventually_gt_atTop 0)] with p hp hp'
    have hpos : (0 : ℝ) < p.primeCounting' := by exact_mod_cast hp'
    exact (div_le_one (log_pos (by exact_mod_cast hp : (1 : ℝ) < p))).mpr
      (log_le_log hpos (by exact_mod_cast (Nat.count_le Nat.Prime (n := p))))

/-- The scale in the interval `[X,3X]` is interchangeable with the logarithm
of the index of any prime in that interval. -/
theorem index_normalization {X : ℕ → ℝ} {p : ℕ → ℕ} (ht : Tendsto X atTop atTop)
    (hl : ∀ i, X i ≤ p i) (hu : ∀ i, (p i : ℝ) ≤ 3 * X i) :
    Tendsto (fun i => log (X i) / log (p i).primeCounting') atTop (𝓝 1) := by
  have hp : Tendsto p atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [ht.eventually (eventually_ge_atTop (n : ℝ))] with i hi
    exact_mod_cast hi.trans (hl i)
  have hlog := tendsto_log_atTop.comp ht
  have h₀ : Tendsto (fun i => log 3 / log (X i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h₁ : Tendsto (fun i => log 3 / log (X i) + 1) atTop (𝓝 1) := by
    simpa using h₀.add (tendsto_const_nhds (x := 1))
  have h₂ : Tendsto (fun i => log (p i) / log (X i)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁ ?_ ?_
    · filter_upwards [ht.eventually (eventually_gt_atTop 1)] with i hi
      exact (one_le_div (log_pos hi)).mpr (log_le_log (by linarith) (hl i))
    · filter_upwards [ht.eventually (eventually_gt_atTop 1)] with i hi
      have hxi : 0 < X i := by linarith
      have h := log_le_log (hxi.trans_le (hl i)) (hu i)
      rw [log_mul (by norm_num) hxi.ne'] at h
      simpa only [add_div, div_self (log_pos hi).ne'] using
        (div_le_div_of_nonneg_right h (log_pos hi).le)
  have h₃ : Tendsto (fun i => log (p i).primeCounting' / log (X i)) atTop (𝓝 1) := by
    have h := (log_index_ratio.comp hp).mul h₂
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hp.eventually (eventually_gt_atTop 1)] with i hi
    have hpi : 0 < log (p i) := log_pos (by exact_mod_cast hi)
    simp only [Function.comp_apply, div_mul_div_cancel₀ hpi.ne']
  simpa only [inv_one, inv_div] using h₃.inv₀ one_ne_zero

/-- Availability of an approximation using a real reference scale `X`. -/
def AtScale (C ε X : ℝ) : Prop :=
  ∃ p q : ℕ, Consecutive p q ∧ X ≤ p ∧ (p : ℝ) ≤ 3 * X ∧
    |((q : ℝ) - p) / log X - C| < ε

/-- Approximations at every positive center, with arbitrary fixed tolerances,
are enough. We do not have to assume the case of center zero. -/
theorem gap_limits_of_approximations
    (approx : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X : ℝ, N ≤ X ∧ AtScale c ε X)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i)) atTop (𝓝 C) := by
  let d (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)
  have hd (i : ℕ) : 0 < d i := by unfold d; positivity
  have he (i : ℕ) := approx (C + d i) (add_pos_of_nonneg_of_pos hC (hd i)) (d i) (hd i) i
  unfold AtScale at he
  choose X hi p q hcon hl hu hdiff using he
  have hxt : Tendsto X atTop atTop := tendsto_atTop_mono hi tendsto_natCast_atTop_atTop
  have hpt : Tendsto p atTop atTop := tendsto_atTop_mono
    (fun i => show i ≤ p i by exact_mod_cast (hi i).trans (hl i)) tendsto_id
  have hdt : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hgt : Tendsto (fun i => ((q i : ℝ) - p i) / log (X i)) atTop (𝓝 C) := by
    have hupper : Tendsto (fun i => C + d i + d i) atTop (𝓝 C) := by
      simpa using ((tendsto_const_nhds (x := C)).add hdt).add hdt
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    · exact fun i => by linarith [(abs_lt.mp (hdiff i)).1]
    · exact fun i => by linarith [(abs_lt.mp (hdiff i)).2]
  let n : ℕ → ℕ := fun i => (p i).primeCounting'
  have hn : Tendsto n atTop atTop := Nat.tendsto_primeCounting'.comp hpt
  have ht : Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i)) atTop (𝓝 C) := by
    have hx := hgt.mul (index_normalization hxt hl hu)
    rw [mul_one] at hx
    refine hx.congr' ?_
    filter_upwards [hxt.eventually (eventually_gt_atTop 1)] with i hi'
    dsimp [n]
    rw [(hcon i).gap, div_mul_div_cancel₀ (log_pos hi').ne']
  obtain ⟨φ, hφ, hm⟩ := strictMono_subseq_of_tendsto_atTop hn
  exact ⟨n ∘ φ, hm, ht.comp hφ.tendsto_atTop⟩

end Erdos5
