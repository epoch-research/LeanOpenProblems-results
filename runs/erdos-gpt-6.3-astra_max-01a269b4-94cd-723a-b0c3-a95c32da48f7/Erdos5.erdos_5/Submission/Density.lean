import Submission.Live

/-!
# Elementary bounds on small-prime densities

The upper bound in `SieveMass` and a reverse inequality up to an absolute
factor suffice in place of Mertens' asymptotic formula. They give both primes
to multiply by and convergence of the error series for simultaneous thinning.
-/

open Filter Finset Real
open scoped Topology

namespace Erdos5.Sift

private lemma prod_quadratic (t : ℕ) (ht : 1 ≤ t) :
    ∏ p ∈ Icc 2 t, (1 - (1 : ℝ) / p ^ 2) = ((t : ℝ)+1)/(2*t) := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [prod_Icc_succ_top (by omega), ih, Nat.cast_add_one]
    have ht' : 0 < (t : ℝ) := by positivity
    field_simp
    ring

private lemma prod_lower {t : ℕ} (ht : 1 < t) :
    1/2 ≤ den t * (∏ p ∈ small t, (1 + (1 : ℝ) / p)) := by
  rw [den, ← prod_mul_distrib]
  simp_rw [show ∀ p : ℕ, (1 - 1/(p : ℝ)) * (1 + 1/(p : ℝ)) = 1 - 1/(p : ℝ)^2 from fun p => by ring]
  have hi : small t ⊆ Icc 2 t := fun p hp =>
    mem_Icc.mpr ⟨(mem_small.mp hp).1.two_le, (mem_small.mp hp).2⟩
  refine le_trans ?_ (prod_le_prod_of_subset_of_le_one hi ?_ ?_)
  · rw [prod_quadratic _ ht.le, le_div_iff₀ (by positivity : 0 < 2*(t : ℝ))]
    linarith
  · intro p hp
    have hu : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (by have := (mem_Icc.mp hp).1; omega)
    exact sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ hu) (by positivity))
  · exact fun _ _ _ => sub_le_self _ (by positivity)

private lemma prod_upper {t : ℕ} (ht : 1 < t) :
    (∏ p ∈ small t, (1 + (1 : ℝ) / p)) ≤ 28 * log t := by
  have hlog : log 2 ≤ log t := log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr ht)
  have h := half_mass (F := small t) ht (fun p => 1/(p : ℝ))
    (fun p => log p / ((p : ℝ) + 1)) (fun _ hp => ⟨(mem_small.mp hp).1.pos, by positivity⟩)
  have he (p) (hp : p ∈ small t) : (1 + 1 / (p : ℝ)) * (log p / (p + 1 : ℝ)) =
      1/(p : ℝ) * log p := by
    have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr (mem_small.mp hp).1.pos
    field_simp
  have hs : ∑ p ∈ small t, log p / ((p : ℝ) + 1) ≤ 6 * log t := by
    calc
      _ ≤ ∑ p ∈ small t, log p / p := by
        refine sum_le_sum fun p hp => div_le_div_of_nonneg_left (log_natCast_nonneg _)
          (Nat.cast_pos.mpr (mem_small.mp hp).1.pos) (by linarith)
      _ ≤ 2 * log t := prime_log_sum ht fun _ hp => mem_small.mp hp
      _ ≤ _ := by linarith [log_two_gt_d9]
  let s := (small t).powerset.filter fun A => (∏ p ∈ A, p) ≤ t ^ 12
  let f (A : Finset ℕ) := ∏ p ∈ A, p
  have hf {A : Finset ℕ} (hA : A ∈ s) : ∀ p ∈ A, Nat.Prime p :=
    fun p hp => (mem_small.mp ((mem_powerset.mp (mem_filter.mp hA).1) hp)).1
  have hi : Set.InjOn f s := fun A hA B hB hab => by
    rw [← Nat.primeFactors_prod (hf hA), ← Nat.primeFactors_prod (hf hB)]
    exact congrArg Nat.primeFactors hab
  have hm : s.image f ⊆ Icc 1 (t^12) := by
    intro n hn
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨prod_pos fun p hp => (hf hA p hp).pos, (mem_filter.mp hA).2⟩
  have ha := harmonic_le_one_add_log (t^12)
  rw [harmonic_eq_sum_Icc, Nat.cast_pow, log_pow] at ha
  push_cast at ha
  calc
    _ ≤ 2 * (∑ A ∈ s, ∏ p ∈ A, 1 / (p : ℝ)) := h he hs
    _ = 2 * ∑ n ∈ s.image f, (n : ℝ)⁻¹ := by
      rw [sum_image hi]
      simp [one_div, f, prod_inv_distrib]
    _ ≤ 2 * ∑ n ∈ Icc 1 (t^12), (n : ℝ)⁻¹ := by
      gcongr
    _ ≤ _ := by linarith [log_two_gt_d9]

/-- Upper and lower bounds on the reciprocal density of the live shifts. -/
theorem den_log {t : ℕ} (ht : 1 < t) :
    1 ≤ 56 * log t * den t ∧ log t * den t ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left (prod_upper ht) (den_pos t).le
  exact ⟨by linarith [(prod_lower ht).trans h], euler_bound ht⟩

private lemma union_bound (S : Finset ℕ) :
    1 - ∑ p ∈ S, 1 / (p : ℝ) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp, prod_insert hp]
    have h1 : 1/(p : ℝ) ≤ 1 := by
      by_cases hp : p = 0
      · simp [hp]
      exact div_le_one_of_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hp)) (by positivity)
    have h2 : 0 ≤ ∑ p ∈ S, 1 / (p : ℝ) := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr h1))
    nlinarith [mul_nonneg (by positivity : 0 ≤ 1/(p : ℝ)) h2]

theorem prime_supply : ∀ᶠ t : ℕ in atTop,
    (1 : ℝ)/2 ≤ ∑ p ∈ (Ioc t (t^112)).filter Nat.Prime, 1 / (p : ℝ) := by
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hm : t ≤ t^112 := Nat.le_self_pow (by norm_num) t
  have hi : small t ⊆ small (t^112) := fun p hp => mem_small.mpr
    ⟨(mem_small.mp hp).1, (mem_small.mp hp).2.trans hm⟩
  have he : (Ioc t (t^112)).filter Nat.Prime = small (t^112) \ small t := by
    ext p; simp [mem_Ioc, mem_small]; tauto
  rw [he]
  have h1 := (den_log ht).1
  have h2 := (den_log (ht.trans_le hm)).2
  rw [Nat.cast_pow, log_pow] at h2
  norm_num at h2
  have hu := mul_le_mul_of_nonneg_right (union_bound (small (t^112) \ small t)) (den_pos t).le
  rw [den, prod_sdiff hi] at hu
  have hl : 0 < log t := log_pos (by exact_mod_cast ht)
  have hu' : den (t^112) ≤ den t / 2 := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [h1,h2]
  have hd := (mul_le_mul_iff_left₀ (den_pos t)).mp
    ((hu.trans hu').trans_eq (show den t / 2 = (1/2)*den t by ring))
  linarith only [hd]

/-- The loss in the squared-error potential can be made arbitrarily small. -/
theorem density_tail {ε : ℝ} (hε : 0 < ε) : ∃ P : ℕ, ∀ z : ℕ,
    ∑ p ∈ Ioc P z, (1 / ((p : ℝ)*den p))^2 ≤ ε := by
  let f (n : ℕ) := (224 : ℝ)^2 * (1 / (n : ℝ)^(3/2 : ℝ))
  have hs : Summable f :=
    (summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3/2)).mul_left _
  obtain ⟨s, hs⟩ := summable_iff_vanishing.mp hs (Set.Iio ε) (gt_mem_nhds hε)
  refine ⟨s.sup id + 1, fun z => ?_⟩
  have hdis : Disjoint (Ioc (s.sup id + 1) z) s := by
    refine disjoint_left.mpr fun {p} hp hp' => ?_
    have := (mem_Ioc.mp hp).1
    have : p ≤ s.sup id := le_sup (f := id) hp'
    omega
  have hu : (∑ p ∈ Ioc (s.sup id + 1) z, f p) < ε := hs _ hdis
  refine le_trans (sum_le_sum ?_) hu.le
  intro p hp
  have hp' : 1 < p := by have := (mem_Ioc.mp hp).1; omega
  have hp₀ : 0 < (p : ℝ) := by positivity
  have h : 1/den p ≤ 224 * (p : ℝ)^(1/4 : ℝ) := by
    refine le_trans ((div_le_iff₀ (den_pos p)).mpr (den_log hp').1) ?_
    linarith only [log_le_rpow_div hp₀.le (by norm_num : (0 : ℝ) < 1/4)]
  rw [mul_comm (p : ℝ), ← div_div]
  have hd := den_pos p
  refine le_trans (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h hp₀.le) 2) ?_
  unfold f
  rw [div_pow, mul_pow, ← rpow_mul_natCast hp₀.le, div_eq_mul_one_div, mul_assoc, ← mul_div_assoc,
    mul_one]
  norm_num
  field_simp
  rw [← rpow_add hp₀]
  norm_num

end Erdos5.Sift
