import Submission.PrimeTauberian

/-! A local lower bound for primes in fixed relative intervals. -/

noncomputable section
namespace Erdos972.Analytic

open Filter Finset
open scoped Topology

variable {Y h ε : ℝ} {s : Finset ℕ}

private lemma smooth_cover (he : 0 < ε) (hh : 0 < h) (heq : h*ε = Real.pi)
    (hs : ∀ n : ℕ, n.Prime → |Y-Real.log n| < ε → n ∈ s)
    {a : ℝ} (ha : 0 < a) :
    256 * smooth a (16*h) Y ≤ 4 * (smooth a h Y + smooth a h (Y+ε)) +
      256 * ∑ n ∈ s, coeff n / n := by
  have hc : HasSum (fun n : ℕ => if n ∈ s then coeff n / n else 0) (∑ n ∈ s, coeff n / n) := by
    have h₀ := hasSum_sum_of_ne_finset_zero (s := s) (L := .unconditional ℕ)
      (f := fun n => if n ∈ s then coeff n / n else 0) (fun _ hn => if_neg hn)
    simpa using h₀
  refine hasSum_le ?_ ((smooth_sum ha (16*h) Y).hasSum.mul_left 256)
    ((((smooth_sum ha h Y).hasSum.add (smooth_sum ha h (Y+ε)).hasSum).mul_left 4).add
      (hc.mul_left 256))
  intro n
  have hw := weight_nonneg a n
  by_cases hn : n.Prime
  · by_cases hns : n ∈ s
    · rw [if_pos hns]
      have h₁ := mul_le_of_le_one_right hw (K_le (16*h*(Y-Real.log n)))
      have h₂ : weight a n ≤ coeff n / n := mul_le_of_le_one_right
        (div_nonneg (coeff_nonneg _) (Nat.cast_nonneg _)) (decay_le ha.le _)
      linarith only [h₁, h₂, mul_nonneg hw (K_nonneg (h*(Y-Real.log n))),
        mul_nonneg hw (K_nonneg (h*(Y+ε-Real.log n)))]
    · rw [if_neg hns]
      have hl := K_local he heq (16*h) (not_lt.mp (mt (hs n hn) hns))
      rw [sub_add_eq_add_sub] at hl
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hh)
      linarith only [mul_le_mul_of_nonneg_left hl hw]
  · simp [weight,coeff,hn]

private lemma profile_cover (he : 0 < ε) (hh : 0 < h) (heq : h*ε = Real.pi)
    (hs : ∀ n : ℕ, n.Prime → |Y-Real.log n| < ε → n ∈ s) :
    256 * profile (16*h) Y - 4 * (profile h Y + profile h (Y+ε)) ≤
      256 * ∑ n ∈ s, coeff n / n := by
  rw [sub_le_iff_le_add']
  refine le_of_tendsto_of_tendsto ((smooth_limit (show 0 < 16*h by positivity) Y).const_mul _)
    ((((smooth_limit hh Y).add (smooth_limit hh (Y+ε))).const_mul _).add tendsto_const_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha using smooth_cover he hh heq hs ha

/-- Uniformly positive weighted prime mass per unit logarithmic length. -/
theorem log_lower (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ s : Finset ℕ,
      (∀ n : ℕ, n.Prime → |Y-Real.log n| < ε → n ∈ s) →
        mass * ε / (64 * Real.pi) ≤ ∑ n ∈ s, coeff n / n := by
  let h := Real.pi / ε
  have hh : 0 < h := by unfold h; positivity
  have h₁ := profile_limit (show 0 < 16*h by positivity)
  have h₂ := profile_limit hh
  have h₃ := h₂.comp (tendsto_atTop_add_const_right atTop ε tendsto_id)
  have h₄ := (h₁.const_mul 256).sub ((h₂.add h₃).const_mul 4)
  have hm := mass_pos
  have hu : 256 * (mass * ε / (64 * Real.pi)) <
      256 * (mass/(16*h)) - 4 * (mass/h + mass/h) := by
    unfold h
    field_simp
    norm_num
  filter_upwards [h₄.eventually_const_lt hu] with Y hY
  intro s hs
  exact le_of_mul_le_mul_left
    (hY.le.trans (profile_cover he hh (div_mul_cancel₀ _ he.ne') hs)) (by norm_num)

variable {a b : ℝ} {B T p : ℕ}

def targets (a b : ℝ) (B p : ℕ) :=
  (range (B*p)).filter fun n : ℕ => n.Prime ∧ a*p ≤ n ∧ (n:ℝ)+1 ≤ b*p

def primeRate (B : ℕ) : ℝ := mass / (256 * Real.pi * B)

lemma primeRate_pos (h : 0 < B) : 0 < primeRate B :=
  div_pos mass_pos (by positivity)

private lemma log_width (ha : 1 < a) (hab : a < b) (hb : b ≤ B) :
    (b-a) ≤ 4*B*((Real.log ((a+b)/2) - Real.log a)/2) := by
  let c := (a+b)/2
  have ha₀ : 0 < a := by linarith
  have hc : a < c := by unfold c; linarith
  have hc₀ := ha₀.trans hc
  have h := Real.log_le_sub_one_of_pos (div_pos ha₀ hc₀)
  rw [Real.log_div ha₀.ne' hc₀.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_right h hc₀.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hc₀.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (show c ≤ B by unfold c; linarith)
    (sub_nonneg.mpr (Real.log_le_log ha₀ hc.le))
  unfold c at *
  linarith only [h₁,h₂]

theorem targets_lower (ha : 1 < a) (hab : a < b) (hb : b ≤ B) :
    ∀ᶠ p : ℕ in atTop, primeRate B * (b-a) ≤ ∑ n ∈ targets a b B p, coeff n / n := by
  let c := (a+b)/2
  have ha₀ : 0 < a := by linarith
  have hc : a < c := by unfold c; linarith
  have hc₀ := ha₀.trans hc
  have hc' : c < b := by unfold c; linarith
  have hB : 0 < (B:ℝ) := by linarith
  let ε := (Real.log c - Real.log a)/2
  have he : 0 < ε := by unfold ε; linarith [Real.log_lt_log ha₀ hc]
  have hw : primeRate B * (b-a) ≤ mass*ε / (64 * Real.pi) := by
    unfold primeRate ε
    have hm := mass_pos
    field_simp
    unfold c
    linarith only [log_width ha hab hb]
  have ht : Tendsto (fun p : ℕ => Real.log p + (Real.log a + ε)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (log_lower he), eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(b-c)))] with p hp hp' hpc
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hp'
  apply hw.trans (hp _ ?_)
  intro n hn hl
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn.pos
  have h₁ : a*p < (n:ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) hn₀, Real.log_mul ha₀.ne' hp₀.ne']
    linarith only [(abs_lt.mp hl).2]
  have h₂ : (n:ℝ) < c*p := by
    rw [← Real.log_lt_log_iff hn₀ (by positivity), Real.log_mul hc₀.ne' hp₀.ne']
    unfold ε at hl
    linarith only [(abs_lt.mp hl).1]
  have h₃ : (n:ℝ)+1 ≤ b*p := by
    linarith only [h₂, (div_le_iff₀ (sub_pos.mpr hc')).mp hpc]
  have h₄ : (n:ℝ) < B*p := by
    linarith only [h₃, mul_le_mul_of_nonneg_right hb hp₀.le]
  exact mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast h₄), hn, h₁.le, h₃⟩

theorem target_count (ha : 1 < a) (hab : a < b) (hb : b ≤ B) :
    ∀ᶠ T : ℕ in atTop, ∀ p : ℕ, T ≤ p → p < T^1500 →
      primeRate B * (b-a) / 1501 ≤ #(targets a b B p) / (p:ℝ) * Real.log T := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (targets_lower ha hab hb)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop B, eventually_gt_atTop 1]
    with T hT hT' hT''
  intro p hp hp'
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have he (n : ℕ) (hn : n ∈ targets a b B p) : coeff n / n ≤ 1501 * Real.log T / p := by
    obtain ⟨h, hn, ha', _⟩ := mem_filter.mp hn
    have h₀ := show 0 < (n:ℝ) by exact_mod_cast hn.pos
    have h₁ : n ≤ T^1501 := by
      rw [show 1501=1500+1 from rfl, pow_succ' T 1500]
      exact (mem_range.mp h).le.trans (Nat.mul_le_mul hT' hp'.le)
    have h₂ := Real.log_le_log h₀ (show (n:ℝ) ≤ (T:ℝ)^1501 by exact_mod_cast h₁)
    rw [Real.log_pow,Nat.cast_ofNat] at h₂
    simp only [coeff, if_pos hn]
    exact (div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hn.one_le)) hp₀
      (le_trans (le_mul_of_one_le_left hp₀.le ha.le) ha')).trans (div_le_div_of_nonneg_right h₂ hp₀.le)
  have h := (hN p (hT.trans hp)).trans (sum_le_card_nsmul _ _ _ he)
  rw [nsmul_eq_mul] at h
  rw [div_le_iff₀ (by norm_num)]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end Erdos972.Analytic
