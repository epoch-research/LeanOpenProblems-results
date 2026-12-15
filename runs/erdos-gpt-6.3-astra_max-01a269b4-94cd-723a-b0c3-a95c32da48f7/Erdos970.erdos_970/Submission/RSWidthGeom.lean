import Submission.Base
import Submission.RSmallDef

/-!
# Geometry of the strips for the small-height average

Integrating over the first prime's normalized position gives the total of the
unweighted widths, with leading constant `log 2`. Integrating instead over the
height of the widths will let us transfer a bound on intervals of integers to
these weights. Both integrations use only finite sums of indicators.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol.WidthGeom
open Real Finset MeasureTheory

/-- Integrate an upper bound on the sum over the intervals covering `t`.
Both the interval of integration and the intervals indexed by `m` are open
on the left, so the fibres can be counted using ordinary natural floors. -/
private lemma sum_intersect_le (s : Finset ℕ) (a b : ℝ) (u v c : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Set.Ioc a b))
    (h : ∀ t ∈ Set.Ioc a b, (∑ m ∈ s with t ∈ Set.Ioc (u m) (v m), c m) ≤ f t) :
    (∑ m ∈ s, c m * max 0 (min b (v m) - max a (u m))) ≤ ∫ t in Set.Ioc a b, f t := by
  let I (m : ℕ) := (Set.Ioc (u m) (v m)).indicator (fun _ ↦ c m)
  have hI (m : ℕ) (_ : m ∈ s) : Integrable (I m) (volume.restrict (Set.Ioc a b)) :=
    (integrableOn_const (C := c m) measure_Ioc_lt_top.ne).indicator measurableSet_Ioc
  calc
    _ = ∫ t in Set.Ioc a b, ∑ m ∈ s, I m t := by
      rw [integral_finsetSum s hI]
      refine sum_congr rfl fun m _ ↦ ?_
      dsimp only [I]
      rw [setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc, setIntegral_const,
        Real.volume_real_Ioc, smul_eq_mul, max_comm 0, mul_comm]
    _ ≤ _ := by
      refine setIntegral_mono_on (integrable_finsetSum s hI) hf measurableSet_Ioc fun t ht ↦ ?_
      simpa only [I, Set.indicator_apply, sum_filter] using h t ht

/-- At normalized position `t`, the contributing integers satisfy `l/t < m ≤ h/t`.
The upper cutoff `m ≤ h` is then automatic. -/
private lemma fibre_eq {l h t : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (ht : 1 ≤ t) :
    ((seg h).filter fun m : ℕ ↦ t ∈ Set.Ioc (l/m) (h/m)) = Ioc ⌊l/t⌋₊ ⌊h/t⌋₊ := by
  have ht' := zero_lt_one.trans_le ht
  ext m
  rw [mem_filter, mem_seg, Set.mem_Ioc, mem_Ioc, Nat.floor_lt (div_nonneg hl ht'.le),
    Nat.le_floor_iff (div_nonneg (hl.trans hlh) ht'.le)]
  by_cases hm : 0 < m
  · have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    rw [div_lt_iff₀ hm', le_div_iff₀ hm', div_lt_iff₀ ht', le_div_iff₀ ht', mul_comm t]
    exact ⟨fun H ↦ H.2, fun H ↦ ⟨⟨hm, (le_mul_of_one_le_right hm'.le ht).trans H.2⟩, H⟩⟩
  · have he : m = 0 := Nat.eq_zero_of_not_pos hm
    simp [he, not_lt_of_ge (div_nonneg hl ht'.le)]

/-- Integrating the elementary bound `(h-l)/t + 1` on each fibre. -/
lemma sum_width_le {l h : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) :
    ∑ m ∈ seg h, width l h m ≤ 0.694 * (h-l) + 1 := by
  have hi : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Ioc 1 2) := by
    have hc : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc 1 2) :=
      continuousOn_id.inv₀ (fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne')
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1:ℝ)) (Set.Ioc 1 2) :=
    integrableOn_const measure_Ioc_lt_top.ne
  calc
    _ ≤ ∫ t in Set.Ioc (1:ℝ) 2, (h-l)*t⁻¹ + 1 := by
      have hb (t : ℝ) (ht : t ∈ Set.Ioc (1:ℝ) 2) :
          (∑ m ∈ seg h with t ∈ Set.Ioc (l/(m:ℕ)) (h/m), (1:ℝ)) ≤ (h-l)*t⁻¹ + 1 := by
        have ht0 := (zero_lt_one.trans ht.1).le
        rw [sum_const, nsmul_eq_mul, mul_one, fibre_eq hl hlh ht.1.le, Nat.card_Ioc,
          Nat.cast_sub (Nat.floor_mono (div_le_div_of_nonneg_right hlh ht0)),
          ← div_eq_mul_inv, sub_div]
        linarith [Nat.floor_le (div_nonneg (hl.trans hlh) ht0), Nat.lt_floor_add_one (l/t)]
      simpa only [one_mul, width, Pi.add_apply] using sum_intersect_le (seg h) 1 2 (fun m ↦ l/m)
        (fun m ↦ h/m) (fun _ ↦ 1) _ ((hi.const_mul (h-l)).add h1) hb
    _ = (h-l)*log 2 + 1 := by
      have h12 : (1:ℝ) ≤ 2 := by norm_num
      rw [integral_add (hi.const_mul (h-l)) h1, integral_const_mul,
        ← intervalIntegral.integral_of_le h12,
        integral_inv (by rw [Set.uIcc_of_le h12]; norm_num), div_one,
        setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]
      norm_num
    _ ≤ _ := by
      have hlog : log 2 ≤ 0.694 := by linarith [Real.log_two_lt_d9]
      rw [mul_comm (h-l)]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hlog (sub_nonneg.mpr hlh)) _

/-- A finite layer integral: a uniform upper bound on the sum of `c` over
positive superlevels of `w` costs only that bound times a cap on `w`. The
coefficients `c` can have either sign. -/
lemma sum_weighted_le (s : Finset ℕ) (c w : ℕ → ℝ) {B E : ℝ} (hB : 0 ≤ B)
    (hw : ∀ m ∈ s, 0 ≤ w m ∧ w m ≤ B)
    (h : ∀ t : ℝ, 0 < t → (∑ m ∈ s with t ≤ w m, c m) ≤ E) :
    ∑ m ∈ s, c m * w m ≤ E * B := by
  have hf : IntegrableOn (fun _ : ℝ ↦ E) (Set.Ioc 0 B) := integrableOn_const measure_Ioc_lt_top.ne
  have hb (t : ℝ) (ht : t ∈ Set.Ioc 0 B) : (∑ m ∈ s with t ∈ Set.Ioc 0 (w m), c m) ≤ E := by
    simpa only [Set.mem_Ioc, ht.1, true_and] using h t ht.1
  refine (le_of_eq ?_).trans ((sum_intersect_le s 0 B (fun _ ↦ 0) w c _ hf hb).trans_eq ?_)
  · refine sum_congr rfl fun m hm ↦ ?_
    rw [min_eq_right (hw m hm).2, max_self, sub_zero, max_eq_right (hw m hm).1]
  · rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hB, smul_eq_mul, mul_comm]

/-- Every strip lies in `(1,2]`. -/
lemma width_le_one (l h : ℝ) (m : ℕ) : width l h m ≤ 1 := by
  apply max_le zero_le_one
  linarith [min_le_left (2:ℝ) (h/m), le_max_left (1:ℝ) (l/m)]

/-- For a narrow band one needs a better cap than `1`. If the overlap runs
from `a` to `b`, then `b*l ≤ a*h`, hence `(b-a)*h ≤ b*(h-l)`. -/
lemma width_mul_le {l h : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (m : ℕ) :
    width l h m * h ≤ 2 * (h-l) := by
  let a := max 1 (l/m)
  let b := min 2 (h/m)
  have hcross : b*l ≤ a*h := calc
    _ ≤ h/m*l := mul_le_mul_of_nonneg_right (min_le_right _ _) hl
    _ = l/m*h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hl.trans hlh)
  have hb : b ≤ 2 := min_le_left _ _
  change max 0 (b-a) * h ≤ _
  rcases le_total (b-a) 0 with he | he
  · rw [max_eq_left he, zero_mul]
    linarith
  · rw [max_eq_right he]
    linarith [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hlh)]

/-- The four inequalities obtained by comparing the two upper endpoints
against the two lower endpoints. -/
private lemma le_width_iff {l h t : ℝ} {m : ℕ} (ht : 0 < t) :
    t ≤ width l h m ↔
      (t + 1 ≤ 2 ∧ t + l/m ≤ 2) ∧ (t + 1 ≤ h/m ∧ t ≤ (h-l)/m) := by
  rw [width, le_max_iff, or_iff_right ht.not_ge, le_sub_iff_add_le, add_max,
    le_min_iff, max_le_iff, max_le_iff, sub_div, le_sub_iff_add_le]

/-- Positive superlevel sets are intervals: in `le_width_iff` the first pair
of inequalities persists as `m` increases, the second as `m` decreases. -/
lemma width_between {l h t : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (ht : 0 < t)
    {i j k : ℕ} (hi : 0 < i) (hij : i ≤ j) (hjk : j ≤ k)
    (h₁ : t ≤ width l h i) (h₂ : t ≤ width l h k) : t ≤ width l h j := by
  rw [le_width_iff ht] at h₁ h₂ ⊢
  have hi' : (0:ℝ) < i := Nat.cast_pos.mpr hi
  have hij' : (i:ℝ) ≤ j := Nat.cast_le.mpr hij
  have hjk' : (j:ℝ) ≤ k := Nat.cast_le.mpr hjk
  have hj' := hi'.trans_le hij'
  exact ⟨⟨h₁.1.1, (add_le_add_right (div_le_div_of_nonneg_left hl hi' hij') _).trans h₁.1.2⟩,
    h₂.2.1.trans (div_le_div_of_nonneg_left (hl.trans hlh) hj' hjk'),
    h₂.2.2.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hlh) hj' hjk')⟩

end E970.RatCol.WidthGeom
