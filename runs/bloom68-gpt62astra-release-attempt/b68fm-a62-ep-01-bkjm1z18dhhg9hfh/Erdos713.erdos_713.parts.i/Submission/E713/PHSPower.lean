import Submission.E713.PrismLower

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Uniform smaller-order bounds, conditional on the pure power law only.
For any tolerance `η`, fix a block count `L` before taking `n` to infinity.
The relative cost of `L` induced subgraphs on `O(n/L)` vertices is then
`O(L^(1-a))`, which can be made arbitrarily small. -/

noncomputable section
open Filter Topology Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PHS

private lemma envelopes (hc : FullClaim) :
    ∃ a c C : ℝ, 3/2 ≤ a ∧ 0 < c ∧ 0 < C ∧
      (∀ m : ℕ, (E J m : ℝ) ≤ C*((m:ℝ)+1)^a) ∧
      ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^a ≤ (E J n : ℝ) := by
  obtain ⟨a,d,_,hd,he⟩ := fullClaim_prism hc
  have ht := (power_equiv_iff hd).mp he
  have ha : (3/2:ℝ) ≤ a := by
    by_contra! h
    have hz : Tendsto (fun n : ℕ ↦ (n:ℝ)^(a-3/2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun n : ℕ ↦ (E J n : ℝ)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
      have hm := ht.mul hz
      rw [mul_zero] at hm
      apply hm.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      rw [Real.rpow_sub (Nat.cast_pos.mpr hn)]
      exact div_mul_div_cancel₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) a).ne'
    exact (by positivity : (0:ℝ) < Real.sqrt 3 / 2).not_ge
      (gridScale_peak_le_of_tendsto prism_peak_lower hzero)
  have ha0 : 0 ≤ a := by linarith
  have eventualUpper : ∀ᶠ m : ℕ in atTop, (E J m : ℝ) ≤ (d+1)*(m:ℝ)^a := by
    filter_upwards [ht.eventually_lt_const (lt_add_one d), eventually_gt_atTop (0:ℕ)] with m h hm
    exact ((div_lt_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) a)).mp h).le
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventualUpper
  let M := (range N).sup (E J)
  let C := max (d+1) (M:ℝ)
  have hC : 0 < C := lt_of_lt_of_le (by linarith : 0 < d+1) (le_max_left ..)
  refine ⟨a,d/2,C,ha,by positivity,hC,?_,?_⟩
  · intro m
    by_cases hm : N ≤ m
    · refine (hN m hm).trans (mul_le_mul (le_max_left ..) ?_ (by positivity) hC.le)
      exact Real.rpow_le_rpow (Nat.cast_nonneg m) (by linarith) ha0
    · have hsmall : E J m ≤ M := le_sup (f := E J) (mem_range.mpr (lt_of_not_ge hm))
      calc
        (E J m : ℝ) ≤ (M:ℝ) := by exact_mod_cast hsmall
        _ ≤ C := le_max_right ..
        _ ≤ _ := le_mul_of_one_le_right hC.le (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m]) ha0)
  · filter_upwards [ht.eventually_const_lt (show d/2 < d by linarith),
      eventually_gt_atTop (0:ℕ)] with n h hn
    exact ((lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) a)).mp h).le

/-- One bound for *every* smaller order in a block; no unconditional
hereditary estimate for the prism is used. -/
theorem small_orders (hc : FullClaim) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ n : ℕ in atTop, ∃ B : ℝ,
      (∀ m ≤ 2*(n/L+1), (E J m : ℝ) ≤ B) ∧ (L:ℝ)*B ≤ η*(E J n : ℝ) := by
  obtain ⟨a,c,C,ha,hc',hC,upper,lower⟩ := envelopes hc
  have growth : Tendsto (fun L : ℕ ↦ (L:ℝ)^(a-1)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < a-1 by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L,hL,big⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (growth.eventually (eventually_ge_atTop (C*(5:ℝ)^a/(η*c))))).exists
  have posL : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have ratio : C*(5:ℝ)^a/(L:ℝ)^(a-1) ≤ η*c := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos posL _)).mpr
    simpa only [mul_comm (η*c)] using (div_le_iff₀ (mul_pos hη hc')).mp big
  refine ⟨L,hL,?_⟩
  filter_upwards [lower, eventually_ge_atTop L] with n hlo hn
  let B := C*(5*(n:ℝ)/L)^a
  refine ⟨B,?_,?_⟩
  · intro m hm
    have hk : L*(n/L+1) ≤ 2*n := by rw [Nat.mul_succ]; have := Nat.mul_div_le n L; omega
    have hml : (m+1)*L ≤ 5*n := calc
      (m+1)*L = L*m+L := by ring
      _ ≤ L*(2*(n/L+1))+L := Nat.add_le_add_right (Nat.mul_le_mul_left L hm) _
      _ ≤ _ := by nlinarith only [hk, hn]
    have hh : (m:ℝ)+1 ≤ 5*(n:ℝ)/L := (le_div_iff₀ posL).mpr (by exact_mod_cast hml)
    exact (upper m).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hh (by linarith)) hC.le)
  · calc
      (L:ℝ)*B = (C*(5:ℝ)^a/(L:ℝ)^(a-1))*(n:ℝ)^a := by
        dsimp only [B]
        rw [Real.div_rpow (by positivity) posL.le, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5)
          (Nat.cast_nonneg n), Real.rpow_sub posL, Real.rpow_one]
        field_simp [posL.ne', (Real.rpow_pos_of_pos posL a).ne']
      _ ≤ (η*c)*(n:ℝ)^a := mul_le_mul_of_nonneg_right ratio (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo hη.le

end Erdos713Partial.Prism.PHS
