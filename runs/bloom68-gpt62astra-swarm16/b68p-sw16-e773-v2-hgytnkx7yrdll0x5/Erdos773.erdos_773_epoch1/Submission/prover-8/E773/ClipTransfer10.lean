import Submission.E773.Clip10

/-! Pass a power cancellation estimate for one heavy input to two heavy inputs,
without changing the tested input or its flatness threshold. -/
noncomputable section
namespace E773.Clip10
open Finset Filter Erdos773.SignedChart

def OneHeavy (Y : ℕ) (τ E : ℝ) : Prop := ∀ (w : Fin 4 → Wave) (i : Fin 4),
  (∀ k, Supported Y (w k)) → massSq Y (w i) ≤ 1 →
  (∀ k, k ≠ i → UnitBound (w k)) → Flat Y (w i) τ → ‖T Y w‖ ≤ E

def TwoHeavyUnitMass (Y : ℕ) (τ E : ℝ) : Prop := ∀ (w : Fin 4 → Wave) (i j : Fin 4), i ≠ j →
  (∀ k, Supported Y (w k)) → massSq Y (w i) ≤ 1 → massSq Y (w j) ≤ 1 →
  (∀ k, k ≠ i → k ≠ j → UnitBound (w k)) → Flat Y (w i) τ → ‖T Y w‖ ≤ E

private theorem T_update_mul {Y : ℕ} (w : Fin 4 → Wave) (hs : ∀ k, Supported Y (w k))
    (j : Fin 4) (v : Wave) (hv : Supported Y v) (c : ℂ) :
    T Y (Function.update w j (fun z ↦ c*v z)) = c * T Y (Function.update w j v) := by
  classical
  have hcv : Supported Y (fun z ↦ c*v z) := fun z hz ↦ by simp [hv z hz]
  rw [T,T,records_sum Y _ (update_supported hs j hcv),records_sum Y _ (update_supported hs j hv),
    ← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro p hp
  let r := out p
  rw [← mul_prod_erase univ (fun i => (Function.update w j (fun z ↦ c*v z)) i (r i)) (mem_univ j),
    ← mul_prod_erase univ (fun i => (Function.update w j v) i (r i)) (mem_univ j)]
  simp only [Function.update_self, mul_assoc]; congr 2
  apply prod_congr rfl; intro k hk
  simp only [Function.update_of_ne (ne_of_mem_erase hk : k ≠ j)]

/-- Finite reduction at an arbitrary positive clipping threshold `B`. -/
theorem lift_bound (c : ℝ) (hc : 0<c) : ∀ᶠ Y : ℕ in atTop,
    ∀ τ E B : ℝ, 0<B → OneHeavy Y τ E →
      TwoHeavyUnitMass Y τ (B*E + 2*(Y:ℝ)^c*((Y:ℝ)/(palette Y).card)^2/B) := by
  filter_upwards [normalized_clip c hc] with Y hclip
  intro τ E B hB hOne w i j hij hs hi hj hu hFlat
  let v : Wave := fun z ↦ clip B (w j) z / (B:ℂ)
  let w' : Fin 4 → Wave := Function.update w j v
  have hi' : w' i = w i := Function.update_of_ne hij v w
  have hv : Supported Y v := fun z hz ↦ by simp [v,clip_eq_zero_of_eq_zero (hs j z hz)]
  have hv₁ : UnitBound v := fun z ↦ by
    change ‖clip B (w j) z / (B:ℂ)‖ ≤ 1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB,div_le_one₀ hB]
    exact norm_clip_le hB.le (w j) z
  have hu' : ∀ k, k ≠ i → UnitBound (w' k) := by
    intro k hki; by_cases hkj : k = j
    · simpa [w',hkj] using hv₁
    · simpa [w',Function.update_of_ne hkj] using hu k hki hkj
  have hres := hOne w' i (update_supported hs j hv) (hi' ▸ hi) hu' (hi' ▸ hFlat)
  have hr : (fun z ↦ (B:ℂ) * v z) = clip B (w j) := by
    funext z; dsimp [v]; field_simp [Complex.ofReal_ne_zero.mpr hB.ne']
  have hscaled := T_update_mul w hs j v hv (B:ℂ)
  rw [hr] at hscaled
  calc
    _ ≤ ‖T Y (Function.update w j (clip B (w j)))‖ +
      ‖T Y w - T Y (Function.update w j (clip B (w j)))‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (T Y (Function.update w j (clip B (w j))))
            (T Y w - T Y (Function.update w j (clip B (w j))))
    _ ≤ _ := by
      refine add_le_add ?_ (hclip w i j hij hs hi hj hu B hB)
      rw [hscaled,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hB]
      exact mul_le_mul_of_nonneg_left hres hB.le

private lemma eventually_log_le {e : ℝ} (he : 0<e) : ∀ᶠ Y : ℕ in atTop,
    64*Real.log (Y:ℝ) ≤ (Y:ℝ)^e := by
  have hlog := ((isLittleO_log_rpow_atTop he).const_mul_left 64).eventuallyLE
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlog] with Y hY
  apply (le_abs_self _).trans
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg Y) _)] using hY

/-- If the one-heavy form is `O(C Y^{-e})`, its two-heavy version is
`O((C+2)Y^{-e/4})` on the same rich filter `l`. This is uniform in the
flatness threshold `τ(Y)`. Only the given prime richness and `l ≤ atTop`
are needed. -/
theorem one_to_two {l : Filter ℕ} (hl : l ≤ atTop)
    (hRich : ∀ᶠ Y : ℕ in l, (Y:ℝ) ≤ 64*Real.log (Y:ℝ)*((palette Y).card:ℝ))
    (τ : ℕ → ℝ) {e C : ℝ} (he : 0 < e) (hC : 0 ≤ C)
    (hone : ∀ᶠ Y : ℕ in l, OneHeavy Y (τ Y) (C*(Y:ℝ)^(-e))) :
    ∀ᶠ Y : ℕ in l, TwoHeavyUnitMass Y (τ Y) ((C+2)*(Y:ℝ)^(-(e/4))) := by
  have ht : 0<e/16 := by positivity
  filter_upwards [(lift_bound (e/16) ht).filter_mono hl,hRich,hone,
    (eventually_ge_atTop (1:ℕ)).filter_mono hl,(eventually_log_le ht).filter_mono hl]
    with Y hLift hR hOne hY hlog
  have hy : (1:ℝ) ≤ Y := by exact_mod_cast hY
  have hy0 : 0 < (Y:ℝ) := zero_lt_one.trans_le hy
  have hpal : 0 < ((palette Y).card:ℝ) := by
    by_contra! hz
    have heq := le_antisymm hz (Nat.cast_nonneg _)
    rw [heq, mul_zero] at hR; linarith
  have hrat : (Y:ℝ)/(palette Y).card ≤ (Y:ℝ)^(e/16) :=
    (div_le_iff₀ hpal).mpr (hR.trans (mul_le_mul_of_nonneg_right hlog hpal.le))
  let B := (Y:ℝ)^(e/2)
  have hB : 0 < B := Real.rpow_pos_of_pos hy0 _
  apply fun w i j hij hs hi hj hu hf ↦ (hLift (τ Y) _ B hB hOne w i j hij hs hi hj hu hf).trans ?_
  have hbE : B * (C * (Y:ℝ)^(-e)) ≤ C * (Y:ℝ)^(-(e/4)) := by
    dsimp only [B]; rw [mul_left_comm, ← Real.rpow_add hy0]
    apply mul_le_mul_of_nonneg_left _ hC; apply Real.rpow_le_rpow_of_exponent_le hy; linarith
  have herr : 2*(Y:ℝ)^(e/16)*((Y:ℝ)/(palette Y).card)^2/B ≤ 2*(Y:ℝ)^(-(e/4)) := calc
    _ ≤ 2*(Y:ℝ)^(e/16)*((Y:ℝ)^(e/16))^2/B := by gcongr
    _ = 2*(Y:ℝ)^(e/16+(e/16)*2-e/2) := by
      dsimp only [B]; rw [mul_assoc, ← Real.rpow_mul_natCast hy0.le, ← Real.rpow_add hy0,
        mul_div_assoc, ← Real.rpow_sub hy0]; norm_num
    _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ C*(Y:ℝ)^(-(e/4)) + 2*(Y:ℝ)^(-(e/4)) := add_le_add hbE herr
    _ = _ := by ring

end E773.Clip10

#print axioms E773.Clip10.one_to_two
