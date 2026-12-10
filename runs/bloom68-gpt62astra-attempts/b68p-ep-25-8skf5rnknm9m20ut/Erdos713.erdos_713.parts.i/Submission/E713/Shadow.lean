import Submission.E713.ShadowPower

/-! # Polynomial saving for distinct shadow pairs in a `J`-free host -/
namespace E713
open Filter SimpleGraph Shadow
open scoped Classical
noncomputable section

/-- For each fixed positive cutoff, the ordered distinct pairs opposite an
exceptional pair occupy a polynomially small fraction of all ordered pairs. -/
theorem shadowSave {G : Hosts} (hf : Avoids G) (hd : FineDeg G) (hs : Saved G) : ShadowSave G := by
  intro l hl
  obtain ⟨η,hη,mass⟩ := hs l hl
  let a := min (η/1000) (1/4000)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ht : a ≤ 1/4000 := min_le_right ..
  have hg : 1000*a ≤ η := by have := min_le_left (η/1000) (1/4000); change a ≤ η/1000 at this; linarith
  refine ⟨a,ha,?_⟩
  have hconst : ∀ᶠ n : ℕ in atTop, 1152 ≤ (n : ℝ)^a :=
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_gt_atTop 1,hconst,mass,hd a ha] with n hn hc hm hD
  have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn.le
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hr : 30 ≤ (n : ℝ)^(500*a) := (show (30:ℝ) ≤ 1152 by norm_num).trans (hc.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)))
  have hrn : (n : ℝ)^(500*a) ≤ n := (Real.rpow_le_rpow_of_exponent_le hN (by linarith : 500*a ≤ 1)).trans_eq (Real.rpow_one _)
  have hT : 26 ≤ (n : ℝ)^(1/2-32*a) := (show (26:ℝ) ≤ 1152 by norm_num).trans (hc.trans (Real.rpow_le_rpow_of_exponent_le hN (by linarith)))
  obtain ⟨p,hp,h4⟩ := finite_bound (hf n) ((n : ℝ)^l) hr (by simpa [size] using hrn) hD hT
  simp only [size,Fintype.card_fin] at hp h4
  exact close_scale hN ha ht hg hc hm hp h4

end
end E713
