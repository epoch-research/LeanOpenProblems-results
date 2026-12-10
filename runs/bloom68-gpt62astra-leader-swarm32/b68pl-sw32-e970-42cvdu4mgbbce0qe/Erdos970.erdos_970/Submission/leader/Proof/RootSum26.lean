import Submission.Proof.RootLocal26

/-! # Summing the transferred local price over all selected root rows -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace Erdos970.RootScale26
open Finset Real Filter Asymptotics
open scoped BigOperators Classical Topology

/-- The price of one additional endpoint per selected root class is negligible. -/
lemma endpoints (ε : ℝ) (he : 0 < ε) : ∀ᶠ H:ℕ in atTop,
    √(H:ℝ) ≤ ε*(H:ℝ)*log (log H)/(log H)^2 := by
  have hcast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hL := Real.tendsto_log_atTop.comp hcast
  have hLL := Real.tendsto_log_atTop.comp hL
  have hlog := hcast.eventually ((isLittleO_log_rpow_rpow_atTop 2 (show 0<(1/2:ℝ) by norm_num)).bound he)
  filter_upwards [hlog, hLL.eventually_ge_atTop 1,hL.eventually_gt_atTop 0] with H hlog hLL hL
  simp only [Function.comp_apply] at hL hLL
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) H)
  have hl2 : (log (H:ℝ))^2 ≤ ε*√(H:ℝ) := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (log (H:ℝ))), ←Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] using hlog
  apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
  calc
    _ ≤ √(H:ℝ)*(ε*√(H:ℝ)) := mul_le_mul_of_nonneg_left hl2 (Real.sqrt_nonneg _)
    _ = ε*(H:ℝ) := by linear_combination ε*hsq
    _ ≤ ε*(H:ℝ)*log (log H) := le_mul_of_one_le_right (by positivity) hLL

/-- Uniform signed surplus on the literal `Root25.middle` selection, no cover or prime
hypothesis required beyond the count of selected indices. -/
lemma small_excess {β b:ℝ} (hb:0<b) (hβ:β<b) (good:localBound b) (ε:ℝ) (he:0<ε) :
    ∀ᶠ H:ℕ in atTop, ∀P:Finset ℕ, P.card^2 ≤ H → ∀a:ℤ,
    (∑p∈P.filter (fun p=>⌊(H:ℝ)^(1/3:ℝ)⌋₊ <p ∧ (p:ℝ)≤exp (log H/2)*log H),
        ((#((survivors ⌊(H:ℝ)^(1/3:ℝ)⌋₊ H a).filter fun x => (p:ℤ)∣x):ℝ) -
          2*(H:ℝ)/((p:ℝ)*(log H-log p+β*log (log H))))) ≤ ε*(H:ℝ)*log (log H)/(log H)^2 := by
  filter_upwards [single_rows hb hβ good, endpoints ε he] with H hrow hend P hP a
  let M := P.filter (fun p=>⌊(H:ℝ)^(1/3:ℝ)⌋₊ <p ∧ (p:ℝ)≤exp (log H/2)*log H)
  have hcnt : (P.card:ℝ) ≤ √(H:ℝ) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast hP
  calc
    _ ≤ ∑ _p∈M,(1:ℝ) := by
      apply sum_le_sum
      intro p hp
      have h := (mem_filter.mp hp).2
      linarith only [hrow p (Nat.zero_lt_of_lt h.1) h.1 h.2 a]
    _ = (M.card:ℝ) := by simp
    _ ≤ P.card := by exact_mod_cast card_filter_le ..
    _ ≤ _ := hcnt.trans hend

/-- Reserve a strict amount of the profile improvement to absorb all changes of local scale. -/
lemma reserve {b:ℝ} (hb:4 < b*(log 2+1/2)) : 0<b ∧ ∃β:ℝ, β<b ∧ 4<β*(log 2+1/2) := by
  have h : 0 < log 2 + 1/2 := by have := Real.log_pos (by norm_num : (1:ℝ)<2);linarith
  have h' := (div_lt_iff₀ h).mpr hb
  obtain ⟨β,hβ,hβ'⟩ := exists_between h'
  exact ⟨(div_pos (by norm_num : (0:ℝ)<4) h).trans h',β,hβ',(div_lt_iff₀ h).mp hβ⟩

end Erdos970.RootScale26
