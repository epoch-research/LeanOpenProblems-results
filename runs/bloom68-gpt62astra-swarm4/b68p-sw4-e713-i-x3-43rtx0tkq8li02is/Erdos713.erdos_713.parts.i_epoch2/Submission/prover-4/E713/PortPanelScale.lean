import Submission.E713.PortUpperDefs
import Submission.E713.PortTolerance

/-! # From finite panel estimates to a fixed relative tolerance

Take the UI cutoff first. For that fixed cutoff the limiting contribution of the dart
term is linear in the threshold parameter `γ`. All other errors tend to zero for each
*fixed* positive `γ`; in particular, the near-pair cardinality bound need not be uniform
as `γ` tends to zero.
-/

open Filter
open scoped Topology

namespace E713.Port
noncomputable section

/-- Codegree threshold at a fixed fraction of the square-root scale. -/
abbrev panelScaleT (γ : ℝ) (n : ℕ) : ℕ := ⌈γ * Real.sqrt n⌉₊

/-- Sub-square-root eligibility threshold used with `panelScaleT`. -/
abbrev panelScaleK (n : ℕ) : ℕ := ⌈(Real.sqrt n) ^ (3 / 4 : ℝ)⌉₊

private theorem ceil_div_tendsto {I : Type*} {l : Filter I} {s f : I → ℝ} {b : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hs : Tendsto s l atTop)
    (h : Tendsto (fun i => f i / s i) l (𝓝 b)) :
    Tendsto (fun i => (⌈f i⌉₊ : ℝ) / s i) l (𝓝 b) := by
  have hone : Tendsto (fun i => 1 / s i) l (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have hu : Tendsto (fun i => f i / s i + 1 / s i) l (𝓝 b) := by
    simpa only [add_zero] using h.add hone
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h hu
  · filter_upwards [hs.eventually_ge_atTop 0] with i hi
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) hi
  · filter_upwards [hs.eventually_ge_atTop 0] with i hi
    rw [← add_div]
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (hf i)).le hi

/-- The natural-number ceiling does not change the limiting threshold fraction. -/
theorem panelScaleT_div_sqrt_tendsto {I : Type*} {l : Filter I} {n : I → ℕ}
    (hn : Tendsto n l atTop) {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (fun i => (panelScaleT γ (n i) : ℝ) / Real.sqrt (n i)) l (𝓝 γ) := by
  have hs : Tendsto (fun i => Real.sqrt (n i)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  apply ceil_div_tendsto (fun _ => mul_nonneg hγ (Real.sqrt_nonneg _)) hs
  apply tendsto_const_nhds.congr'
  filter_upwards [hs.eventually_gt_atTop 0] with i hi
  exact (mul_div_cancel_right₀ γ hi.ne').symm

/-- In contrast, the eligibility threshold, even after rounding, is `o(√n)`. -/
theorem panelScaleK_div_sqrt_tendsto_zero {I : Type*} {l : Filter I} {n : I → ℕ}
    (hn : Tendsto n l atTop) :
    Tendsto (fun i => (panelScaleK (n i) : ℝ) / Real.sqrt (n i)) l (𝓝 0) := by
  have hs : Tendsto (fun i => Real.sqrt (n i)) l atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  apply ceil_div_tendsto (f := fun i => (Real.sqrt (n i)) ^ (3 / 4 : ℝ))
    (fun _ => by positivity) hs
  apply ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp hs).congr'
  filter_upwards [hs.eventually_gt_atTop 0] with i hi
  change (Real.sqrt (n i)) ^ (-(1 / 4) : ℝ) = _
  rw [← Real.rpow_sub_one hi.ne']
  norm_num

/-- Normalize one bad-wedge bound. Writing `s² = n` makes the two terms of interest
`(4 K D)(T/s)` and `2 cap² (live/n)` without replacing `T` by a coarser multiple. -/
private theorem badW_div_sq_le {n w tail L m low T darts live Δ : ℕ} {e s D cap : ℝ}
    (hs : 0 < s) (hsq : s ^ 2 = (n : ℝ)) (hcap : 0 ≤ cap)
    (hw : w ≤ tail + L * (m + (4*bigK+4)*low + T*(4*bigK*darts) + 2*live*Δ^2))
    (ht : (tail : ℝ) ≤ e * (n : ℝ)^2) (hd : (darts : ℝ) ≤ D * (n : ℝ) * s)
    (hΔ : (Δ : ℝ) ≤ cap * s) :
    (w : ℝ) / (n : ℝ)^2 ≤ e + (L : ℝ) * ((m : ℝ) / (n : ℝ)^2 +
      (4*(bigK : ℝ)+4) * ((low : ℝ) / (n : ℝ)^2) + (4*(bigK : ℝ)*D) * ((T : ℝ) / s) +
      (2*cap^2) * ((live : ℝ) / (n : ℝ))) := by
  have hn : 0 < (n : ℝ) := hsq ▸ sq_pos_of_pos hs
  have hΔsq := (sq_le_sq₀ (Nat.cast_nonneg Δ) (mul_nonneg hcap hs.le)).2 hΔ
  have hw' := (Nat.cast_le (α := ℝ)).2 hw
  push_cast at hw'
  apply (div_le_iff₀ (sq_pos_of_pos hn)).2
  refine hw'.trans ?_
  calc
    _ ≤ e * (n : ℝ)^2 + (L : ℝ) * ((m : ℝ) + (4*(bigK : ℝ)+4)*(low : ℝ) +
        (T : ℝ)*(4*(bigK : ℝ)*(D * (n : ℝ) * s)) + 2*(live : ℝ)*(cap*s)^2) := by
      gcongr <;> norm_num [bigK]
    _ = _ := by rw [← hsq]; field_simp

private theorem exists_small_panel_parameter {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ε / 2 + a * γ < ε := by
  let γ : ℝ := min 1 (ε / (4 * (a + 1)))
  have hγ : 0 < γ := lt_min zero_lt_one (by positivity)
  have hle : γ * (4 * (a + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right ..)
  exact ⟨γ, hγ, min_le_left .., by linarith⟩

/-- Given the finite panel inequalities, pick one positive threshold fraction working
on a whole filter tail. The two negligible input counts are the matching mass and the
low-blocked wedge mass; neither is the mass of the *output* panels. -/
theorem panels_eventually_within {I : Type*} {l : Filter I} {n : I → ℕ}
    (G : (i : I) → SimpleGraph (Fin (n i))) (P : (i : I) → ℝ → Panels (G i))
    (mass low Δ : I → ℕ) {C₀ D : ℝ} (hn : Tendsto n l atTop) (hC : 0 < C₀) (hD : 0 ≤ D)
    (hΔ : ∀ᶠ i in l, (Δ i : ℝ) ≤ (C₀ + 1) * Real.sqrt (n i))
    (hdarts : ∀ᶠ i in l, (Darts (G i) : ℝ) ≤ D * (n i : ℝ) * Real.sqrt (n i))
    (hUI : ∀ e : ℝ, 0 < e → ∃ L₀ : ℕ, ∀ᶠ i in l, (tailW (G i) L₀ : ℝ) ≤ e * (n i : ℝ)^2)
    (hmass : Tendsto (fun i => (mass i : ℝ) / (n i : ℝ)^2) l (𝓝 0))
    (hlow : Tendsto (fun i => (low i : ℝ) / (n i : ℝ)^2) l (𝓝 0))
    (hlive : ∀ γ : ℝ, 0 < γ → Tendsto (fun i => ((Live (G i) (panelScaleT γ (n i))
      (panelScaleK (n i))).card : ℝ) / (n i : ℝ)) l (𝓝 0))
    (hA : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∃ B : ℕ, ∀ᶠ i in l, (P i γ).A.card ≤ n i * B)
    (hbad : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ L₀ : ℕ, ∀ᶠ i in l,
      (P i γ).badW ≤ tailW (G i) L₀ + L₀ * (mass i + (4*bigK+4)*low i +
        panelScaleT γ (n i) * (4*bigK*Darts (G i)) +
        2 * (Live (G i) (panelScaleT γ (n i)) (panelScaleK (n i))).card * (Δ i)^2))
    (hbudget : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ᶠ i in l,
      (P i γ).mass ≤ 3 * PoorDarts (G i) + panelScaleK (n i) * (P i γ).A.card)
    (hmiss : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ᶠ i in l,
      (P i γ).missing ≤ 2 * (Live (G i) (panelScaleT γ (n i)) (panelScaleK (n i))).card) :
    ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ᶠ i in l, (P i γ).Within ε := by
  intro ε hε
  obtain ⟨L, htail⟩ := hUI (ε / 2) (half_pos hε)
  obtain ⟨γ, hγ, hγ1, hslack⟩ :=
    exists_small_panel_parameter (a := (L : ℝ) * (4*(bigK : ℝ)*D)) (by positivity) hε
  refine ⟨γ, hγ, hγ1, ?_⟩
  obtain ⟨B, hB⟩ := hA γ hγ hγ1
  let v (i : I) := (Live (G i) (panelScaleT γ (n i)) (panelScaleK (n i))).card
  have hV : Tendsto (fun i => (v i : ℝ) / (n i : ℝ)) l (𝓝 0) := hlive γ hγ
  -- Normalized upper envelope for the part of badW below the tail cutoff.
  let S (i : I) : ℝ := (mass i : ℝ) / (n i : ℝ)^2 +
    (4*(bigK : ℝ)+4) * ((low i : ℝ) / (n i : ℝ)^2) +
    (4*(bigK : ℝ)*D) * ((panelScaleT γ (n i) : ℝ) / Real.sqrt (n i)) +
    (2*(C₀+1)^2) * ((v i : ℝ) / (n i : ℝ))
  have hS : Tendsto S l (𝓝 ((4*(bigK : ℝ)*D)*γ)) := by
    simpa only [S, mul_zero, zero_add, add_zero] using
      (((hmass.add (hlow.const_mul (4*(bigK : ℝ)+4))).add
        ((panelScaleT_div_sqrt_tendsto hn hγ.le).const_mul (4*(bigK : ℝ)*D))).add
        (hV.const_mul (2*(C₀+1)^2)))
  have hbadε : ∀ᶠ i in l, ε / 2 + (L : ℝ) * S i ≤ ε :=
    ((hS.const_mul (L : ℝ)).const_add (ε / 2)).eventually_le_const (by
      simpa only [mul_assoc] using hslack)
  have hkε : ∀ᶠ i in l, ((panelScaleK (n i) : ℝ) / Real.sqrt (n i)) * (B : ℝ) ≤ ε :=
    ((panelScaleK_div_sqrt_tendsto_zero hn).mul_const (B : ℝ)).eventually_le_const (by simpa)
  have hvε : ∀ᶠ i in l, 2 * ((v i : ℝ) / (n i : ℝ)) ≤ ε :=
    (hV.const_mul 2).eventually_le_const (by simpa)
  filter_upwards [hn.eventually_gt_atTop 0, hΔ, hdarts, htail, hB, hbad γ hγ hγ1 L,
      hbudget γ hγ hγ1, hmiss γ hγ hγ1, hbadε, hkε, hvε] with
    i hni hδ hd ht hAi hw hb hm he hk hv
  have hi : 0 < (n i : ℝ) := Nat.cast_pos.2 hni
  have hs : 0 < Real.sqrt (n i) := Real.sqrt_pos.2 hi
  refine ⟨?_, ?_, ?_⟩
  · have h := badW_div_sq_le hs (Real.sq_sqrt hi.le) (by linarith : 0 ≤ C₀+1) hw ht hd hδ
    exact (div_le_iff₀ (sq_pos_of_pos hi)).1 (h.trans he)
  · have hb' := (Nat.cast_le (α := ℝ)).2
        (hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hAi) _))
    push_cast at hb'
    refine hb'.trans (add_le_add le_rfl ?_)
    calc
      _ = (((panelScaleK (n i) : ℝ) / Real.sqrt (n i)) * (B : ℝ)) *
            ((n i : ℝ) * Real.sqrt (n i)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (mul_nonneg hi.le hs.le)
  · have hm' := (Nat.cast_le (α := ℝ)).2 hm
    push_cast at hm'
    exact hm'.trans ((div_le_iff₀ hi).1 (by simpa only [mul_div_assoc] using hv))

end
end E713.Port
