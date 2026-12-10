import Submission.Proof713.LatinExtract713.Clean

/-! # Near-optimal low-excess graph sequences give near-full labeled Latin arrays

Everything here applies to varying finite vertex types (including subtypes of representatives).
The parameter `D` is an integer cap: its normalized size tends to one and it only has to bound
degrees eventually. All ratios are real; no positivity is assumed at the finitely many initial
orders. `eventually_cleanNet` gives both vertex coverage and density in the padded square. -/

namespace Erdos713.LatinExtract
open Finset SimpleGraph Filter Erdos713.Twins
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V]

abbrev ordR (V : Type*) [Fintype V] : ℝ := Fintype.card V

def flagRatio (G : SimpleGraph V) : ℝ := (#(flags G) : ℝ) / (ordR V * √(ordR V))
def spillRatio (G : SimpleGraph V) : ℝ := (excess G 1 : ℝ) / ordR V ^ 2
def capRatio (V : Type*) [Fintype V] (D : ℕ) : ℝ := (D : ℝ) / √(ordR V)
def wedgeRatio (G : SimpleGraph V) : ℝ := (Q G : ℝ) / ordR V ^ 2
def missRatio (G : SimpleGraph V) : ℝ := (M G : ℝ) / ordR V ^ 2
def budgetRatio (G : SimpleGraph V) (D : ℕ) : ℝ := (budget G D : ℝ) / ordR V ^ 3

def lossRate (G : SimpleGraph V) (D : ℕ) : ℝ :=
  4 * (((D : ℝ)+1) / ordR V) + 6 * (budgetRatio G D / wedgeRatio G)

private theorem root_sq : (√(ordR V))^2 = ordR V := Real.sq_sqrt (Nat.cast_nonneg _)

private theorem normalized_lower (G : SimpleGraph V) (hn : 0 < ordR V) :
    flagRatio G ^ 2 ≤ wedgeRatio G := by
  have hs : (#(flags G) : ℝ)^2 ≤ ordR V * (Q G : ℝ) := by exact_mod_cast flags_sq_le G
  unfold flagRatio wedgeRatio; rw [div_pow, mul_pow, root_sq]
  rw [← div_div, div_le_div_iff₀ hn (sq_pos_of_pos hn)]
  rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hn))]; linarith only [hs]

private theorem normalized_upper (G : SimpleGraph V) (hn : 0 < ordR V) :
    missRatio G + wedgeRatio G ≤ 1 + flagRatio G / √(ordR V) + 2 * spillRatio G := by
  have hs : (M G : ℝ) + Q G ≤ ordR V^2 + #(flags G) + 2 * (excess G 1 : ℝ) := by exact_mod_cast missing_add_Q_le G
  have he : flagRatio G / √(ordR V) = (#(flags G) : ℝ) / ordR V ^ 2 := by
    rw [flagRatio, div_div, mul_assoc, Real.mul_self_sqrt hn.le, sq]
  rw [he]; unfold missRatio wedgeRatio spillRatio
  rw [← add_div]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right hs (sq_nonneg _)
    _ = _ := by field_simp

private theorem normalized_budget (G : SimpleGraph V) (D : ℕ) (hn : 0 < ordR V) :
    budgetRatio G D = flagRatio G / √(ordR V) + 2*spillRatio G + 2*missRatio G + (capRatio V D)^2 * spillRatio G := by
  unfold budgetRatio budget flagRatio spillRatio missRatio capRatio
  push_cast
  rw [div_pow, root_sq, div_div, mul_assoc (ordR V), Real.mul_self_sqrt hn.le]
  field_simp

private theorem separation_of_normalized (G : SimpleGraph V) (D : ℕ) (hn : 0 < ordR V)
    (h : 3 * budgetRatio G D < wedgeRatio G) :
    3 * budget G D < Fintype.card V * Q G := by
  have e : 3 * budgetRatio G D = (3 * budget G D : ℝ) / ordR V ^ 3 := by unfold budgetRatio; ring
  rw [e, wedgeRatio, div_lt_div_iff₀ (pow_pos hn 3) (pow_pos hn 2)] at h
  have : 3 * (budget G D : ℝ) < ordR V * (Q G : ℝ) := by
    apply lt_of_mul_lt_mul_right (a := ordR V^2) _ (sq_nonneg _)
    convert h using 1; ring
  exact_mod_cast this

/-- The density-loss estimate in the division form useful for taking limits. -/
theorem exists_cleanNet_rate (G : SimpleGraph V) (D : ℕ) (hd : ∀ x, deg G x ≤ D)
    (hn : 0 < ordR V) (hsep : 3 * budgetRatio G D < wedgeRatio G) :
    ∃ N : CleanNet G D, (1 - lossRate G D) * ordR V ≤ N.corners.card := by
  have hs := separation_of_normalized G D hn hsep
  obtain ⟨N, hN⟩ := exists_cleanNet G D hd hs
  have hQ : 0 < Q G := by by_contra! h; rw [show Q G = 0 by omega, mul_zero] at hs; omega
  have hq : 0 < (Q G : ℝ) := by exact_mod_cast hQ
  have H : (ordR V - #(N.corners)) * Q G ≤ (4 : ℝ) * (D+1) * Q G + 6 * budget G D := by
    have := (Nat.cast_le (α := ℝ)).mpr hN
    push_cast [Nat.cast_sub N.corners.card_le_univ] at this; exact this
  have hb := (le_div_iff₀ hq).mpr H
  refine ⟨N, ?_⟩
  calc
    _ = ordR V - (4 * (D+1) * (Q G : ℝ) + 6 * (budget G D : ℝ)) / Q G := by
      unfold lossRate budgetRatio wedgeRatio
      field_simp
    _ ≤ _ := by linarith only [hb]

section Sequence
universe u
variable {U : ℕ → Type u} [∀ k, Fintype (U k)]

/-- Normalization inputs; `flags` counts both orientations and `excess` omits the diagonal.
No pseudorandomness or C4-freeness hypotheses are part of this interface. -/
structure Normalized (G : (k : ℕ) → SimpleGraph (U k)) (D : ℕ → ℕ) : Prop where
  grows : Tendsto (fun k ↦ Fintype.card (U k)) atTop atTop
  flags : Tendsto (fun k ↦ flagRatio (G k)) atTop (𝓝 1)
  excess : Tendsto (fun k ↦ spillRatio (G k)) atTop (𝓝 0)
  cap : Tendsto (fun k ↦ capRatio (U k) (D k)) atTop (𝓝 1)
  deg_le : ∀ᶠ k in atTop, ∀ x, deg (G k) x ≤ D k

variable {G : (k : ℕ) → SimpleGraph (U k)} {D : ℕ → ℕ}

namespace Normalized
variable (H : Normalized G D)
include H

theorem grows_real : Tendsto (fun k ↦ ordR (U k)) atTop atTop := tendsto_natCast_atTop_atTop.comp H.grows

theorem grows_root : Tendsto (fun k ↦ √(ordR (U k))) atTop atTop := Real.tendsto_sqrt_atTop.comp H.grows_real

theorem order_pos : ∀ᶠ k in atTop, 0 < ordR (U k) := H.grows_real.eventually_gt_atTop 0

/-- The order-normalized wedge mass tends to one, and nonordinary ordered pairs are rare. -/
theorem near_equality :
    Tendsto (fun k ↦ wedgeRatio (G k)) atTop (𝓝 1) ∧ Tendsto (fun k ↦ missRatio (G k)) atTop (𝓝 0) := by
  have hu : Tendsto (fun k ↦ 1 + flagRatio (G k) / √(ordR (U k)) + 2 * spillRatio (G k)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (H.flags.div_atTop H.grows_root) |>.add (H.excess.const_mul 2)
  have hlo : Tendsto (fun k ↦ flagRatio (G k)^2) atTop (𝓝 1) := by simpa using H.flags.pow 2
  have hQ : Tendsto (fun k ↦ wedgeRatio (G k)) atTop (𝓝 1) := by
    apply hlo.squeeze' hu (H.order_pos.mono fun k hk ↦ normalized_lower (G k) hk)
    filter_upwards [H.order_pos] with k hk
    have hM : 0 ≤ missRatio (G k) := by unfold missRatio; positivity
    linarith only [hM, normalized_upper (G k) hk]
  refine ⟨hQ, ?_⟩
  have hz : Tendsto (fun k ↦ 1 + flagRatio (G k) / √(ordR (U k)) + 2 * spillRatio (G k) - wedgeRatio (G k)) atTop (𝓝 0) := by
    simpa using hu.sub hQ
  apply (tendsto_const_nhds (x := (0 : ℝ))).squeeze' hz
  · filter_upwards with k; unfold missRatio; positivity
  · filter_upwards [H.order_pos] with k hk; linarith only [normalized_upper (G k) hk]

/-- The wedge-weighted three-star budget is `o(n³)`. -/
theorem budget_zero : Tendsto (fun k ↦ budgetRatio (G k) (D k)) atTop (𝓝 0) := by
  apply Tendsto.congr' (H.order_pos.mono fun k hk ↦ (normalized_budget (G k) (D k) hk).symm)
  simpa using ((H.flags.div_atTop H.grows_root).add (H.excess.const_mul 2) |>.add
    (H.near_equality.2.const_mul 2)).add ((H.cap.pow 2).mul H.excess)

/-- Uniform relative loss for the selected actual corner set tends to zero. -/
theorem loss_zero : Tendsto (fun k ↦ lossRate (G k) (D k)) atTop (𝓝 0) := by
  have hD : Tendsto (fun k ↦ (D k : ℝ) / ordR (U k)) atTop (𝓝 0) := by
    apply (H.cap.div_atTop H.grows_root).congr'
    filter_upwards [H.order_pos] with k hk
    rw [capRatio, div_div, Real.mul_self_sqrt hk.le]
  have hc : Tendsto (fun k ↦ ((D k : ℝ)+1) / ordR (U k)) atTop (𝓝 0) := by
    simpa [add_div] using hD.add (H.grows_real.const_div_atTop 1)
  simpa [lossRate] using (hc.const_mul 4).add ((H.budget_zero.div H.near_equality.1 (by norm_num)).const_mul 6)

theorem squares : Tendsto (fun k ↦ (D k : ℝ)^2 / ordR (U k)) atTop (𝓝 1) := by
  simpa only [capRatio, div_pow, root_sq, one_pow] using H.cap.pow 2

theorem eventually_net_rate : ∀ᶠ k in atTop, ∃ N : CleanNet (G k) (D k),
    (1 - lossRate (G k) (D k)) * ordR (U k) ≤ N.corners.card := by
  have hs := (H.budget_zero.const_mul 3).eventually_lt H.near_equality.1 (by norm_num)
  filter_upwards [hs, H.order_pos, H.deg_le] with k hk hn hd
  exact exists_cleanNet_rate (G k) (D k) hd hn hk

end Normalized

/-- **Sequence wrapper.** For every fixed error, however small, the same net covers at least
`(1-ε)n` distinct original vertices and fills at least `(1-ε)D²` cells of the padded square. -/
theorem eventually_cleanNet (H : Normalized G D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ N : CleanNet (G k) (D k),
      (1-ε) * ordR (U k) ≤ N.corners.card ∧ (1-ε) * (D k : ℝ)^2 ≤ N.corners.card := by
  have hone : Tendsto (fun k ↦ 1 - lossRate (G k) (D k)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub H.loss_zero
  have hs := (H.squares.const_mul (1-ε)).eventually_lt hone (by linarith)
  have hn := hone.eventually_const_lt (show 1-ε < 1 by linarith)
  filter_upwards [H.eventually_net_rate, hs, hn, H.order_pos] with k ⟨N,hN⟩ h₁ h₂ hk
  refine ⟨N, (mul_le_mul_of_nonneg_right h₂.le hk.le).trans hN, ?_⟩
  have h' := mul_lt_mul_of_pos_right h₁ hk
  rw [mul_assoc, div_mul_cancel₀ _ hk.ne'] at h'
  exact h'.le.trans hN

end Sequence
end
end Erdos713.LatinExtract
