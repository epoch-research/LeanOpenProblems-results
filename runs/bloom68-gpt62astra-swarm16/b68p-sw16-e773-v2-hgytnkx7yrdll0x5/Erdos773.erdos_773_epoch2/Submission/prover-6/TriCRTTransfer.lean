import Submission.TriCRTRows

/-! Row-law endpoint consuming unconditional squared-tail estimates from §3.
The selector is a single deterministic function on row indices. This module does not
assert the §3 estimates, nor condition those estimates on a good-row event. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators
noncomputable section

/-- Allows varying grids, shifts and signed frame between rows. -/
structure GridRow where
  row : Row
  S : Finset ℤ
  N : ℕ
  B : ℕ
  hB : B ≠ 0
  f : ℤ → ℂ
  g : ℤ → ℂ
  h : ℤ → ℂ

namespace GridRow
variable (X : GridRow)
instance : NeZero X.B := ⟨X.hB⟩
abbrev A₁ (t : ZMod X.B) := table X.S X.N X.row.s₁ X.row.e₁ X.f (grid t)
abbrev A₂ (t : ZMod X.B) := table X.S X.N X.row.s₂ X.row.e₂ X.g (grid t)
abbrev A₃ (t : ZMod X.B) := table X.S X.N X.row.s₃ X.row.e₃ X.h (grid t)
abbrev C (t : ZMod X.B) := X.row.triTable X.S X.N X.f X.g X.h (grid t)
def Large (r : ℝ) : Prop := 1/r ≤ ∑ t, ‖X.C t‖
  ∧ (∑ t, l2 (X.A₁ t)^2) ≤ r^10 ∧ (∑ t, l2 (X.A₂ t)^2) ≤ r^10 ∧ (∑ t, l2 (X.A₃ t)^2) ≤ r^10
abbrev T₁ (τ : ℝ) (t : ZMod X.B) := l2 (X.A₁ t - top X.row.e₁ (X.A₁ t) τ)
abbrev T₂ (τ : ℝ) (t : ZMod X.B) := l2 (X.A₂ t - top X.row.e₂ (X.A₂ t) τ)
abbrev T₃ (τ : ℝ) (t : ZMod X.B) := l2 (X.A₃ t - top X.row.e₃ (X.A₃ t) τ)

theorem exists_bin_of_large {r : ℝ} (hr : 2 ≤ r) (h : X.Large r) : ∃ t, 1/r^40 ≤ ‖X.C t‖ := by
  obtain ⟨t,ht⟩ := exists_large_bin X.C (fun t => l2 (X.A₁ t)) (fun t => l2 (X.A₂ t))
    (fun t => l2 (X.A₃ t)) hr (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun _ => Real.sqrt_nonneg _) (fun t => X.row.norm_triangle_le ..) h.1 h.2.1 h.2.2.1 h.2.2.2
  have hp : 0 < r := by linarith
  exact ⟨t,le_trans (by apply one_div_le_one_div_of_le (pow_pos hp 39); rw [show (40:ℕ)=39+1 by decide, pow_succ]; exact
    (le_mul_of_one_le_right (by positivity : 0 ≤ r^39) (by linarith : 1 ≤ r))) ht.le⟩

theorem top_of_bin {r τ : ℝ} (hr : 2 ≤ r) (h : X.Large r) (t : ZMod X.B) (hC : 1/r^40 ≤ ‖X.C t‖)
    (h₁ : X.T₁ τ t ^ 2 ≤ 1/r^106) (h₂ : X.T₂ τ t ^ 2 ≤ 1/r^106) (h₃ : X.T₃ τ t ^ 2 ≤ 1/r^106) :
    X.row.topTriangle X.S X.N X.f X.g X.h (grid t) τ τ τ ≠ 0 := by
  have hp : 0 ≤ r := by linarith
  have H (f : ZMod X.B → ℝ) (hh : (∑ t, f t^2) ≤ r^10) : f t ≤ r^5 := by
    apply le_of_sq_le_sq _ (by positivity); rw [← pow_mul]
    exact (single_le_sum (f := fun i => (f i)^2) (fun i _ => sq_nonneg _) (mem_univ t)).trans hh
  have H' (y : ℝ) (hy : y^2 ≤ 1/r^106) : y ≤ 1/r^53 := by
    apply le_of_sq_le_sq _ (by positivity); convert! hy using 1; ring
  exact X.row.quant_top _ _ _ hr hC (H _ h.2.1) (H _ h.2.2.1) (H _ h.2.2.2) (H' _ h₁) (H' _ h₂) (H' _ h₃)

end GridRow

/-- From the good grid-energy rows and *unconditional* L² tails of any common selector
to exact ordinary peaks on retained row mass at least m−(E₁+E₂+E₃)r¹⁰⁶. -/
theorem transfer {I : Type*} (S G : Finset I) (X : I → GridRow) (p : I → ℝ) (hG : G ⊆ S)
    (hp : ∀ i ∈ S, 0 ≤ p i) {r τ E₁ E₂ E₃ : ℝ} (hr : 2 ≤ r) (hL : ∀ i ∈ G, (X i).Large r)
    (tails : ∀ t : (i : I) → ZMod (X i).B,
      (∑ i ∈ S,p i*((X i).T₁ τ (t i))^2) ≤ E₁ ∧ (∑ i ∈ S,p i*((X i).T₂ τ (t i))^2) ≤ E₂ ∧
      (∑ i ∈ S,p i*((X i).T₃ τ (t i))^2) ≤ E₃) :
    ∃ t : (i : I) → ZMod (X i).B, ∃ U ⊆ G,
      (∑ i ∈ G,p i) - (E₁+E₂+E₃)*r^106 ≤ (∑ i ∈ U,p i) ∧
      ∀ i ∈ U, ∃ j : ZMod (X i).row.Q, let freq₀ := (X i).row.freq (grid (t i)) j
        τ ≤ ‖hat (X i).S (X i).N (X i).f ((X i).row.w₁*freq₀)‖ ∧
        τ ≤ ‖hat (X i).S (X i).N (X i).g ((X i).row.w₂*freq₀)‖ ∧
        τ ≤ ‖hat (X i).S (X i).N (X i).h ((X i).row.w₃*freq₀)‖ := by
  classical
  have hp' : 0 < r := by linarith
  let t (i : I) : ZMod (X i).B := if hi : i ∈ G then ((X i).exists_bin_of_large hr (hL i hi)).choose else 0
  let u := 1/r^106
  let a (i : I) := ((X i).T₁ τ (t i))^2
  let b (i : I) := ((X i).T₂ τ (t i))^2
  let c (i : I) := ((X i).T₃ τ (t i))^2
  let V := G.filter fun i => a i ≤ u
  let W := V.filter fun i => b i ≤ u
  let U := W.filter fun i => c i ≤ u
  have hV : V ⊆ G := filter_subset ..
  have hW : W ⊆ V := filter_subset ..
  have hU : U ⊆ W := filter_subset ..
  refine ⟨t,U,hU.trans (hW.trans hV),?_,?_⟩
  · have hh {Y : Finset I} (hY : Y ⊆ S) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) {E : ℝ}
        (hE : (∑ i ∈ S, p i*f i) ≤ E) :
        (∑ i ∈ Y,p i)-E*r^106 ≤ ∑ i ∈ Y with f i ≤ u,p i := by
      apply le_trans _ (keep_mass S Y hY p f hp (fun i _ => hf i) (by dsimp [u]; positivity))
      gcongr; simpa [u,div_div_eq_mul_div] using mul_le_mul_of_nonneg_right hE (show 0 ≤ r^106 by positivity)
    have H₁ := hh hG a (fun _ => sq_nonneg _) (tails t).1
    have H₂ := hh (hV.trans hG) b (fun _ => sq_nonneg _) (tails t).2.1
    have H₃ := hh (hW.trans (hV.trans hG)) c (fun _ => sq_nonneg _) (tails t).2.2
    change _ ≤ ∑ i ∈ V, p i at H₁; change _ ≤ ∑ i ∈ W, p i at H₂; change _ ≤ ∑ i ∈ U, p i at H₃
    linarith
  · intro i hi
    have hiW := hU hi; have hiV := hW hiW; have hiG := hV hiV
    have ht : 1/r^40 ≤ ‖(X i).C (t i)‖ := by
      simpa only [t, dif_pos hiG] using ((X i).exists_bin_of_large hr (hL i hiG)).choose_spec
    apply (X i).row.common_peaks
    exact (X i).top_of_bin hr (hL i hiG) _ ht (mem_filter.mp hiV).2 (mem_filter.mp hiW).2 (mem_filter.mp hi).2

end
end Erdos773.TriCRT
