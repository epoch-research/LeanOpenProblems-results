import Submission.Erdos713.SuppData
import Submission.Erdos713.Preclean

/-! # Matching the eventual support scales to the original host -/
namespace Erdos713.BoolNet
open SimpleGraph E713 Filter
open scoped Classical
variable {X : Type*} [Fintype X]

lemma linkFree_widen {G : SimpleGraph X} {s u : ℕ} (hs : LinkFree G s) (h : s ≤ u) : LinkFree G u := by
  intro x y hxy he
  exact hs x y hxy <| (many_iff_link G x y s).mp (hasManyEars_antitone h <| (many_iff_link G x y u).mpr he)

lemma ambient_thresholds {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν) (t : ℕ) (ht : 0 < t) (N : ℕ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ (m : ℕ) (Δ : ℝ), ν*n ≤ m → β*Real.sqrt ((t:ℝ)*n) ≤ Δ → N ≤ m ∧ A ≤ Δ := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := (hnat.const_mul_atTop hν).eventually_ge_atTop (N:ℝ)
  have h2 := ((Real.tendsto_sqrt_atTop.comp (hnat.const_mul_atTop (show 0<(t:ℝ) by exact_mod_cast ht))).const_mul_atTop hβ).eventually_ge_atTop A
  filter_upwards [eventually_gt_atTop 0,h1,h2] with n hn hν' hβ'
  refine ⟨hn,?_⟩
  intro m d hm hd
  exact ⟨by exact_mod_cast hν'.trans hm, hβ'.trans hd⟩

lemma support_scale {n t : ℕ} (T : Finset (Fin n)) {β Δ : ℝ} (hβ : 0 ≤ β)
    (hd : β*Real.sqrt ((t:ℝ)*n) ≤ Δ) : β*Real.sqrt ((t:ℝ)*Fintype.card T) ≤ Δ := by
  have h : Fintype.card T ≤ n := by simpa using T.card_le_univ
  apply le_trans _ hd
  gcongr

lemma ambient_heat_scale {t N n s : ℕ} {B β Δ : ℝ} (hN : N ≤ n) (hn : 0 < n) (ht : 0 < t) (hβ : 0 < β)
    (hs : (s:ℝ) ≤ B*t) (hd : β*Real.sqrt ((t:ℝ)*n) ≤ Δ) :
    (N:ℝ)*(4*(s:ℝ)+2)/Δ^2 ≤ (4*B+2)/β^2 := by
  have htn : 0 < (t:ℝ)*n := by positivity
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht1 : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg s).trans hs) (by positivity : 0 < (t:ℝ))
  have hd0 : 0 < Δ := (show 0<β*Real.sqrt ((t:ℝ)*n) by positivity).trans_le hd
  have hh : β^2*((t:ℝ)*n) ≤ Δ^2 := by
    rw [←Real.sq_sqrt htn.le,←mul_pow]; exact pow_le_pow_left₀ (by positivity) hd _
  rw [div_le_div_iff₀ (sq_pos_of_pos hd0) (sq_pos_of_pos hβ)]
  calc
    _ ≤ ((n:ℝ)*((4*B+2)*t))*β^2 := by
      gcongr
      linarith only [hs,ht1]
    _ = (4*B+2)*(β^2*((t:ℝ)*n)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
end Erdos713.BoolNet
