import Submission.LFMask
import Submission.LFPrimaryCatalog
/-! Select the common primary coloring of all words in a finite catalog. -/
namespace Erdos138.LF
open Finset

theorem primaryColor_exists {Z : Type*} [DecidableEq Z] {k : ℕ}
    (W : Finset (Fin k → Z)) (R : ℕ)
    (hbudget : 2 * ((W.card * k : ℕ) : ℝ) * Real.exp (-(R : ℝ)/8) < 1) :
    ∃ c : Z → Bool, ∀ w ∈ W,
       (∀ b : Bool, (1/80 : ℝ) * k ≤ ((univ.filter (fun t => c (w t) = b)).card : ℝ)) ∨
       ∃ H : Finset Z, H.card ≤ R ∧ 9 * (k : ℝ) ≤ 10 * ((univ.filter (fun t => w t ∈ H)).card : ℝ) := by
  classical
  let P := primaryCatalog W R
  obtain ⟨c, -, hc⟩ := exists_sparse_mask P ∅ (1/2) 0 (R:ℝ) 0 (by norm_num) (by norm_num) (by simp) (fun s hs => by
    exact_mod_cast primaryCatalog_lower W R hs) (by
    have he : -((1/2:ℝ)*(R:ℝ)/4) = -(R:ℝ)/8 := by ring
    have hle : (P.card:ℝ) ≤ ↑(W.card*k) := by exact_mod_cast primaryCatalog_card W R
    simp only [card_empty, Nat.cast_zero, zero_mul, zero_add, he]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (Real.exp_pos _).le).trans_lt hbudget)
  refine ⟨c, fun w hw => ?_⟩
  have hcb : ∀ s ∈ primaryCatalog W R, ∀ b : Bool, s.card ≤ 8 * (s.filter (c · = b)).card := by
    intro s hs b
    have := hc s hs b
    have hu : (s.card : ℝ) ≤ 8 * ((s.filter (c · = b)).card : ℝ) := by linarith
    exact_mod_cast hu
  rcases primaryCatalog_dichotomy hcb hw with hp | ⟨H,hH,hm⟩
  · left; intro b
    have ht : (k : ℝ) ≤ 80 * ((univ.filter (fun t => c (w t) = b)).card : ℝ) := by exact_mod_cast hp b
    linarith
  · exact Or.inr ⟨H,hH, by exact_mod_cast hm⟩
end Erdos138.LF
