import Submission.D.Base

/-! Pair projections control both the weight and the density in the largest class. -/

noncomputable section
namespace Erdos104.D
open Finset

namespace Clean

lemma pair_card {E : System} (f g : Edge → ℕ)
    (h : Set.InjOn (fun e => (f e, g e)) ↑E) :
    (E.card : ℝ) ≤ (E.image f).card * ((E.image g).card : ℝ) := by
  have h' : E.card ≤ ((E.image f) ×ˢ (E.image g)).card :=
    card_le_card_of_injOn _ (fun e he => mem_product.mpr
      ⟨mem_image_of_mem f (show e ∈ E from he), mem_image_of_mem g (show e ∈ E from he)⟩) h
  rw [card_product] at h'
  exact_mod_cast h'

lemma pair_bounds {x y z e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (he : 0 ≤ e)
    (hxy : e ≤ x * y) (hyz : e ≤ y * z) (hzx : e ≤ z * x) :
    e ≤ gm x y z ∧ gm x y z ≤ (max x (max y z))^2 := by
  have hx' : x ≤ max x (max y z) := le_max_left _ _
  have hy' : y ≤ max x (max y z) := le_max_of_le_right (le_max_left _ _)
  have hz' : z ≤ max x (max y z) := le_max_of_le_right (le_max_right _ _)
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (gm_nn hx hy hz)
    rw [cube hx hy hz]
    calc
      e ^ 3 = e * e * e := by ring
      _ ≤ x * y * (y * z) * (z * x) := by gcongr
      _ = (x * y * z) ^ 2 := by ring
  · apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (sq_nonneg _)
    rw [cube hx hy hz]
    let n := max x (max y z)
    calc
      (x * y * z)^2 ≤ (n * n * n)^2 := by unfold n; gcongr
      _ = (n^2)^3 := by ring

lemma pair_large {x y z e δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (he : 0 < e)
    (hxy : e ≤ x * y) (hyz : e ≤ y * z) (hzx : e ≤ z * x)
    (hd : 0 < δ) (hr : δ * gm x y z ≤ e) : δ^3 * (max x (max y z))^2 ≤ e := by
  have h : max x (max y z) * e ≤ x * y * z := by
    rw [max_mul_of_nonneg _ _ he.le, max_mul_of_nonneg _ _ he.le]
    exact max_le ((mul_le_mul_of_nonneg_left hyz hx).trans_eq (by ring))
      (max_le ((mul_le_mul_of_nonneg_left hzx hy).trans_eq (by ring))
        ((mul_le_mul_of_nonneg_left hxy hz).trans_eq (by ring)))
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos he)).mp
  rw [mul_assoc, ← mul_pow, ← pow_succ' e 2]
  calc
    _ ≤ δ^3 * (x * y * z)^2 := by gcongr
    _ = (δ * gm x y z)^3 := by rw [mul_pow δ, cube hx hy hz]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hd.le (gm_nn hx hy hz)) hr _

end Clean

open Clean

theorem ratio_bounds {E : System} (h : Slim E) : (E.card : ℝ) ≤ weight E ∧
    weight E ≤ (N E : ℝ)^2 := by
  simp only [N, Nat.cast_max, weight]
  exact pair_bounds (by positivity) (by positivity) (by positivity) (by positivity)
    (pair_card _ _ h.1) (pair_card _ _ h.2.1) (pair_card _ _ h.2.2)

theorem ratio_large {δ : ℝ} (hd : 0 < δ) {E : System} (h : Slim E)
    (hr : δ * weight E ≤ E.card) : Large (δ^3) E := by
  rcases E.eq_empty_or_nonempty with h0 | h0
  · simp [Large, N, h0]
  simp only [Large, N, Nat.cast_max]
  exact pair_large (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast card_pos.mpr h0) (pair_card _ _ h.1)
    (pair_card _ _ h.2.1) (pair_card _ _ h.2.2) hd hr

end Erdos104.D
