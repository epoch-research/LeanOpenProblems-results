import Submission.TransformDichotomy
import Submission.Regular

/-! # Upper bound for the two-hub transform -/

namespace Erdos571.Work.Pattern

open SimpleGraph Asymptotics Filter

/-- Make the old extremal estimate uniform, since the web may return a small order.
`bound_of_isBigO_nat_atTop` absorbs the finite exceptional positive orders. -/
private lemma uniform_extremal_bound {W : Type*} (H : SimpleGraph W) {s : ℝ}
    (h : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ s)) :
    ∃ B > (0 : ℝ), ∀ m : ℕ, (extremalNumber m H : ℝ) ≤ B * (m : ℝ) ^ s := by
  obtain ⟨B, hB, bound⟩ := bound_of_isBigO_nat_atTop h
  refine ⟨B, hB, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hz : extremalNumber 0 H = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [← Fintype.card_fin 0, extremalNumber_le_iff]
      intro G _ _
      simpa using (card_edgeFinset_le_card_choose_two (G := G))
    rw [hz, Nat.cast_zero]
    positivity
  · have hp := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm : (0 : ℝ) < m) s
    simpa [Real.norm_eq_abs, abs_of_pos hp] using bound (x := m) hp.ne'

/-- The transform takes the upper exponent `1 + σ` to `1 + 1/(k + 2 - σ)`. -/
theorem transfer_upper {P : Pattern} {t : ℕ} (hc : P.HasCore t) (k : ℕ) {σ : ℝ}
    (h0 : 0 ≤ σ) (h1 : σ < 1)
    (h : (fun n : ℕ => (extremalNumber n (P.graph t) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + σ))) :
    (fun n : ℕ => (extremalNumber n ((P.transform k).graph t) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 + 1 / ((k : ℝ) + 2 - σ))) := by
  let q : ℝ := (k : ℝ) + 2 - σ
  have hq₁ : 1 < q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hq : 0 < q := zero_lt_one.trans hq₁
  obtain ⟨K, hK, regularize⟩ := almost_regularization q⁻¹
    ⟨inv_pos.mpr hq, inv_lt_one_of_one_lt₀ hq₁⟩
  rw [one_div]
  apply regularize ((P.transform k).graph t)
  obtain ⟨D, C, _, reduce⟩ := web_upper_reduction hc k K hK
  obtain ⟨B, hB, bound⟩ := uniform_extremal_bound (P.graph t) h
  let L : ℝ := C * B * (2 * (K : ℝ)) ^ (1 + σ)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨D + 1, L ^ q⁻¹, ?_⟩
  intro V _ _ G _ d hfree hd hmin hmax
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨m, hm, hw⟩ := reduce V G d hfree (by omega) Fintype.card_pos
    (fun v => ⟨hmin.trans (G.minDegree_le_degree v), (G.degree_le_maxDegree v).trans hmax⟩)
  have hm' : (m : ℝ) ≤ 2 * (K : ℝ) * d := by
    exact_mod_cast hm.trans_eq (Nat.mul_assoc 2 K d).symm
  have hex := (bound m).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg m) hm' (by linarith : 0 ≤ 1 + σ)) hB.le)
  -- It suffices to show d^q ≤ L |V|. Multiplying back by d^(1+σ)
  -- gives exactly the web estimate on the left.
  rw [← Real.mul_rpow hL (Nat.cast_nonneg (Fintype.card V)),
    Real.le_rpow_inv_iff_of_pos hdpos.le (mul_nonneg hL (Nat.cast_nonneg _)) hq]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hdpos (1 + σ))).mp
  calc
    (d : ℝ) ^ q * (d : ℝ) ^ (1 + σ) = (d : ℝ) ^ (k + 3) := by
      rw [← Real.rpow_add hdpos, ← Real.rpow_natCast (d : ℝ) (k + 3)]
      congr 1
      dsimp [q]
      push_cast
      ring
    _ ≤ (C : ℝ) * Fintype.card V * extremalNumber m (P.graph t) := by exact_mod_cast hw
    _ ≤ (C : ℝ) * Fintype.card V * (B * (2 * (K : ℝ) * d) ^ (1 + σ)) :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    _ = L * Fintype.card V * (d : ℝ) ^ (1 + σ) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * (K : ℝ)) hdpos.le]
      dsimp [L]
      ring

end Erdos571.Work.Pattern
