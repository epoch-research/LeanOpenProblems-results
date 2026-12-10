import Submission.HighExtraction
import Submission.HighRouting
import Submission.GoodCounting
import Submission.LowCounting
import Submission.Regularization

/-!
# Capped subdivision transfer

Let `k = m+1`. At minimum degree `d` and order `n`, the good-path lemma
supplies order `n * d^(k+2)` tame paths, unless there is already a route.
After fixing the two short caps, their interiors have bounded load, so the
parent extremal estimate gives order `n^2 * d^(1+β)` as an upper bound.
Consequently `d^(k+1-β) = O(n)`. Regularization removes the degree assumption.
-/
namespace E571
open SimpleGraph

private lemma degree_bound {n d A : ℕ} {β : ℝ} (m : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hs : 0 < (m : ℝ)+2-β)
    (h : (n:ℝ) * (d:ℝ)^(m+3) ≤ A * (n:ℝ)^2 * (d:ℝ)^(1+β)) :
    (d:ℝ) ≤ ((A:ℝ)^((m:ℝ)+2-β)⁻¹) * (n:ℝ)^((m:ℝ)+2-β)⁻¹ := by
  let s := (m:ℝ)+2-β
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have he : s + (1+β) = ((m+3:ℕ):ℝ) := by dsimp [s]; push_cast; ring
  have hz : (d:ℝ)^s ≤ A * (n:ℝ) := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hd' (1+β))).mp
    apply (mul_le_mul_iff_right₀ hn').mp
    rw [← Real.rpow_add hd', he, Real.rpow_natCast]
    calc _ ≤ _ := h
         _ = _ := by ring
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hd'.le s) hz (inv_nonneg.mpr hs.le)
  rwa [Real.rpow_rpow_inv hd'.le hs.ne', Real.mul_rpow (Nat.cast_nonneg _) hn'.le] at hroot

/-- The extremal estimate for the parent forces its two-capped subdivision
at excess degree exponent `1/(m+2-β)`. -/
theorem transfer : Transfer := by
  intro P m β h₀ h₁ hsimp hparent
  let s := (m:ℝ)+2-β
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hs' : 0 < s := lt_of_lt_of_le zero_lt_one hs
  change RouteUpper P m (1/s)
  apply regularization P m _ (one_div_pos.mpr hs') (by simpa using one_div_le_one_div_of_le zero_lt_one hs)
  intro K hK
  obtain ⟨B,F,D,hlower⟩ := goodCounting highExtraction highRouting P m K hK
  obtain ⟨C,hupper⟩ := lowCounting P m K F β h₀ h₁ hsimp hparent
  let A := B*C
  let c := ⌈(A:ℝ)^s⁻¹⌉₊
  refine ⟨max D c, ?_⟩
  intro V _ _ G _ col hc d hd hdeg hno
  have hn : 0 < Fintype.card V := Fintype.card_pos
  rw [one_div]
  by_cases hD : D ≤ d
  · obtain ⟨good,hf,hcount⟩ := hlower G col hc d hD hd hdeg hno
    have bound := hupper G d hd (fun v ↦ (hdeg v).2) hno good hf
    have h : (Fintype.card V:ℝ) * (d:ℝ)^(m+3) ≤ (A:ℝ) * (Fintype.card V:ℝ)^2 * (d:ℝ)^(1+β) := calc
      _ ≤ (B:ℝ) * ((tame G good m).card:ℝ) := by exact_mod_cast hcount
      _ ≤ B * ((C:ℝ) * (Fintype.card V:ℝ)^2 * (d:ℝ)^(1+β)) :=
        mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
      _ = _ := by dsimp only [A]; push_cast; ring
    apply (degree_bound m hn hd hs' h).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right D c))
  · have hz : 1 ≤ (Fintype.card V:ℝ)^s⁻¹ :=
      Real.one_le_rpow (by exact_mod_cast hn) (inv_nonneg.mpr hs'.le)
    calc (d:ℝ) ≤ (max D c:ℕ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hD)).trans (le_max_left D c)
         _ ≤ _ := le_mul_of_one_le_right (Nat.cast_nonneg _) hz

end E571
