import Submission.FrameCopy
import Submission.Extract
import Submission.Regularize

/-! # Extremal upper bound for the two-anchor subdivision

In an almost-regular host the frame has few branch vertices, so freeness
bounds its branch edges using the original extremal number. Comparing this
upper bound with the edge count from extraction bounds the minimum degree.
-/

namespace E571.Net
open SimpleGraph

/-- For a frame with `m` branch vertices and `e` branch edges, compare the
extraction lower bound with the extremal upper bound and take the positive root. -/
private theorem degree_of_frame_counts {l K C n d m e : ℕ} {c β : ℝ}
    (hd : 0 < d) (hc : 0 ≤ c) (hβ : 0 ≤ β) (hq : 0 < (l : ℝ) + 2 - β)
    (hsize : m ≤ 2 * (K*d)) (hmass : d^(l+3) ≤ C*n*e)
    (hedges : (e : ℝ) ≤ c * (m : ℝ)^(1+β)) :
    (d : ℝ) ≤ ((C : ℝ) * c * (2 * (K : ℝ))^(1+β))^(1/((l : ℝ)+2-β)) *
      (n : ℝ)^(1/((l : ℝ)+2-β)) := by
  let A : ℝ := (C : ℝ) * c * (2 * (K : ℝ))^(1+β)
  let q : ℝ := (l : ℝ) + 2 - β
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsize' : (m : ℝ) ≤ (2 * (K : ℝ)) * d := by
    exact_mod_cast (hsize.trans_eq (Nat.mul_assoc 2 K d).symm)
  have he : (e : ℝ) ≤ c * ((2 * (K : ℝ)) * d)^(1+β) := hedges.trans <|
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize' (by linarith)) hc
  have hsum : q + (1+β) = ((l+3 : ℕ) : ℝ) := by dsimp [q]; push_cast; ring
  change (d : ℝ) ≤ A^(1/q) * (n : ℝ)^(1/q)
  rw [← Real.mul_rpow hA (Nat.cast_nonneg n), one_div,
    Real.le_rpow_inv_iff_of_pos hd'.le (mul_nonneg hA (Nat.cast_nonneg n)) hq]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hd' (1+β))
  calc
    _ = (d : ℝ)^(l+3) := by rw [← Real.rpow_add hd', hsum, Real.rpow_natCast]
    _ ≤ (C : ℝ) * n * e := by exact_mod_cast hmass
    _ ≤ (C : ℝ) * n * (c * ((2 * (K : ℝ)) * d)^(1+β)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * (K : ℝ)) (Nat.cast_nonneg d)]
      dsimp only [A]; ring

/-- Passing to the two-anchor subdivision transforms the excess exponent `β`
into `1 / (l + 2 - β)`, where `l` counts internal vertices per old edge. -/
theorem span_upper {V E : Type} [Fintype V] (N : Net V E) (hconn : N.graph.Preconnected)
    (l : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, (extremalNumber n N.graph : ℝ) ≤ c*(n : ℝ)^(1+β)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      (extremalNumber n (N.span l) : ℝ) ≤ c*(n : ℝ)^(1+1/((l : ℝ)+2-β)) := by
  classical
  obtain ⟨c, hc, hex⟩ := h
  let q : ℝ := (l : ℝ) + 2 - β
  have hq : 1 < q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) l]
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hs : 0 < 1/q := one_div_pos.mpr hq₀
  apply regularize (N.span l) hs ((div_lt_one hq₀).mpr hq)
  intro K hK
  obtain ⟨C, d₀, _, hframe⟩ := clean_frame (Nat.succ_pos l) (Nat.succ_pos (Fintype.card V)) hK
  let A : ℝ := (C : ℝ) * c * (2 * (K : ℝ))^(1+β)
  refine ⟨max (d₀ : ℝ) (A^(1/q)), ?_⟩
  intro W _ _ G d hf hreg
  by_cases hd : d₀ < d
  · obtain ⟨F, hsize, hmass⟩ := hframe G d hd.le hreg (N.not_full hf)
    have hedges : (F.edges.card : ℝ) ≤ c * ((F.left.card + F.right.card : ℕ) : ℝ)^(1+β) :=
      (Nat.cast_le.mpr (N.frame_le hconn F hf)).trans (hex _)
    have hbound : (d : ℝ) ≤ A^(1/q) * (Fintype.card W : ℝ)^(1/q) :=
      degree_of_frame_counts ((Nat.zero_le _).trans_lt hd) hc.le hβ hq₀ hsize hmass hedges
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  · have hn : (1 : ℝ) ≤ Fintype.card W := by
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := W)))
    calc
      (d : ℝ) ≤ (d₀ : ℝ) := Nat.cast_le.mpr (le_of_not_gt hd)
      _ ≤ (d₀ : ℝ) * (Fintype.card W : ℝ)^(1/q) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hn hs.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)

end E571.Net
