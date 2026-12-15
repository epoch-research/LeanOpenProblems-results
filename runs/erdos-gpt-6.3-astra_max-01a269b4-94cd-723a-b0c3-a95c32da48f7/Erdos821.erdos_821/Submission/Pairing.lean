import Submission.Pieces
import Submission.Discrep

/-! Pairing the fluctuation with a small coefficient sequence. -/
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M R H c : ℕ}

theorem pairing (s : a.Span N M R H c) (A : Finset ℕ) (hA : A ⊆ dy R)
    (β : ℕ → ℝ) (hb : a.Small M β) (w : ℕ → ℕ → ℝ)
    (hw : energy R c w ≤ scale N M / (a.K:ℝ)^600) :
    |∑ r ∈ A, ∑ m ∈ a.pool M, β m * w r m| ≤ (a.X:ℝ) / a.K^250 := by
  have hpool (r : ℕ) (hr : r ∈ dy R) : a.pool M ⊆ belt c r := by
    intro m hm
    obtain ⟨hl, hu⟩ := mem_Ico.mp hr
    obtain ⟨hm₁, hm₂⟩ := mem_Ico.mp (a.pool_dy M hm)
    refine mem_Ioc.mpr ⟨lt_of_lt_of_le ?_ hm₁, hm₂.le.trans ?_⟩
    · rw [s.mr, mul_comm (2*R)]
      exact Nat.mul_lt_mul_of_pos_left hu s.cp
    · calc
        2*M = 4*c*R := by rw [s.mr]; ring
        _ ≤ 4*c*r := Nat.mul_le_mul_left _ hl
  have hw₂ : (R:ℝ) * (∑ r ∈ A, ∑ m ∈ a.pool M, (w r m)^2) ≤ energy R c w := by
    rw [mul_sum, energy]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hA (by intros; positivity))
    refine sum_le_sum fun r hr => ?_
    refine mul_le_mul (Nat.cast_le.mpr (mem_Ico.mp (hA hr)).1) ?_ (by positivity) (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (hpool r (hA hr)) (by intros; positivity)
  have hcard : (A.card:ℝ) ≤ R := by exact_mod_cast (card_le_card hA).trans_eq (dy_card R)
  have hb₂ := a.small_sum M s.mx β hb 2 (by decide)
  simp only [sq_abs] at hb₂
  have hbA := mul_le_mul hcard hb₂ (by positivity) (by positivity)
  have hcs := sum_mul_sq_le_sq_mul_sq (A ×ˢ a.pool M) (fun p => β p.2) (fun p => w p.1 p.2)
  simp only [sum_product, sum_const, nsmul_eq_mul] at hcs
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine hcs.trans ((mul_le_mul_of_nonneg_right hbA (by positivity)).trans ?_)
  rw [mul_comm (R:ℝ), mul_assoc]
  refine (mul_le_mul_of_nonneg_left (hw₂.trans hw) (by positivity)).trans ?_
  have hk := a.kr
  have hn := s.np
  have hm := s.mp
  have hx := a.xpos
  have hi : (N:ℝ) * M ≤ a.X := by exact_mod_cast s.hi
  unfold scale
  grow [a.k2, hi]

theorem batch_eq (a : Frame) (N M : ℕ) (α β : ℕ → ℝ) (r : ℕ) (hr : a.large r)
    (B : Finset ℕ) :
    (∑ b ∈ B, a.batch {r*b} N M α β) =
      ∑ m ∈ a.pool M, β m * a.fluct N α (a.weight B) (a.mass B) r m := by
  have hk : a.K^1000 ≤ a.K^4000 := pow_le_pow_right' (show 1 ≤ a.K from a.kpos) (by decide)
  have hr' : rough (a.K^1000) r := ⟨hr.1.1, fun p hp h => hr.1.2 p hp (h.trans hk)⟩
  have hproj (m : ℕ) : a.proj N α r m = (∑ n ∈ a.pool N, α n) / (r:ℝ) :=
    project_large r _ (pow_pos a.kpos _) _ _ hr' m
  have hweight (u : ℕ) : (∑ b ∈ B, a.weight {r*b} u) =
      if r ∣ u then a.weight B (u/r) else 0 := by
    by_cases hu : r ∣ u
    · have hm : a.b.marks (r*(u/r)) = a.b.marks (u/r) := by
        ext p
        rw [a.b.marks_mem, a.b.marks_mem, (a.b.pr p).dvd_mul, or_iff_right (hr.2 _ p.property)]
      rw [Nat.mul_div_cancel' hu] at hm
      simp only [if_pos hu, weight, val, sum_singleton, Band.mark, hm,
        mul_assoc r, ← Nat.dvd_div_iff_mul_dvd hu, ← mul_sum]
    · have hno (b j : ℕ) : ¬ r*b*j ∣ u := fun h =>
        hu (((dvd_mul_right r b).trans (dvd_mul_right _ j)).trans h)
      simp [hu, weight, val, hno]
  have hmass : (∑ b ∈ B, a.mass {r*b}) = a.mass B / (r:ℝ) := by
    simp only [mass, harm, sum_singleton, Nat.cast_mul, mul_inv_rev, ← sum_mul, ← mul_sum,
      div_eq_mul_inv]
    ring
  simp only [batch, sum_comm (s := B)]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [fluct, ray, hproj, sum_div, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← mul_sum]
  simp only [delta, sum_sub_distrib, hweight, hmass]
  split <;> ring

end E821.Frame
