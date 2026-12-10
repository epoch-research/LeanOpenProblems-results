import Submission.LCBase

/-! # Interpolation and quadratic energy for LogCut shells

Three times in the same sufficiently fine toral bin have collinear fractional
lifts. A weighted variance identity then rules out three equal energies.
-/

namespace LogCut

open Finset

/-- The specified (unshifted) fractional lifts stay on one affine chart. -/
def ShellChart {k D : ℕ} (z : Fin k → Fin D → ℝ) : Prop :=
  ∃ x y : Fin D → ℝ, ∀ t j, fr (z t j) = x j + (t.val : ℝ) * y j

/-- Per-coordinate version, for applying a scalar no-cross dichotomy independently. -/
theorem shellChart_iff_coord {k D : ℕ} (z : Fin k → Fin D → ℝ) :
    ShellChart z ↔ ∀ j, ∃ u v : ℝ, ∀ t, fr (z t j) = u + (t.val : ℝ)*v := by
  constructor
  · rintro ⟨x,y,h⟩ j; exact ⟨x j,y j,fun t => h t j⟩
  · intro h
    choose x y h using h
    exact ⟨x,y,fun t j => h j t⟩

/-- A fine-bin equality controls the actual fractional parts, not just their torus distance. -/
theorem shell_fine_close {k : ℕ} {u v : ℝ} (h : bin (4*k) u = bin (4*k) v) :
    (4 : ℝ)*k*|fr u - fr v| < 1 := by
  let m : ℝ := 4*k
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hf : ⌊m * fr u⌋ = ⌊m * fr v⌋ := by simpa [bin,m] using h
  have h₁ := Int.floor_le (m * fr u)
  have h₂ := Int.floor_le (m * fr v)
  have h₃ := Int.lt_floor_add_one (m * fr u)
  have h₄ := Int.lt_floor_add_one (m * fr v)
  rw [hf] at h₁ h₃
  change m * _ < 1
  rw [← abs_of_nonneg hm, ← abs_mul, mul_sub, abs_lt]
  constructor <;> linarith

/-- Equal fine bins at three clock slots force the integer interpolation defect to vanish. -/
theorem shell_fine_interpolate {k : ℕ} (x y : ℝ) {i j h : Fin k} (hij : i < j) (hjh : j < h)
    (h₁ : bin (4*k) (x + (i.val : ℝ)*y) = bin (4*k) (x + (j.val : ℝ)*y))
    (h₂ : bin (4*k) (x + (h.val : ℝ)*y) = bin (4*k) (x + (j.val : ℝ)*y)) :
    ((h.val : ℝ)-j.val) * (fr (x+(j.val : ℝ)*y) - fr (x+(i.val : ℝ)*y)) =
      ((j.val : ℝ)-i.val) * (fr (x+(h.val : ℝ)*y) - fr (x+(j.val : ℝ)*y)) := by
  let u (t : Fin k) : ℝ := x + (t.val : ℝ)*y
  let A := (h.val : ℝ) - j.val
  let B := (j.val : ℝ) - i.val
  change A * (fr (u j)-fr (u i)) = B * (fr (u h)-fr (u j))
  let n : ℤ := ((h.val : ℤ)-j.val)*(⌊u j⌋-⌊u i⌋) - ((j.val : ℤ)-i.val)*(⌊u h⌋-⌊u j⌋)
  have he : A*(fr (u j)-fr (u i))-B*(fr (u h)-fr (u j)) = -(n : ℝ) := by
    simp only [fr, Int.fract, n, A, B, u, Int.cast_sub, Int.cast_mul, Int.cast_natCast]; ring
  have hAn : 0 ≤ A := sub_nonneg.mpr (by exact_mod_cast (show j.val ≤ h.val from hjh.le))
  have hBn : 0 ≤ B := sub_nonneg.mpr (by exact_mod_cast (show i.val ≤ j.val from hij.le))
  have hAk : A ≤ (k : ℝ) := by
    dsimp [A]; linarith [show (h.val : ℝ) ≤ k by exact_mod_cast h.isLt.le, Nat.cast_nonneg (α := ℝ) j.val]
  have hBk : B ≤ (k : ℝ) := by
    dsimp [B]; linarith [show (j.val : ℝ) ≤ k by exact_mod_cast j.isLt.le, Nat.cast_nonneg (α := ℝ) i.val]
  have htiny (a : ℝ) (han : 0 ≤ a) (hak : a ≤ k) {v w : ℝ} (hf : bin (4*k) v = bin (4*k) w) :
      |a * (fr v-fr w)| < 1/4 := by
    rw [abs_mul, abs_of_nonneg han]
    nlinarith only [shell_fine_close hf, mul_le_mul_of_nonneg_right hak (abs_nonneg (fr v-fr w))]
  have hz : |(n : ℝ)| < 1 := by
    rw [← abs_neg (n : ℝ), ← he]
    exact (abs_sub _ _).trans_lt (by linarith only [htiny A hAn hAk h₁.symm, htiny B hBn hBk h₂])
  have hn : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hz)
  rw [hn, Int.cast_zero, neg_zero] at he
  exact sub_eq_zero.mp he

/-- Sum of squared ordinary (unwrapped) coordinates. -/
def shellScore {D : ℕ} (x : Fin D → ℝ) : ℝ := ∑ j, (x j)^2

theorem shellScore_nonneg {D : ℕ} (x : Fin D → ℝ) : 0 ≤ shellScore x :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Weighted variance identity for collinear coordinates (weights need not be normalized). -/
theorem shellScore_chord {D : ℕ} {A B : ℝ} {u v w : Fin D → ℝ}
    (h : ∀ j, A*(v j-u j) = B*(w j-v j)) :
    A*shellScore u+B*shellScore w-(A+B)*shellScore v =
      A*shellScore (fun j => u j-v j)+B*shellScore (fun j => w j-v j) := by
  have ht (j : Fin D) : A*(u j)^2+B*(w j)^2-(A+B)*(v j)^2 = A*(u j-v j)^2+B*(w j-v j)^2 := by
    linear_combination (-2*v j) * h j
  simpa only [shellScore, sum_sub_distrib, sum_add_distrib, ← mul_sum] using
    sum_congr (s₁ := (univ : Finset (Fin D))) rfl (fun j _ => ht j)

/-- Three collinear distinct points cannot have exactly equal squared norms with the middle
point a strict convex combination. Only distinctness of the first two points is needed. -/
theorem shellScore_no_triple {D : ℕ} {A B : ℝ} {u v w : Fin D → ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (h : ∀ j, A*(v j-u j) = B*(w j-v j))
    (huv : u ≠ v) (h₁ : shellScore u = shellScore v) (h₂ : shellScore w = shellScore v) : False := by
  obtain ⟨c,hc⟩ : ∃ c, u c ≠ v c := Function.ne_iff.mp huv
  have hp : 0 < shellScore (fun j => u j-v j) :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨c,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hc)⟩
  have he := shellScore_chord h
  rw [h₁,h₂] at he
  nlinarith only [he,mul_pos hA hp, mul_nonneg hB (shellScore_nonneg (fun j => w j-v j))]

/-- To prove a read-two bound it suffices to exclude strictly increasing triples. -/
theorem shellCard_le_two {α : Type*} [LinearOrder α] (s : Finset α)
    (hp : ∀ i ∈ s, ∀ j ∈ s, ∀ h ∈ s, i < j → j < h → False) : s.card ≤ 2 := by
  by_contra! hn
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hn
  rcases lt_or_gt_of_ne hab with hab|hba <;> rcases lt_or_gt_of_ne hac with hac|hca <;>
    rcases lt_or_gt_of_ne hbc with hbc|hcb <;> first
    | exact hp a ha b hb c hc hab hbc
    | exact hp a ha c hc b hb hac hcb
    | exact hp b hb a ha c hc hba hac
    | exact hp b hb c hc a ha hbc hca
    | exact hp c hc a ha b hb hca hab
    | exact hp c hc b hb a ha hcb hba

end LogCut
