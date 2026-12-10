import Submission.Cat
import Submission.Fork

/-! # Fragments of large displacement with bounded survivor ratio -/

namespace SumWalk

private def ratio {s : ℤ} (f : Fragment s) : ℚ := (f.b : ℚ) / 2 ^ f.n

private theorem ratio_one : ratio one = 1 / 2 := by
  simp [ratio]

private theorem ratio_cat {s t : ℤ} (f : Fragment s) (g : Fragment t) :
    ratio (cat f g) = ratio f * ratio g := by
  simp only [ratio, cat_b, cat_n, Int.cast_mul, pow_add, div_mul_div_comm]

private theorem ratio_fork (f : Fragment 2) : ratio (fork f) = (1 + ratio f) / 2 := by
  unfold ratio
  rw [fork_b, fork_n, pow_succ]
  push_cast
  field_simp

/-- Each stage moves one unit, either directly or through two copies of the previous stage. -/
private def stage : ℕ → Fragment 1
  | 0 => one
  | k + 1 => fork (cat (stage k) (stage k))

private def u (k : ℕ) : ℚ := ratio (stage k)

private theorem u_zero : u 0 = 1 / 2 := ratio_one

private theorem u_succ (k : ℕ) : u (k + 1) = (1 + u k ^ 2) / 2 := by
  change ratio (fork (cat (stage k) (stage k))) = (1 + ratio (stage k) ^ 2) / 2
  rw [ratio_fork, ratio_cat, pow_two]

private theorem u_Icc (k : ℕ) : 0 ≤ u k ∧ u k ≤ 1 := by
  let f := stage k
  change 0 ≤ (f.b : ℚ) / 2 ^ f.n ∧ (f.b : ℚ) / 2 ^ f.n ≤ 1
  have hb : 0 < (f.b : ℚ) := by exact_mod_cast f.bpos
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast f.bound

private theorem u_lower (k : ℕ) : 1 - 2 / ((k : ℚ) + 4) ≤ u k := by
  induction k with
  | zero => norm_num [u_zero]
  | succ k ih =>
    have hp : 0 < (k : ℚ) + 4 := by positivity
    have hn : 0 ≤ 1 - 2 / ((k : ℚ) + 4) := by
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hp).mpr
      linarith [Nat.cast_nonneg (α := ℚ) k]
    have hsq := pow_le_pow_left₀ hn ih 2
    have est : 1 - 2 / ((k : ℚ) + 5) ≤ (1 + (1 - 2 / ((k : ℚ) + 4)) ^ 2) / 2 := by
      field_simp
      ring_nf
      norm_num
    rw [u_succ, Nat.cast_succ, show (k : ℚ) + 1 + 4 = k + 5 by ring]
    linarith only [est, hsq]

/-- Prepend `r` copies of `g` to a final fair site. -/
private theorem copies_then_one (g : Fragment 1) (r : ℕ) :
    ∃ f : Fragment ((r : ℤ) + 1), ratio f = ratio g ^ r / 2 := by
  induction r with
  | zero => exact ⟨one, by simpa only [pow_zero] using ratio_one⟩
  | succ r ih =>
    obtain ⟨f, hf⟩ := ih
    rw [Nat.cast_succ, add_comm ((r : ℤ) + 1) 1]
    refine ⟨cat g f, ?_⟩
    rw [ratio_cat, hf, pow_succ]
    ring

private theorem product_bounds (B : ℕ) :
    1 / 4 ≤ u (4 * B) ^ B / 2 ∧ u (4 * B) ^ B / 2 ≤ 1 / 2 := by
  let h := u (4 * B)
  obtain ⟨h0, h1⟩ : 0 ≤ h ∧ h ≤ 1 := u_Icc _
  have hbern : 1 + (B : ℚ) * (h - 1) ≤ h ^ B := by
    simpa using one_add_mul_le_pow (a := h - 1) (by linarith only [h0]) B
  have hcost : (B : ℚ) * (1 - h) ≤ 1 / 2 := by
    have he := u_lower (4 * B)
    push_cast at he
    have hle : 1 - h ≤ 2 / (4 * (B : ℚ) + 4) := by
      dsimp only [h]
      linarith only [he]
    calc
      (B : ℚ) * (1 - h) ≤ B * (2 / (4 * (B : ℚ) + 4)) := by gcongr
      _ ≤ 1 / 2 := by field_simp; linarith
  have hup : h ^ B ≤ 1 := pow_le_one₀ h0 h1
  change 1 / 4 ≤ h ^ B / 2 ∧ h ^ B / 2 ≤ 1 / 2
  constructor <;> linarith only [hbern, hcost, hup]

/-- A fragment of displacement `B + 1` whose survivor ratio lies in `[1/4, 1/2]`. -/
theorem highFragment (B : ℕ) : ∃ f : Fragment ((B : ℤ) + 1),
    (2 : ℤ) ^ f.n ≤ 4 * f.b ∧ 2 * f.b ≤ (2 : ℤ) ^ f.n := by
  obtain ⟨f, hf⟩ := copies_then_one (stage (4 * B)) B
  obtain ⟨hl, hu⟩ := product_bounds B
  change (f.b : ℚ) / 2 ^ f.n = u (4 * B) ^ B / 2 at hf
  rw [← hf] at hl hu
  have hp : 0 < (2 : ℚ) ^ f.n := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 4) hp, one_mul, mul_comm (f.b : ℚ) 4] at hl
  rw [div_le_div_iff₀ hp (by norm_num : (0 : ℚ) < 2), one_mul, mul_comm (f.b : ℚ) 2] at hu
  exact ⟨f, by exact_mod_cast hl, by exact_mod_cast hu⟩

end SumWalk
