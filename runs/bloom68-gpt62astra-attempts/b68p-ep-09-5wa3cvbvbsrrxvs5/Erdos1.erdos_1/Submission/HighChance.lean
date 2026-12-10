import Submission.WalkBase

/-!
# Finite stopped walks with high success probability

Use the coordinate `x = 1 - level`: success is `x = 0`, the lower barrier
is `x = b`, and the root has `x = 1`. The time layers are padded so that
both heads of every edge skip at least one index.
-/

namespace E1

private def width (b : ℕ) := b + 2
private def count (b m : ℕ) := m * width b
private def row (b i : ℕ) := i / width b
private def depth (b i : ℕ) := i % width b

private theorem width_pos (b : ℕ) : 0 < width b := by simp [width]

private theorem row_index {b t d : ℕ} (hd : d < width b) :
    row b (t * width b + d) = t := by
  rw [row, Nat.mul_comm t, Nat.mul_add_div (width_pos b), Nat.div_eq_of_lt hd, Nat.add_zero]

private theorem depth_index {b t d : ℕ} (hd : d < width b) :
    depth b (t * width b + d) = d := Nat.mul_add_mod_of_lt hd

private theorem index_lt {b t d m : ℕ} (ht : t < m) (hd : d < width b) :
    t * width b + d < count b m := calc
  _ < (t + 1) * width b := by simpa [Nat.add_mul] using Nat.add_lt_add_left hd (t * width b)
  _ ≤ count b m := Nat.mul_le_mul_right _ ht

/-- Destination at time `t` and coordinate `x`. Test success before timeout. -/
private def dest (b m t : ℕ) : ℕ → ℕ
  | 0 => count b m
  | d + 1 => if t < m ∧ d + 1 < b then t * width b + d else count b m + 1

/-- Dummy source states always lead to failure. -/
private def edge (b m i x : ℕ) :=
  if depth b i + 1 < b then dest b m (row b i + 1) x else count b m + 1

private def height (b m i : ℕ) : ℤ :=
  if i = count b m then 1 else -(depth b i : ℤ)

private theorem dest_bound (b m t x : ℕ) : dest b m t x ≤ count b m + 1 := by
  cases x with
  | zero => simp [dest]
  | succ d =>
    simp only [dest]
    split
    next h =>
      have hd : d < width b := by dsimp [width]; omega
      exact (index_lt h.1 hd).le.trans (Nat.le_succ _)
    next => exact le_rfl

private theorem dest_ge {b m t : ℕ} (ht : t ≤ m) (x : ℕ) :
    t * width b ≤ dest b m t x := by
  have h : t * width b ≤ count b m := Nat.mul_le_mul_right _ ht
  cases x with
  | zero => exact h
  | succ d => simp only [dest]; split <;> omega

private theorem edge_bound (b m i x : ℕ) : edge b m i x ≤ count b m + 1 := by
  unfold edge
  split
  · apply dest_bound
  · exact le_rfl

private theorem edge_later {b m i : ℕ} (hi : i < count b m) (x : ℕ) :
    i + 1 < edge b m i x := by
  unfold edge
  split
  next h =>
    have ht : row b i < m := (Nat.div_lt_iff_lt_mul (width_pos b)).2 hi
    apply lt_of_lt_of_le ?_ (dest_ge (b := b) (t := row b i + 1) ht x)
    have hi' : row b i * width b + depth b i = i := Nat.div_add_mod' i _
    have hd : depth b i + 1 < width b := by dsimp [width]; omega
    rw [Nat.add_mul, Nat.one_mul]
    omega
  next => omega

private theorem height_src {b m i : ℕ} (hi : i < count b m) :
    height b m i = -(depth b i : ℤ) := by simp [height, ne_of_lt hi]

private theorem height_dest {b m t x : ℕ} (h : dest b m t x ≤ count b m) :
    height b m (dest b m t x) = 1 - (x : ℤ) := by
  cases x with
  | zero => simp [dest, height]
  | succ d =>
    by_cases ha : t < m ∧ d + 1 < b
    · have hd : d < width b := by dsimp [width]; omega
      rw [dest, if_pos ha, height_src (index_lt ha.1 hd), depth_index hd]
      push_cast
      ring
    · simp [dest, ha] at h

private theorem height_edge {b m i x : ℕ} (h : edge b m i x ≤ count b m) :
    height b m (edge b m i x) = 1 - (x : ℤ) := by
  by_cases ha : depth b i + 1 < b
  · rw [edge, if_pos ha] at h ⊢
    exact height_dest h
  · simp [edge, ha] at h

private def stripWalk (b m : ℕ) (hm : 0 < m) : Walk where
  k := count b m
  hk := Nat.mul_pos hm (width_pos b)
  pos i := edge b m i (depth b i)
  neg i := edge b m i (depth b i + 2)
  pos_later _ hi := edge_later hi _
  neg_later _ hi := edge_later hi _
  pos_bound _ _ := edge_bound ..
  neg_bound _ _ := edge_bound ..
  level := height b m
  level_root := by
    rw [height_src (b := b) (m := m) (Nat.mul_pos hm (width_pos b))]
    simp [depth]
  level_win := by simp [height]
  level_pos i hi hp := by
    rw [height_edge hp, height_src hi]
    ring
  level_neg i hi hn := by
    rw [height_edge hn, height_src hi]
    push_cast
    ring

/-- Success probability with `n` remaining steps, starting at distance `x`
from the upper barrier. In particular, reaching `0` on the last step wins. -/
private noncomputable def prob (b : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, d + 1 => if d + 1 < b then (prob b n d + prob b n (d + 2)) / 2 else 0

private theorem prob_top (b n : ℕ) : prob b n 0 = 1 := by cases n <;> rfl

private theorem prob_out {b d : ℕ} (n : ℕ) (h : ¬d + 1 < b) : prob b n (d + 1) = 0 := by
  cases n <;> simp [prob, h]

private theorem prob_bounds (b n x : ℕ) : 0 ≤ prob b n x ∧ prob b n x ≤ 1 := by
  induction n generalizing x with
  | zero => cases x <;> norm_num [prob]
  | succ n ih =>
    cases x with
    | zero => norm_num [prob]
    | succ d =>
      by_cases h : d + 1 < b
      · rw [prob, if_pos h]
        obtain ⟨hp, hp'⟩ := ih d
        obtain ⟨hn, hn'⟩ := ih (d + 2)
        constructor <;> linarith
      · norm_num [prob, h]

private noncomputable def stripVal (b m i : ℕ) : ℝ :=
  if i = count b m then 1 else if i = count b m + 1 then 0
  else prob b (m - row b i) (depth b i + 1)

private theorem val_win (b m : ℕ) : stripVal b m (count b m) = 1 := by simp [stripVal]
private theorem val_lose (b m : ℕ) : stripVal b m (count b m + 1) = 0 := by simp [stripVal]

private theorem val_src {b m i : ℕ} (hi : i < count b m) :
    stripVal b m i = prob b (m - row b i) (depth b i + 1) := by
  have h : i ≠ count b m + 1 := by omega
  simp [stripVal, ne_of_lt hi, h]

private theorem val_dest (b m t x : ℕ) :
    stripVal b m (dest b m t x) = prob b (m - t) x := by
  cases x with
  | zero => simp [dest, val_win, prob_top]
  | succ d =>
    by_cases ht : t < m
    · by_cases hd : d + 1 < b
      · have hw : d < width b := by dsimp [width]; omega
        rw [dest, if_pos ⟨ht, hd⟩, val_src (index_lt ht hw), row_index hw, depth_index hw]
      · simp [dest, hd, val_lose, prob_out _ hd]
    · have hn : m - t = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt ht)
      simp [dest, ht, hn, prob, val_lose]

private theorem val_avg {b m i : ℕ} (hi : i < count b m) :
    stripVal b m i = (stripVal b m (edge b m i (depth b i)) +
      stripVal b m (edge b m i (depth b i + 2))) / 2 := by
  rw [val_src hi]
  by_cases hd : depth b i + 1 < b
  · simp only [edge, if_pos hd, val_dest]
    have ht : row b i < m := (Nat.div_lt_iff_lt_mul (width_pos b)).2 hi
    have hn : m - row b i = (m - (row b i + 1)) + 1 := by omega
    rw [hn, prob, if_pos hd]
  · simp [edge, hd, val_lose, prob_out _ hd]

private noncomputable def stripChance (b m : ℕ) (hm : 0 < m) : Chance (stripWalk b m hm) where
  val := stripVal b m
  win := val_win b m
  lose := val_lose b m
  bounds i _ := by
    unfold stripVal
    split
    · norm_num
    · split
      · norm_num
      · apply prob_bounds
  avg _ hi := val_avg hi

/-- The comparison polynomial `n - 2*b*x + x^2` averages exactly under one
step: the decrease of `n` cancels the mean increase of `x^2`. It is below
`b^2 * prob` at timeout and at either barrier, hence throughout the strip. -/
private theorem prob_lower (b n x : ℕ) (hn : n ≤ b ^ 2) (hx : x ≤ b) :
    (n : ℝ) - 2 * b * x + (x : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * prob b n x := by
  induction n generalizing x with
  | zero =>
    have hxb : (x : ℝ) ≤ b := by exact_mod_cast hx
    have h2 : (x : ℝ) ≤ 2 * b := by linarith [Nat.cast_nonneg (α := ℝ) b]
    apply le_trans ?_ (mul_nonneg (sq_nonneg _) (prob_bounds b 0 x).1)
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) x) (sub_nonneg.mpr h2)]
  | succ n ih =>
    have hn' : n ≤ b ^ 2 := by omega
    have hnr : ((n + 1 : ℕ) : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast hn
    cases x with
    | zero => simpa [prob] using hnr
    | succ d =>
      by_cases ha : d + 1 < b
      · have hp := ih d hn' (by omega)
        have hm := ih (d + 2) hn' (by omega)
        rw [prob, if_pos ha]
        push_cast at hp hm ⊢
        linarith only [hp, hm]
      · have he : d + 1 = b := by omega
        have hr : ((d + 1 : ℕ) : ℝ) = (b : ℝ) := by exact_mod_cast he
        rw [prob, if_neg ha, mul_zero, hr]
        nlinarith only [hnr]

/-- A fair, finite, ordered walk can hit level `1` with probability
arbitrarily close to `1`. -/
theorem highChance (δ : ℝ) (hδ : 0 < δ) : ∃ (W : Walk) (S : Chance W), 1 - S.val 0 < δ := by
  obtain ⟨b, hb⟩ := exists_nat_gt (2 / δ)
  have hbδ := (div_lt_iff₀ hδ).mp hb
  have hbpos : 0 < (b : ℝ) := (div_pos (by norm_num : (0 : ℝ) < 2) hδ).trans hb
  have hbn : 0 < b := by exact_mod_cast hbpos
  have hm : 0 < b ^ 2 := pow_pos hbn _
  refine ⟨stripWalk b (b ^ 2) hm, stripChance b (b ^ 2) hm, ?_⟩
  change 1 - stripVal b (b ^ 2) 0 < δ
  have hk : 0 < count b (b ^ 2) := Nat.mul_pos hm (width_pos b)
  rw [val_src hk]
  simp only [row, depth, Nat.zero_div, Nat.zero_mod, Nat.sub_zero, Nat.zero_add]
  have h := prob_lower b (b ^ 2) 1 le_rfl hbn
  push_cast at h
  by_contra! hbad
  have hscale := mul_le_mul_of_nonneg_left hbad (sq_nonneg (b : ℝ))
  nlinarith only [h, hscale, mul_lt_mul_of_pos_right hbδ hbpos]

end E1
