import FormalConjecturesUtil

/-!
# Finite mass bounds for a rolling dyadic schedule

`Schedule g st b` describes the block lengths, starts and slot-to-block lookup.
`Bounds b A K m` puts each slot mass between its block's weight and `K` times
that weight. No formula for the schedule or for the masses is required.
-/

namespace Erdos66.Roll.Mass

noncomputable section

/-- The mass scale in block `t`. -/
def w (A : ℝ) (t : ℕ) : ℝ := A * 2 ^ t

/-- Cumulative mass strictly before slot `i`. -/
def L (m : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range i, m j

/-- Input schedule. For lookup, only the interval-to-block direction is needed. -/
structure Schedule (g st b : ℕ → ℕ) : Prop where
  g_pos : ∀ t, 0 < g t
  g_mono : Monotone g
  g_step : ∀ t, g (t + 1) ≤ g t + 1
  st_zero : st 0 = 0
  st_succ : ∀ t, st (t + 1) = st t + g t
  block_eq : ∀ {j t}, st t ≤ j → j < st (t + 1) → b j = t

/-- Pointwise input on the masses; `K` is any real distortion factor at least one. -/
structure Bounds (b : ℕ → ℕ) (A K : ℝ) (m : ℕ → ℝ) : Prop where
  A_pos : 0 < A
  one_le_K : 1 ≤ K
  lower : ∀ j, w A (b j) ≤ m j
  upper : ∀ j, m j ≤ K * w A (b j)

variable {g st b : ℕ → ℕ} {A K : ℝ} {m : ℕ → ℝ}

theorem w_pos (hA : 0 < A) (t : ℕ) : 0 < w A t := by
  unfold w
  positivity

theorem w_succ (A : ℝ) (t : ℕ) : w A (t + 1) = 2 * w A t := by
  simp only [w, pow_succ]
  ring

@[simp] theorem L_zero (m : ℕ → ℝ) : L m 0 = 0 := by simp [L]

theorem Bounds.K_nonneg (hm : Bounds b A K m) : 0 ≤ K := by linarith [hm.one_le_K]

theorem Bounds.mass_nonneg (hm : Bounds b A K m) (j : ℕ) : 0 ≤ m j :=
  (w_pos hm.A_pos (b j)).le.trans (hm.lower j)

theorem L_nonneg (hm : Bounds b A K m) (i : ℕ) : 0 ≤ L m i :=
  Finset.sum_nonneg fun j _ => hm.mass_nonneg j

theorem L_mono (hm : Bounds b A K m) : Monotone (L m) := by
  apply monotone_nat_of_le_succ
  intro i
  simpa [L, Finset.sum_range_succ] using hm.mass_nonneg i

/-- A product of real radices can be rewritten as cumulative mass after taking logs. -/
theorem log_prod_eq_L {r : ℕ → ℝ} {i : ℕ} (hr : ∀ j < i, r j ≠ 0) :
    Real.log (∏ j ∈ Finset.range i, r j) = L (fun j => Real.log (r j)) i :=
  Real.log_prod fun j hj => hr j (Finset.mem_range.mp hj)

/-- The same rewrite for a product taken in `ℕ` before casting to `ℝ`. -/
theorem log_natProd_eq_L {r : ℕ → ℕ} {i : ℕ} (hr : ∀ j < i, 0 < r j) :
    Real.log ((∏ j ∈ Finset.range i, r j : ℕ) : ℝ) =
      L (fun j => Real.log (r j : ℝ)) i := by
  rw [Nat.cast_prod]
  exact log_prod_eq_L fun j hj => by exact_mod_cast (hr j hj).ne'

/-- Constant pointwise bounds give bounds on the mass of a half-open interval. -/
theorem L_sub_bounds {u v : ℕ} {lo hi : ℝ} (huv : u ≤ v)
    (h : ∀ j, u ≤ j → j < v → lo ≤ m j ∧ m j ≤ hi) :
    ((v - u : ℕ) : ℝ) * lo ≤ L m v - L m u ∧
      L m v - L m u ≤ ((v - u : ℕ) : ℝ) * hi := by
  have h' (j : ℕ) (hj : j ∈ Finset.Ico u v) :=
    h j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
  have hl := Finset.sum_le_sum (fun j hj => (h' j hj).1)
  have hh := Finset.sum_le_sum (fun j hj => (h' j hj).2)
  rw [show L m v - L m u = ∑ j ∈ Finset.Ico u v, m j from
    (Finset.sum_Ico_eq_sub m huv).symm]
  simpa [nsmul_eq_mul] using And.intro hl hh

theorem mass_in_block (hs : Schedule g st b) (hm : Bounds b A K m) {j t : ℕ}
    (hlo : st t ≤ j) (hhi : j < st (t + 1)) : w A t ≤ m j ∧ m j ≤ K * w A t := by
  simpa only [hs.block_eq hlo hhi] using And.intro (hm.lower j) (hm.upper j)

/-- A full block contributes between `g t * w A t` and `K * g t * w A t`. -/
theorem L_block_increment (hs : Schedule g st b) (hm : Bounds b A K m) (t : ℕ) :
    (g t : ℝ) * w A t ≤ L m (st (t + 1)) - L m (st t) ∧
      L m (st (t + 1)) - L m (st t) ≤ K * (g t : ℝ) * w A t := by
  have hst : st t ≤ st (t + 1) := by rw [hs.st_succ]; omega
  have hlen : st (t + 1) - st t = g t := by simp [hs.st_succ]
  have h := L_sub_bounds hst (fun _ hj hj' => mass_in_block hs hm hj hj')
  rw [hlen] at h
  exact ⟨h.1, by linarith only [h.2]⟩

/-- The entire past at a block start costs at most one upper-bound block at its new scale. -/
theorem L_start_le (hs : Schedule g st b) (hm : Bounds b A K m) (t : ℕ) :
    L m (st t) ≤ K * (g t : ℝ) * w A t := by
  induction t with
  | zero =>
    rw [hs.st_zero, L_zero]
    exact mul_nonneg (mul_nonneg hm.K_nonneg (Nat.cast_nonneg _)) (w_pos hm.A_pos _).le
  | succ t ih =>
    have hg : (g t : ℝ) ≤ (g (t + 1) : ℝ) := by exact_mod_cast hs.g_mono (Nat.le_succ t)
    calc
      L m (st (t + 1)) ≤ 2 * (K * (g t : ℝ) * w A t) := by
        linarith only [ih, (L_block_increment hs hm t).2]
      _ = K * (g t : ℝ) * w A (t + 1) := by rw [w_succ]; ring
      _ ≤ K * (g (t + 1) : ℝ) * w A (t + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hm.K_nonneg) (w_pos hm.A_pos _).le

/-- The upper estimate holds even at the right endpoint and also in block zero. -/
theorem L_le_two_blocks (hs : Schedule g st b) (hm : Bounds b A K m) {t i : ℕ}
    (hi : i ≤ st (t + 1)) : L m i ≤ 2 * K * (g t : ℝ) * w A t := by
  exact (L_mono hm hi).trans (by linarith only [L_start_le hs hm t, (L_block_increment hs hm t).2])

/-- In a noninitial block, at least the whole preceding block has been accumulated. -/
theorem L_in_block_bounds (hs : Schedule g st b) (hm : Bounds b A K m) {t i : ℕ}
    (ht : 1 ≤ t) (hlo : st t ≤ i) (hhi : i < st (t + 1)) :
    ((g t : ℝ) - 1) * w A t / 2 ≤ L m i ∧ L m i ≤ 2 * K * (g t : ℝ) * w A t := by
  refine ⟨?_, L_le_two_blocks hs hm hhi.le⟩
  cases t with
  | zero => omega
  | succ t =>
    have hg : (g (t + 1) : ℝ) ≤ (g t : ℝ) + 1 := by exact_mod_cast hs.g_step t
    have hmul := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hg) (w_pos hm.A_pos t).le
    rw [w_succ]
    linarith only [hmul, (L_block_increment hs hm t).1, L_nonneg hm (st t), L_mono hm hlo]

/-- Natural subtraction truncates an overlong lookback to the initial start. -/
theorem L_start_sub_eq_zero (hs : Schedule g st b) {t d : ℕ} (ht : t ≤ d) :
    L m (st (t - d)) = 0 := by rw [Nat.sub_eq_zero_of_le ht, hs.st_zero, L_zero]

/-- Looking back `d` blocks saves the dyadic factor `2 ^ d` (also true if `t < d`). -/
theorem L_start_sub_le (hs : Schedule g st b) (hm : Bounds b A K m) (t d : ℕ) :
    L m (st (t - d)) ≤ K * ((g t : ℝ) / 2 ^ d) * w A t := by
  by_cases hd : d ≤ t
  · have hg : (g (t - d) : ℝ) ≤ (g t : ℝ) := by exact_mod_cast hs.g_mono (Nat.sub_le t d)
    have hw : w A (t - d) * (2 : ℝ) ^ d = w A t := by
      simp only [w, mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
    calc
      L m (st (t - d)) ≤ K * (g (t - d) : ℝ) * w A (t - d) := L_start_le hs hm _
      _ ≤ K * (g t : ℝ) * w A (t - d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg hm.K_nonneg) (w_pos hm.A_pos _).le
      _ = K * ((g t : ℝ) / 2 ^ d) * w A t := by rw [← hw]; field_simp
  · rw [L_start_sub_eq_zero hs (Nat.le_of_lt (Nat.lt_of_not_ge hd))]
    exact mul_nonneg (mul_nonneg hm.K_nonneg (by positivity)) (w_pos hm.A_pos _).le

/-- Reserve bound for the schedule's particular lookback `g t`. -/
theorem L_lag_le (hs : Schedule g st b) (hm : Bounds b A K m) (t : ℕ) :
    L m (st (t - g t)) ≤ K * ((g t : ℝ) / 2 ^ g t) * w A t :=
  L_start_sub_le hs hm t (g t)

/-- A window of at most `g (t - 1)` slots ending in block `t` can reach back at
most to the preceding block. This includes `C = 0` and `t = 0`. -/
theorem L_recent_bounds (hs : Schedule g st b) (hm : Bounds b A K m) {t i C : ℕ}
    (hC : C ≤ g (t - 1)) (hlo : st t ≤ i) (hhi : i < st (t + 1)) (hCi : C ≤ i) :
    (C : ℝ) * w A t / 2 ≤ L m i - L m (i - C) ∧
      L m i - L m (i - C) ≤ (C : ℝ) * K * w A t := by
  have hwin (j : ℕ) (hleft : i - C ≤ j) (hright : j < i) :
      w A t / 2 ≤ m j ∧ m j ≤ K * w A t := by
    by_cases hj : st t ≤ j
    · obtain ⟨hl, hu⟩ := mass_in_block hs hm hj (hright.trans hhi)
      exact ⟨by linarith only [hl, w_pos hm.A_pos t], hu⟩
    · cases t with
      | zero => simp [hs.st_zero] at hj
      | succ t =>
        have hC' : C ≤ g t := by simpa using hC
        have hprev : st t ≤ j := by have := hs.st_succ t; omega
        obtain ⟨hl, hu⟩ := mass_in_block hs hm hprev (lt_of_not_ge hj)
        rw [w_succ]
        have hKw := mul_nonneg hm.K_nonneg (w_pos hm.A_pos t).le
        exact ⟨by linarith only [hl], by linarith only [hu, hKw]⟩
  have h := L_sub_bounds (Nat.sub_le i C) hwin
  rw [Nat.sub_sub_self hCi] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

end

end Erdos66.Roll.Mass
