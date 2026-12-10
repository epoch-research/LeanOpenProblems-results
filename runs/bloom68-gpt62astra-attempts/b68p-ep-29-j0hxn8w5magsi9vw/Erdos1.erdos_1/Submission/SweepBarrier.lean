import Mathlib.Tactic

/-!
# Slot geometry and a lower bound for the high exit

For each `m > 0`, `x m j` traces a triangle wave from `0` between `-m` and
`m`, with period `4*m`. A left edge advances one slot. Away from the turning
points, the opposite step lands one slot back in phase; `jump m = 4*m-1`
realizes this as a forward edge. A right edge out of the upper turning point
succeeds, while a right edge out of the lower turning point fails.
-/
namespace SplitFlow.Sweep

/-- Start in the middle of an up leg of the triangle wave. -/
def phase (m j : ℕ) : ℕ := (3*m + j) % (4*m)

def x (m j : ℕ) : ℤ :=
  if phase m j < 2*m then (m:ℤ) - phase m j else (phase m j:ℤ) - 3*m

def dir (m j : ℕ) : ℤ := if phase m j < 2*m then -1 else 1

def jump (m : ℕ) : ℕ := 4*m-1

private theorem phase_lt {m : ℕ} (hm : 0 < m) (j : ℕ) : phase m j < 4*m :=
  Nat.mod_lt _ (by omega)

private theorem phase_add (m j a : ℕ) : phase m (j+a) = (phase m j + a) % (4*m) := by
  simp only [phase, Nat.mod_add_mod, Nat.add_assoc]

private theorem phase_start {m : ℕ} (hm : 0 < m) : phase m 0 = 3*m := by
  simp only [phase, Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)

theorem x_start {m : ℕ} (hm : 0 < m) : x m 0 = 0 := by
  simp only [x, phase_start hm, Nat.cast_mul, Nat.cast_ofNat]; split <;> omega

theorem x_cap {m : ℕ} (hm : 0 < m) (b : ℕ) : x m (m + 4*m*b) = m := by
  have h : phase m (m + 4*m*b) = 0 := by
    unfold phase; rw [show 3*m + (m + 4*m*b) = 4*m + 4*m*b by omega]
    simp
  simp only [x, h, Nat.cast_zero]; split <;> omega

theorem dir_cases (m j : ℕ) : dir m j = -1 ∨ dir m j = 1 := by
  unfold dir; split <;> simp

theorem x_bound {m : ℕ} (hm : 0 < m) (j : ℕ) : -(m:ℤ) ≤ x m j ∧ x m j ≤ m := by
  have := phase_lt hm j
  unfold x; split <;> omega

theorem x_left {m : ℕ} (hm : 0 < m) (j : ℕ) : x m (j+1) = x m j + dir m j := by
  have hr := phase_lt hm j
  by_cases hh : phase m j + 1 < 4*m
  · have hh' : phase m (j+1) = phase m j + 1 := by
      rw [phase_add, Nat.mod_eq_of_lt hh]
    simp only [x, dir, hh', Nat.cast_add_one]; split_ifs <;> omega
  · have heq : phase m j + 1 = 4*m := by omega
    have hh' : phase m (j+1) = 0 := by rw [phase_add, heq, Nat.mod_self]
    simp only [x, dir, hh', Nat.cast_zero]; split_ifs <;> omega

theorem x_right {m : ℕ} (hm : 0 < m) {j : ℕ} (hn : phase m j ≠ 0)
    (hs : phase m j ≠ 2*m) : x m (j+jump m) = x m j - dir m j := by
  have hr := phase_lt hm j
  have hh : phase m (j+jump m) = phase m j - 1 := by
    rw [phase_add, show phase m j + jump m = (phase m j-1) + 4*m by unfold jump; omega]
    simp only [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
  simp only [x, dir, hh, Nat.cast_sub (show 1 ≤ phase m j by omega), Nat.cast_one]
  split_ifs <;> omega

theorem right_high {m : ℕ} (hm : 0 < m) {j : ℕ} (h : phase m j = 0) :
    x m j - dir m j = (m:ℤ)+1 := by
  simp only [x, dir, h, Nat.cast_zero]; split_ifs <;> omega

private theorem right_low {m j : ℕ} (h : phase m j = 2*m) :
    x m j - dir m j = -((m:ℤ)+1) := by
  simp [x, dir, h]; ring

/-- Probability starting at a slot `j ≤ J` of the actual finite DAG. The cap
has one success and one failure. Values for `j > J` are never used. -/
def hit (m : ℕ) (hm : 0 < m) (J : ℕ) (j : ℕ) : ℚ :=
  if _hj : j < J then
    (hit m hm J (j+1) +
      if phase m j = 0 then 1
      else if phase m j = 2*m then 0
      else if _hr : j+jump m ≤ J then hit m hm J (j+jump m) else 0) / 2
  else 1/2
termination_by J-j
decreasing_by all_goals first | omega | (unfold jump at *; omega)

/-- The root chooses entry to slot zero or immediate failure. -/
def rootHit (m : ℕ) (hm : 0 < m) (J : ℕ) : ℚ := hit m hm J 0 / 2

theorem hit_bounds {m : ℕ} (hm : 0 < m) (J : ℕ) (j : ℕ) :
    0 ≤ hit m hm J j ∧ hit m hm J j ≤ 1 := by
  by_cases hj : j < J
  · have hL := hit_bounds hm J (j+1)
    rw [hit, dif_pos hj]
    by_cases hhi : phase m j = 0
    · simp only [if_pos hhi]; constructor <;> linarith [hL.1, hL.2]
    · rw [if_neg hhi]
      by_cases hlo : phase m j = 2*m
      · rw [if_pos hlo]; constructor <;> linarith [hL.1, hL.2]
      · rw [if_neg hlo]
        by_cases has : j+jump m ≤ J
        · rw [dif_pos has]; have hR := hit_bounds hm J (j+jump m)
          constructor <;> linarith [hL.1, hL.2, hR.1, hR.2]
        · rw [dif_neg has]; constructor <;> linarith [hL.1, hL.2]
  · rw [hit, dif_neg hj]; norm_num
termination_by J-j
decreasing_by all_goals first | omega | (unfold jump at *; omega)

theorem root_upper {m : ℕ} (hm : 0 < m) (J : ℕ) :
    rootHit m hm J ≤ 1/2 := by
  unfold rootHit; linarith [(hit_bounds hm J 0).2]

/-- `F (x m j) - j` is bounded by `C` times the finite success probability.
Indeed, the left and reflected right steps increase the *sum* of `F` by
`4*m`, exactly the sum of the clock increments `1` and `jump m`. Thus the
comparison propagates backwards by averaging. At a barrier, `upper` or
`lower` bounds the reflected child's potential by its terminal payoff. For
an overrun, `horizon` puts that potential below the would-be landing time,
so its potential minus its clock is nonpositive, consistent with failure. -/
theorem compare {m : ℕ} (hm : 0 < m) (J : ℕ) (F : ℤ → ℚ) (C : ℚ)
    (hC : 0 ≤ C)
    (hF : ∀ z, F (z+1) + F (z-1) = 2*F z + 4*m)
    (upper : F ((m:ℤ)+1) ≤ C)
    (lower : F (-((m:ℤ)+1)) ≤ 0)
    (horizon : ∀ z : ℤ, -((m:ℤ)+1) ≤ z → z ≤ (m:ℤ)+1 → F z ≤ J)
    (j : ℕ) (hj : j ≤ J) : F (x m j) - j ≤ C * hit m hm J j := by
  by_cases he : j < J
  · have hL := compare hm J F C hC hF upper lower horizon (j+1) (by omega)
    have hstep := hF (x m j)
    have hsum : F (x m j + dir m j) + F (x m j - dir m j) = 2*F (x m j) + 4*m := by
      rcases dir_cases m j with hd | hd
      · simpa only [hd, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (F _) (F _)] using hstep
      · simpa only [hd] using hstep
    rw [x_left hm j] at hL
    have hc : (↑(j+jump m) : ℚ) = j + 4*m - 1 := by
      simp only [Nat.cast_add, jump, Nat.cast_sub (show 1 ≤ 4*m by omega), Nat.cast_one,
        Nat.cast_mul, Nat.cast_ofNat]; ring
    have hclock : (0:ℚ) ≤ ↑(j+jump m) := by positivity
    rw [hc] at hclock
    rw [hit, dif_pos he]
    by_cases hi : phase m j = 0
    · have hR : F (x m j - dir m j) ≤ C := (right_high hm hi) ▸ upper
      simp only [if_pos hi]; push_cast at hL; linarith
    · rw [if_neg hi]
      by_cases hlo : phase m j = 2*m
      · have hR : F (x m j - dir m j) ≤ 0 := (right_low hlo) ▸ lower
        rw [if_pos hlo]; push_cast at hL; linarith
      · rw [if_neg hlo]
        by_cases has : j+jump m ≤ J
        · rw [dif_pos has]
          have hR := compare hm J F C hC hF upper lower horizon (j+jump m) has
          rw [x_right hm hi hlo, hc] at hR
          push_cast at hL; linarith
        · rw [dif_neg has]
          have hb := x_bound hm j
          have hz : F (x m j - dir m j) ≤ J := by
            apply horizon <;> rcases dir_cases m j with hd | hd <;> rw [hd] <;> omega
          have hJ : (J:ℚ) ≤ ↑(j+jump m) := by exact_mod_cast (show J ≤ j+jump m by omega)
          rw [hc] at hJ; push_cast at hL; linarith
  · have hcap : j = J := by omega
    have hb := x_bound hm j
    have hz := horizon (x m j) (by omega) (by omega)
    have hcapQ : (j:ℚ) = J := by exact_mod_cast hcap
    rw [hit, dif_neg he]; linarith
termination_by J-j
decreasing_by all_goals first | omega | (unfold jump at *; omega)

/-- Start with a partial up leg of length `m`, then sweep for `2*(m+1)^2` periods.
Thus the last slot has phase zero and position `m` (see `x_cap`). -/
def capSlot (m : ℕ) : ℕ := m + 4*m*(2*(m+1)^2)

/-- For `g = m+1`, the one-sided quadratic `F(z) = 2*m*(z+g)^2` vanishes at
`-g` and reaches `C = 8*m*g^2` at `g`. On `[-g,g]` it never exceeds `C`,
which is at most `capSlot m`. Therefore `compare` applies even to jumps past
the cap. Since `F(0) = C/4`, entry succeeds with probability at least `1/4`;
the fair root spends another factor of two. -/
theorem upper_only {m : ℕ} (hm : 0 < m) :
    1/8 ≤ rootHit m hm (capSlot m) := by
  let g : ℚ := m+1
  let J := capSlot m
  let F (z : ℤ) : ℚ := 2*m*((z:ℚ)+g)^2
  let C : ℚ := 8*m*g^2
  have hmQ : (0:ℚ) < m := by exact_mod_cast hm
  have gpos : 0 < g := by dsimp [g]; positivity
  have cpos : 0 < C := by dsimp [C]; positivity
  have hJ : (J:ℚ) = m+C := by dsimp [J,capSlot,C,g]; push_cast; ring
  have hF (z : ℤ) : F (z+1) + F (z-1) = 2*F z + 4*m := by dsimp [F]; push_cast; ring
  have up : F ((m:ℤ)+1) ≤ C := by dsimp [F,C,g]; push_cast; linarith
  have dn : F (-((m:ℤ)+1)) ≤ 0 := by dsimp [F,g]; push_cast; linarith
  have ht (z : ℤ) (h1 : -((m:ℤ)+1) ≤ z) (h2 : z ≤ (m:ℤ)+1) : F z ≤ J := by
    have h1' : -g ≤ (z:ℚ) := by dsimp [g]; exact_mod_cast h1
    have h2' : (z:ℚ) ≤ g := by dsimp [g]; exact_mod_cast h2
    have hs := mul_le_mul_of_nonneg_left
      (sq_le_sq' (a := (z:ℚ)+g) (b := 2*g) (by linarith) (by linarith)) hmQ.le
    dsimp [F]; rw [hJ]; dsimp [C]; linarith
  have h := compare hm J F C cpos.le hF up dn ht 0 (by omega)
  rw [x_start hm] at h; simp only [Nat.cast_zero, sub_zero] at h
  have hf0 : F 0 = C*(1/4) := by dsimp [F,C]; ring
  rw [hf0] at h; have := le_of_mul_le_mul_left h cpos
  change 1/8 ≤ hit m hm J 0 / 2
  linarith

end SplitFlow.Sweep
