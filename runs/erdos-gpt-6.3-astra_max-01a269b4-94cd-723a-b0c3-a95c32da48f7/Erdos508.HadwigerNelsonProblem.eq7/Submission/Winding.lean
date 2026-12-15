import FormalConjecturesUtil

/-!
# Odd winding of a cleanly separated circular word

View the three colors as the vertices of an oriented triangle of circumference
three. Along the sampled path take signed unit steps, but between samples one
sixth of a turn apart always take the positive displacement. Clean separation
makes the difference between these two lifts of a sixth-turn constant.
-/

namespace Erdos508.Parity

/-- Positive displacement, used only for distinct endpoints. -/
private def disp (x y : Fin 3) : ℤ := if y.val = (x.val + 1) % 3 then 1 else 2

private def step (x y : Fin 3) : ℤ := if x = y then 0 else if disp x y = 1 then 1 else -1

private lemma disp_bounds : ∀ x y, 1 ≤ disp x y ∧ disp x y ≤ 2 := by decide

/-- Moving both endpoints forward one sample. If the first endpoint
changes color, the two positive displacements must be 1 and 2 in some order. -/
private lemma clean_square : ∀ x x' y y' : Fin 3,
    x ≠ y → x ≠ y' → x' ≠ y → x' ≠ y' →
    disp x' y' + step x x' = disp x y + step y y' ∧
    (x ≠ x' → disp x y + disp x' y' = 3) := by decide

private def crossing (a b x y : Fin 3) : ℤ :=
  if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then step x y else 0

/-- Cut the triangle at the edge `ab`, placing its third vertex at height 0. -/
private def height (a b x : Fin 3) : ℤ :=
  if x = a then step a b else if x = b then step b a else 0

private lemma step_eq : ∀ a b x y : Fin 3, a ≠ b →
    step x y = height a b y - height a b x + 3 * crossing a b x y := by decide

private lemma crossing_mod_two : ∀ a b x y : Fin 3, a ≠ b →
    (crossing a b x y : ZMod 2) =
      if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0 := by decide

/-- The integer lift of the path from index 0 to index `n`, starting at 0. -/
private def rise (w : ℕ → Fin 3) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, step (w i) (w (i+1))

private lemma rise_succ (w : ℕ → Fin 3) (n : ℕ) :
    rise w (n+1) = rise w n + step (w n) (w (n+1)) := Finset.sum_range_succ _ _

private lemma disp_height : ∀ a b x y : Fin 3, a ≠ b → x ≠ y →
    3 ∣ height a b y - height a b x - disp x y := by decide

/-- The height differences telescope. In particular, on a closed path the
rise is three times the signed crossing count of *any* edge. -/
private lemma rise_eq (w : ℕ → Fin 3) (p : ℕ) (a b : Fin 3) (hab : a ≠ b) :
    rise w p = height a b (w p) - height a b (w 0) +
      3 * ∑ i ∈ Finset.range p, crossing a b (w i) (w (i+1)) := by
  unfold rise
  simp_rw [step_eq a b _ _ hab]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_range_sub (fun n => height a b (w n))]

private lemma rise_period {p : ℕ} (w : ℕ → Fin 3) (period : ∀ n, w (n+p) = w n) (n : ℕ) :
    rise w (n+p) = rise w n + rise w p := by
  induction n with
  | zero => simp [rise]
  | succ n ih =>
    rw [Nat.succ_add, rise_succ, show n+p+1 = n+1+p by omega,
      period n, period (n+1), ih, rise_succ w n]
    omega

/-- From sample `n` keep the first displacement of the hexagon explicit,
and bound each of the remaining five by 1 and 2. -/
private lemma hexagon_bounds {m : ℕ} (w : ℕ → Fin 3) (period : ∀ n, w (n+6*m) = w n)
    (k : ℤ) (shift : ∀ n, rise w (n+m) = rise w n + k + disp (w n) (w (n+m))) (n : ℕ) :
    6*k + disp (w n) (w (n+m)) + 5 ≤ rise w (6*m) ∧
    rise w (6*m) ≤ 6*k + disp (w n) (w (n+m)) + 10 := by
  have bounds (j r : ℕ) :
      rise w j + (r : ℤ)*(k+1) ≤ rise w (j+r*m) ∧
      rise w (j+r*m) ≤ rise w j + (r : ℤ)*(k+2) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, shift, Nat.cast_succ, add_mul, add_mul]
      have := disp_bounds (w (j+r*m)) (w (j+r*m+m))
      omega
  have h := bounds (n+m) 5
  rw [show n+m+5*m = n+6*m by omega, rise_period w period n, shift n] at h
  norm_num at h
  omega

/-- More precisely, the signed number of crossings of each edge is 3 modulo 6. -/
private lemma signed_winding {m : ℕ} (hm : 0 < m) (w : ℕ → Fin 3)
    (period : ∀ n, w (n+6*m) = w n) (sep : ∀ n, w n ≠ w (n+m))
    (forward : ∀ n, w n ≠ w (n+m+1)) (backward : ∀ n, w (n+1) ≠ w (n+m))
    (a b : Fin 3) (hab : a ≠ b) :
    ∃ r : ℤ, ∑ i ∈ Finset.range (6*m), crossing a b (w i) (w (i+1)) = 3 + 6*r := by
  have clean (n : ℕ) := clean_square (w n) (w (n+1)) (w (n+m)) (w (n+m+1))
    (sep n) (forward n) (backward n) (by rw [show n+m+1 = n+1+m by omega]; exact sep _)
  -- The difference of the two lifts of a sixth-turn is a fixed multiple of 3.
  let k := rise w m - disp (w 0) (w m)
  have shift (n : ℕ) : rise w (n+m) = rise w n + k + disp (w n) (w (n+m)) := by
    induction n with
    | zero => simp [k, rise]
    | succ n ih =>
      have := (clean n).1
      rw [Nat.succ_add, Nat.succ_eq_add_one (n+m), rise_succ, rise_succ w n, ih]
      omega
  have hk : 3 ∣ k := by
    have := disp_height a b (w 0) (w m) hab (by simpa using sep 0)
    unfold k
    rw [rise_eq w m a b hab]
    omega
  -- Some adjacent samples differ, so the two corresponding hexagons
  -- have first displacements 1 and 2 in some order.
  have change : ∃ n, w n ≠ w (n+1) := by
    by_contra! h
    have flat (j : ℕ) (hj : 1 ≤ j) : w 0 = w j := by
      induction j, hj using Nat.le_induction with
      | base => exact h 0
      | succ j _ ih => exact ih.trans (h j)
    exact sep 0 (by simpa using flat m hm)
  obtain ⟨n, hn⟩ := change
  have pair := (clean n).2 hn
  have h₀ := hexagon_bounds w period k shift n
  have h₁ := hexagon_bounds w period k shift (n+1)
  rw [show n+1+m = n+m+1 by omega] at h₁
  have closed := rise_eq w (6*m) a b hab
  rw [show w (6*m) = w 0 by simpa using period 0, sub_self, zero_add] at closed
  -- The sum of the six positive displacements is strictly between 6 and 12
  -- and divisible by 3, so it is 9.
  have total : rise w (6*m) = 6*k + 9 := by omega
  obtain ⟨r, hr⟩ := hk
  exact ⟨r, by omega⟩

/-- Every edge of the color triangle occurs an odd number of times around
any circular sample with disjoint supports a sixth-turn apart. -/
theorem winding {m : ℕ} (hm : 0 < m) (w : ℕ → Fin 3)
    (period : ∀ n, w (n+6*m) = w n) (sep : ∀ n, w n ≠ w (n+m))
    (forward : ∀ n, w n ≠ w (n+m+1)) (backward : ∀ n, w (n+1) ≠ w (n+m))
    (a b : Fin 3) (hab : a ≠ b) :
    ∑ n ∈ Finset.range (6*m), (if (w n = a ∧ w (n+1) = b) ∨ (w n = b ∧ w (n+1) = a)
      then 1 else 0 : ZMod 2) = 1 := by
  obtain ⟨r, hr⟩ := signed_winding hm w period sep forward backward a b hab
  calc
    _ = (↑(∑ i ∈ Finset.range (6*m), crossing a b (w i) (w (i+1))) : ZMod 2) := by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ => (crossing_mod_two a b _ _ hab).symm
    _ = 1 := by
      rw [hr]
      push_cast
      rw [show (6 : ZMod 2) = 0 by decide, zero_mul, add_zero]
      decide

end Erdos508.Parity
