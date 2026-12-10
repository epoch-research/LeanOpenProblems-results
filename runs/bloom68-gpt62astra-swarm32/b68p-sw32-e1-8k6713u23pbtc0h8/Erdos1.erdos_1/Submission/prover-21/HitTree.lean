import Submission.TreeBasic

/-! # Finite symmetric walks hitting a prescribed displacement -/

namespace ErdosOne.HitTree
attribute [local simp] valid mass

theorem mass_nonneg (t : HitTree) : 0 ≤ t.mass := by
  induction t with
  | bad => simp
  | good => simp
  | fork l r hl hr => simp only [mass]; linarith

theorem mass_le_one (t : HitTree) : t.mass ≤ 1 := by
  induction t with
  | bad => simp
  | good => simp
  | fork l r hl hr => simp only [mass]; linarith

/-- Grafting a copy of `u` at each successful leaf of `t` represents carrying
out the two stopped walks in sequence. -/
def graft : HitTree → HitTree → HitTree
  | bad, _ => bad
  | good, u => u
  | fork l r, u => fork (l.graft u) (r.graft u)

@[simp] theorem mass_graft (t u : HitTree) : (t.graft u).mass = t.mass * u.mass := by
  induction t with
  | bad => simp [graft]
  | good => simp [graft]
  | fork l r hl hr => simp only [graft, mass, hl, hr]; ring

theorem targets_graft {t u : HitTree} {k j : ℤ} (ht : t.valid k) (hu : u.valid j) :
    (t.graft u).valid (k + j) := by
  induction t generalizing k with
  | bad => trivial
  | good =>
    change k = 0 at ht
    simpa [ht, graft] using hu
  | fork l r hl hr =>
    rcases ht with ⟨h₁, h₂⟩
    exact ⟨by convert hl h₁ using 1; ring, by convert hr h₂ using 1; ring⟩

/-- Truncated recursive attempt to advance by one. If the first step takes us
backwards, use two smaller attempts, which both need to succeed. -/
private def attempt : ℕ → HitTree
  | 0 => bad
  | n + 1 => fork good ((attempt n).graft (attempt n))

private theorem attempt_targets (n : ℕ) : (attempt n).valid 1 := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨by norm_num, targets_graft ih ih⟩

private theorem attempt_gain (n : ℕ) :
    (attempt (n + 1)).mass = (attempt n).mass + (1 - (attempt n).mass)^2 / 2 := by
  simp only [attempt, mass, mass_graft]
  ring

/-- A one-step target can be hit with probability as close to one as desired. -/
private theorem exists_hit_one (e : ℚ) (he : 0 < e) :
    ∃ t : HitTree, t.valid 1 ∧ 1 - e ≤ t.mass := by
  by_contra h
  have hsmall (n : ℕ) : (attempt n).mass < 1 - e := by
    by_contra! h'
    exact h ⟨_, attempt_targets n, h'⟩
  have hg (n : ℕ) : (n : ℚ) * (e ^ 2 / 2) ≤ (attempt n).mass := by
    induction n with
    | zero => simp [attempt]
    | succ n ih =>
      have hs : e ≤ 1 - (attempt n).mass := by linarith [hsmall n]
      have hs' := pow_le_pow_left₀ he.le hs 2
      rw [attempt_gain, Nat.cast_succ]
      nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / e ^ 2)
  have hm' := (div_lt_iff₀ (sq_pos_of_pos he)).mp hm
  linarith [hg m, mass_le_one (attempt m)]

private def repeatTree (t : HitTree) : ℕ → HitTree
  | 0 => good
  | n + 1 => (repeatTree t n).graft t

private theorem targets_repeat {t : HitTree} (ht : t.valid 1) (n : ℕ) :
    (repeatTree t n).valid (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [repeatTree] using targets_graft ih ht

private theorem repeat_mass_bound {t : HitTree} {e : ℚ} (h : 1 - e ≤ t.mass)
    (n : ℕ) : 1 - n * e ≤ (repeatTree t n).mass := by
  induction n with
  | zero => simp [repeatTree]
  | succ n ih =>
    simp only [repeatTree, mass_graft, Nat.cast_succ]
    have hdiff : 0 ≤ 1 - t.mass := by linarith [mass_le_one t]
    have ha := mul_nonneg (sub_nonneg.mpr (mass_le_one (repeatTree t n))) hdiff
    nlinarith

/-- For an arbitrary target there is a finite tree with all successful paths
ending exactly there and with success probability at least `1/2`. -/
theorem exists_hit (k : ℕ) : ∃ t : HitTree, t.valid (k : ℤ) ∧ (1/2 : ℚ) ≤ t.mass := by
  let e : ℚ := 1 / (2 * ((k : ℚ) + 1))
  have hk : 0 ≤ (k : ℚ) := Nat.cast_nonneg _
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨t, ht, h⟩ := exists_hit_one e he
  refine ⟨repeatTree t k, targets_repeat ht k, le_trans ?_ (repeat_mass_bound h k)⟩
  have hd : 2 * ((k : ℚ) + 1) ≠ 0 := by positivity
  dsimp [e]
  field_simp
  nlinarith

theorem exists_valid_mass (k : ℕ) : ∃ t : HitTree, t.valid (k : ℤ) ∧ (1/4 : ℚ) ≤ t.mass := by
  obtain ⟨t, h, hm⟩ := exists_hit k
  exact ⟨t, h, le_trans (by norm_num) hm⟩

end ErdosOne.HitTree

namespace ErdosOne

theorem exists_valid_mass (d : ℕ) : ∃ t : HitTree, t.valid (d : ℤ) ∧ (1/4 : ℚ) ≤ t.mass :=
  HitTree.exists_valid_mass d

end ErdosOne
