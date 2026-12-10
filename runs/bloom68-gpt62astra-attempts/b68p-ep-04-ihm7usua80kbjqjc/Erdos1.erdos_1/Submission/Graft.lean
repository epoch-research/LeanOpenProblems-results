import Submission.Transfer

/-! # Grafting packing blocks onto dissociated rows -/

namespace SumWalk

/-- A row has no nontrivial ternary relation. -/
def Dissoc {n : ℕ} (a : Fin n → ℤ) : Prop :=
  ∀ e : Fin n → ℤ, Ternary e → dot e a = 0 → ∀ i, e i = 0

private theorem abs_dot_le {n N : ℕ} {a e : Fin n → ℤ}
    (ha : ∀ i, 0 < a i ∧ a i ≤ (N : ℤ)) (he : Ternary e) :
    |dot e a| ≤ ((n * N : ℕ) : ℤ) := by
  calc
    |dot e a| ≤ ∑ i, |e i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (N : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_pos (ha i).1]
      exact (mul_le_of_le_one_left (ha i).1.le (he i)).trans (ha i).2
    _ = ((n * N : ℕ) : ℤ) := by simp

private def graftWeights {n B : ℕ} (a : Fin n → ℤ) (b : PackingBlock B) :
    Fin (n + b.n) → ℤ :=
  Fin.addCases (motive := fun _ => ℤ) (fun i => (b.q : ℤ) * a i) b.w

private theorem graft_dissoc {n N : ℕ} {a : Fin n → ℤ}
    (ha : ∀ i, 0 < a i ∧ a i ≤ (N : ℤ)) (hd : Dissoc a) (b : PackingBlock (n * N)) :
    Dissoc (graftWeights a b) := by
  intro e he hzero
  let u (i : Fin n) := e (Fin.castAdd b.n i)
  let v (i : Fin b.n) := e (Fin.natAdd n i)
  have hu : Ternary u := fun i => he (Fin.castAdd b.n i)
  have hv : Ternary v := fun i => he (Fin.natAdd n i)
  have hsplit : (b.q : ℤ) * dot u a + dot v b.w = 0 := by
    unfold dot graftWeights at hzero
    rw [Fin.sum_univ_add] at hzero
    simpa only [u, v, dot, Fin.addCases_left, Fin.addCases_right, Finset.mul_sum,
      mul_left_comm] using hzero
  -- The block would have to carry the negative of the old signed sum.
  have hcarry : dot v b.w = (-dot u a) * b.q := by linear_combination hsplit
  have hright : ∀ i, v i = 0 := (b.carry v _ hv hcarry).resolve_right (by
    rw [abs_neg]
    exact not_lt_of_ge (abs_dot_le ha hu))
  have hzv : dot v b.w = 0 := by simp [dot, hright]
  rw [hzv, add_zero] at hsplit
  have hzu : dot u a = 0 :=
    (mul_eq_zero.mp hsplit).resolve_left (by exact_mod_cast b.pos.ne')
  exact Fin.addCases (motive := fun i => e i = 0) (hd u hu hzu) hright

/-- The factor `c` bounds the height relative to `2^n`; the floor of five
ensures that the next row's height bound covers the block weights. -/
private def HasRow (c : ℝ) : Prop :=
  ∃ (n N : ℕ) (a : Fin n → ℤ), 5 ≤ N ∧ (∀ i, 0 < a i ∧ a i ≤ (N : ℤ)) ∧
    Dissoc a ∧ (N : ℝ) ≤ c * 2^n

private theorem graft (H : ∀ B : ℕ, Nonempty (PackingBlock B)) {c : ℝ} (hr : HasRow c) :
    HasRow (c * (3 / 4)) := by
  obtain ⟨n, N, a, hN, ha, hd, hheight⟩ := hr
  obtain ⟨b⟩ := H (n * N)
  have hq : 0 < (b.q : ℤ) := by exact_mod_cast b.pos
  refine ⟨n + b.n, b.q * N, graftWeights a b, ?_, ?_, graft_dissoc ha hd b, ?_⟩
  · exact hN.trans (Nat.le_mul_of_pos_left N b.pos)
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp only [graftWeights, Fin.addCases_left, Nat.cast_mul]
      exact ⟨mul_pos hq (ha j).1, mul_le_mul_of_nonneg_left (ha j).2 hq.le⟩
    · intro j
      simp only [graftWeights, Fin.addCases_right, Nat.cast_mul]
      refine ⟨(b.bounds j).1, (b.bounds j).2.trans ?_⟩
      rw [mul_comm (b.q : ℤ) (N : ℤ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) hq.le
  · have hs : 4 * (b.q : ℝ) ≤ 3 * (2 : ℝ)^b.n := by exact_mod_cast b.saving
    have hsave : (b.q : ℝ) ≤ (3 / 4) * 2^b.n := by linarith only [hs]
    calc
      ((b.q * N : ℕ) : ℝ) = (b.q : ℝ) * N := Nat.cast_mul _ _
      _ ≤ ((3 / 4) * 2^b.n) * (c * 2^n) := mul_le_mul hsave hheight (by positivity) (by positivity)
      _ = (c * (3 / 4)) * 2^(n + b.n) := by rw [pow_add]; ring

private theorem rows_pow (H : ∀ B : ℕ, Nonempty (PackingBlock B)) (k : ℕ) :
    HasRow (5 * (3 / 4)^k) := by
  induction k with
  | zero =>
    refine ⟨0, 5, Fin.elim0, le_rfl, fun i => i.elim0, fun _ _ _ i => i.elim0, ?_⟩
    norm_num
  | succ k ih =>
    simpa only [pow_succ, mul_assoc] using graft H ih

/-- With packing blocks for all carry bounds, the height of a dissociated
row can be made arbitrarily small relative to `2^n`. -/
theorem smallRows (H : ∀ B : ℕ, Nonempty (PackingBlock B)) (C : ℝ) (hC : 0 < C) :
    ∃ (n N : ℕ) (a : Fin n → ℤ), 0 < N ∧ (∀ i, 0 < a i ∧ a i ≤ (N : ℤ)) ∧
      Dissoc a ∧ (N : ℝ) ≤ C * 2^n := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hC (by norm_num : (0 : ℝ) < 5))
    (by norm_num : (3 / 4 : ℝ) < 1)
  have hc : 5 * (3 / 4 : ℝ)^k ≤ C := by linarith only [hk]
  obtain ⟨n, N, a, hN, ha, hd, hheight⟩ := rows_pow H k
  exact ⟨n, N, a, by omega, ha, hd, hheight.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

end SumWalk
