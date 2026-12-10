import FormalConjecturesUtil

/-!
# The odd cyclic scalar filter

Row `i` adds half the successor coordinate to the current one. The two
contributions coincide (and are added) in the one-coordinate case `k = 0`.
-/

namespace Erdos1

open Matrix
open scoped BigOperators

/-- The identity plus half the cyclic successor, on an odd number of coordinates. -/
def oddCyc (k : ℕ) : Matrix (Fin (2*k+1)) (Fin (2*k+1)) ℚ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) +
    (if finRotate (2*k+1) i = j then (1/2 : ℚ) else 0)

theorem oddCyc_mulVec (k : ℕ) (z : Fin (2*k+1) → ℚ) (i : Fin (2*k+1)) :
    (oddCyc k *ᵥ z) i = z i + (1/2 : ℚ) * z (finRotate (2*k+1) i) := by
  simp [Matrix.mulVec, dotProduct, oddCyc, add_mul, ite_mul, Finset.sum_add_distrib]

theorem oddCyc_col_sum (k : ℕ) (j : Fin (2*k+1)) : (∑ i, oddCyc k i j) = 3/2 := by
  simp only [oddCyc, Matrix.of_apply, Finset.sum_add_distrib]
  rw [Equiv.sum_comp (finRotate (2*k+1)) (fun i ↦ if i = j then (1/2 : ℚ) else 0)]
  norm_num

private theorem rotate_castSucc {n : ℕ} (i : Fin n) :
    finRotate (n+1) i.castSucc = i.succ := finRotate_of_lt i.isLt

/-- A nonzero integral entry forces a strictly opposite sign at the next entry. -/
private theorem next_sign {a b : ℚ} (ha : ∃ t : ℤ, a = (t : ℚ))
    (h : |a + (1/2 : ℚ) * b| < 1) : (0 < a → b < 0) ∧ (a < 0 → 0 < b) := by
  obtain ⟨t, rfl⟩ := ha
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  constructor
  · intro ht
    have hti : (0 : ℤ) < t := by exact_mod_cast ht
    have ht1 : (1 : ℚ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    linarith
  · intro ht
    have hti : t < (0 : ℤ) := by exact_mod_cast ht
    have ht1 : (t : ℚ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
    linarith

/-- Crossing an even number of integral entries preserves a strict initial sign. -/
private theorem even_path_sign (k : ℕ) (z : Fin (2*k+1) → ℚ)
    (hint : ∀ i : Fin (2*k), ∃ a : ℤ, z i.castSucc = (a : ℚ))
    (hrow : ∀ i : Fin (2*k), |z i.castSucc + (1/2 : ℚ) * z i.succ| < 1) :
    (0 < z 0 → 0 < z (Fin.last (2*k))) ∧ (z 0 < 0 → z (Fin.last (2*k)) < 0) := by
  induction k with
  | zero => exact ⟨id, id⟩
  | succ k ih =>
    have h₀ := next_sign (hint 0) (hrow 0)
    have h₁ := next_sign (hint (0 : Fin (2*k+1)).succ) (hrow (0 : Fin (2*k+1)).succ)
    have ht := ih (fun j ↦ z j.succ.succ) (fun i ↦ hint i.succ.succ) (fun i ↦ hrow i.succ.succ)
    exact ⟨fun h ↦ ht.1 (h₁.2 (h₀.1 h)), fun h ↦ ht.2 (h₁.1 (h₀.2 h))⟩

/-- For a non-cyclic path ending in the open unit interval, a nonzero head has
its own sign in the sum. Keeping the zero-fiber statement in the induction
also covers a path with any number of leading zeros. -/
private theorem path_sum (n : ℕ) (z : Fin (n+1) → ℚ)
    (hint : ∀ i : Fin n, ∃ a : ℤ, z i.castSucc = (a : ℚ))
    (hrow : ∀ i : Fin n, |z i.castSucc + (1/2 : ℚ) * z i.succ| < 1)
    (hend : |z (Fin.last n)| < 1) :
    |z 0| ≤ 1 ∧ |∑ i, z i| < 1 ∧ (0 < z 0 → 0 < ∑ i, z i) ∧
      (z 0 < 0 → (∑ i, z i) < 0) ∧ ((∑ i, z i) = 0 → z = 0) := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_one]
    refine ⟨le_of_lt hend, hend, id, id, ?_⟩
    intro h
    funext i
    have hi : i = 0 := Fin.ext (by simp)
    simpa [hi] using h
  | succ n ih =>
    let v : Fin (n+1) → ℚ := fun i ↦ z i.succ
    obtain ⟨hb, ht, hp, hm, hz⟩ := ih v (fun i ↦ hint i.succ) (fun i ↦ hrow i.succ) hend
    have h : |z 0 + (1/2 : ℚ) * v 0| < 1 := hrow 0
    obtain ⟨hl, hu⟩ := abs_lt.mp h
    obtain ⟨hbl, hbu⟩ := abs_le.mp hb
    obtain ⟨htl, htu⟩ := abs_lt.mp ht
    obtain ⟨a, ha⟩ : ∃ a : ℤ, z 0 = (a : ℚ) := hint 0
    have hla : (-2 : ℚ) < a := by linarith
    have hua : (a : ℚ) < 2 := by linarith
    have hlai : (-2 : ℤ) < a := by exact_mod_cast hla
    have huai : a < (2 : ℤ) := by exact_mod_cast hua
    rw [Fin.sum_univ_succ]
    change |z 0| ≤ 1 ∧ |z 0 + ∑ i, v i| < 1 ∧ (0 < z 0 → 0 < z 0 + ∑ i, v i) ∧
      (z 0 < 0 → z 0 + ∑ i, v i < 0) ∧ (z 0 + ∑ i, v i = 0 → z = 0)
    interval_cases a
    · have ha' : z 0 = -1 := by simpa using ha
      have hb' : 0 < v 0 := by linarith
      have hs := hp hb'
      rw [ha']
      refine ⟨by norm_num, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
      · intro hpos; linarith
      · intro _; linarith
      · intro heq; exfalso; linarith
    · have ha' : z 0 = 0 := by simpa using ha
      rw [ha', zero_add]
      refine ⟨by norm_num, ht, (fun h ↦ (lt_irrefl _ h).elim), (fun h ↦ (lt_irrefl _ h).elim), ?_⟩
      intro heq
      have hv := hz heq
      funext i
      exact Fin.cases ha' (fun j ↦ congrFun hv j) i
    · have ha' : z 0 = 1 := by simpa using ha
      have hb' : v 0 < 0 := by linarith
      have hs := hm hb'
      rw [ha']
      refine ⟨by norm_num, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_, ?_, ?_⟩
      · intro _; linarith
      · intro hneg; linarith
      · intro heq; exfalso; linarith

/-- Strict cube constraints on the odd cyclic filter imply a strict scalar
constraint on the sum, with a trivial fiber over zero. -/
theorem oddCyc_filter (k : ℕ) (z : Fin (2*k+1) → ℚ)
    (hint : ∀ i : Fin (2*k), ∃ a : ℤ, z i.castSucc = (a : ℚ))
    (hsmall : ∀ i, |(oddCyc k *ᵥ z) i| < 1) :
    |∑ i, z i| < 1 ∧ ((∑ i, z i) = 0 → z = 0) := by
  have hrow (i : Fin (2*k)) : |z i.castSucc + (1/2 : ℚ) * z i.succ| < 1 := by
    simpa only [oddCyc_mulVec, rotate_castSucc] using hsmall i.castSucc
  have hwrap : |z (Fin.last (2*k)) + (1/2 : ℚ) * z 0| < 1 := by
    simpa only [oddCyc_mulVec, finRotate_last] using hsmall (Fin.last (2*k))
  obtain ⟨hl, hu⟩ := abs_lt.mp hwrap
  obtain ⟨hp, hm⟩ := even_path_sign k z hint hrow
  have hend : |z (Fin.last (2*k))| < 1 := by
    apply abs_lt.mpr
    rcases lt_trichotomy (z 0) 0 with h | h | h
    · have := hm h
      constructor <;> linarith
    · constructor <;> linarith
    · have := hp h
      constructor <;> linarith
  obtain ⟨_, hs, _, _, hz⟩ := path_sum (2*k) z hint hrow hend
  exact ⟨hs, hz⟩

/-- In a successor column, the two possible rows are explicit, with no wrap-around. -/
private theorem oddCyc_col_succ (k : ℕ) (i : Fin (2*k+1)) (j : Fin (2*k)) :
    oddCyc k i j.succ = (if i = j.succ then 1 else 0) +
      (if i = j.castSucc then (1/2 : ℚ) else 0) := by
  have h : finRotate (2*k+1) i = j.succ ↔ i = j.castSucc := by
    rw [← rotate_castSucc j]
    exact (finRotate _).injective.eq_iff
  simp only [oddCyc, Matrix.of_apply, h]

private theorem oddCyc_col_zero (k : ℕ) (i : Fin (2*k+1)) :
    oddCyc k i 0 = (if i = 0 then 1 else 0) +
      (if i = Fin.last (2*k) then (1/2 : ℚ) else 0) := by
  have h : finRotate (2*k+1) i = 0 ↔ i = Fin.last (2*k) := by
    rw [← finRotate_last (n := 2*k)]
    exact (finRotate _).injective.eq_iff
  simp only [oddCyc, Matrix.of_apply, h]

private theorem oddCyc_top_minor (k : ℕ) :
    ((oddCyc k).submatrix Fin.succ Fin.succ).det = 1 := by
  let A := (oddCyc k).submatrix Fin.succ Fin.succ
  have hU : A.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    have h₁ : i.succ ≠ j.succ := (Fin.succ_injective _).ne hji.ne'
    have h₂ : i.succ ≠ j.castSucc := (Fin.castSucc_lt_succ_iff.mpr hji.le).ne'
    simp only [A, Matrix.submatrix_apply, oddCyc_col_succ, if_neg h₁, if_neg h₂, add_zero]
  have hd (i : Fin (2*k)) : A i i = 1 := by
    have h : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ_iff.mpr le_rfl).ne'
    simp only [A, Matrix.submatrix_apply, oddCyc_col_succ, if_true, if_neg h, add_zero]
  calc A.det = ∏ i, A i i := Matrix.det_of_isUpperTriangular hU
       _ = 1 := by simp [hd]

private theorem oddCyc_bottom_minor (k : ℕ) :
    ((oddCyc k).submatrix Fin.castSucc Fin.succ).det = (1/2 : ℚ)^(2*k) := by
  let A := (oddCyc k).submatrix Fin.castSucc Fin.succ
  have hL : A.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have h₁ : i.castSucc ≠ j.succ := (Fin.castSucc_lt_succ_iff.mpr hij.le).ne
    have h₂ : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective _).ne hij.ne
    simp only [A, Matrix.submatrix_apply, oddCyc_col_succ, if_neg h₁, if_neg h₂, add_zero]
  have hd (i : Fin (2*k)) : A i i = 1/2 := by
    have h : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ_iff.mpr le_rfl).ne
    simp only [A, Matrix.submatrix_apply, oddCyc_col_succ, if_neg h, if_true, zero_add]
  calc A.det = ∏ i, A i i := Matrix.det_of_isLowerTriangular A hL
       _ = _ := by simp [hd]

/-- Laplace expansion in column zero gives two triangular minors. We distribute
before summing, so this argument also applies when the two rows coincide. -/
theorem oddCyc_det (k : ℕ) : (oddCyc k).det = 1 + (1/2 : ℚ)^(2*k+1) := by
  rw [Matrix.det_succ_column_zero]
  simp only [oddCyc_col_zero, mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.succAbove_zero,
    Fin.succAbove_last, oddCyc_top_minor, oddCyc_bottom_minor, Fin.val_zero, Fin.val_last,
    pow_zero, mul_one]
  rw [show (-1 : ℚ)^(2*k) = 1 by rw [pow_mul]; norm_num]
  ring

end Erdos1
