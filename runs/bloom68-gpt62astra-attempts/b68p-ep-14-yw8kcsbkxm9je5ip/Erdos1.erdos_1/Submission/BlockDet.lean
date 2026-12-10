import Submission.Defs

namespace E1Construction

open scoped BigOperators Matrix

variable {b : ℕ} [NeZero b]

/-- A permutation supported on the diagonal and the successor diagonal must use
one of those diagonals everywhere. -/
private theorem diag_or_successor [Nontrivial (ZMod b)] (p : Equiv.Perm (ZMod b))
    (h : ∀ i, p i = i ∨ p i = i + 1) : p = 1 ∨ p = Equiv.addRight 1 := by
  by_cases hid : ∀ i, p i = i
  · exact Or.inl (Equiv.ext hid)
  right
  obtain ⟨k, hk⟩ := not_forall.mp hid
  have hstep (i : ZMod b) (hi : p i = i + 1) : p (i + 1) = i + 1 + 1 := by
    apply (h (i + 1)).resolve_left
    intro hfix
    have he := p.injective (hi.trans hfix.symm)
    simp at he
  have hall (n : ℕ) : p (k + n) = (k + n) + 1 := by
    induction n with
    | zero => simpa using (h k).resolve_left hk
    | succ n ih => simpa only [Nat.cast_succ, ← add_assoc] using hstep (k + n) ih
  apply Equiv.ext
  intro i
  change p i = i + 1
  simpa [ZMod.natCast_zmod_val] using hall (i - k).val

/-- The shift of an odd cycle is even: it is the square of a translation. -/
private theorem sign_successor (hb : Odd b) :
    Equiv.Perm.sign (Equiv.addRight (1 : ZMod b)) = 1 := by
  obtain ⟨k, hk⟩ := hb
  have hz : (2 : ZMod b) * k + 1 = 0 := by
    simpa using (congrArg (fun n : ℕ => (n : ZMod b)) hk).symm
  let u := Equiv.addRight ((k : ZMod b) + 1)
  have h : Equiv.addRight (1 : ZMod b) = u * u := by
    apply Equiv.ext
    intro x
    change x + 1 = (x + ((k : ZMod b) + 1)) + ((k : ZMod b) + 1)
    linear_combination -hz
  rw [h, map_mul, Int.units_mul_self]

private def weightedShift (t : ℝ) : Matrix (ZMod b) (ZMod b) ℝ :=
  fun i j => if i = j + 1 then t else 0

private theorem det_one_add_shift (hb : Odd b) (t : ℝ) :
    (1 + weightedShift (b := b) t).det = 1 + t ^ b := by
  classical
  by_cases hb₁ : b = 1
  · subst b
    rw [Matrix.det_eq_elem_of_subsingleton _ 0]
    simp [weightedShift, Subsingleton.elim (0 : ZMod 1) 1]
  let : Nontrivial (ZMod b) := ZMod.nontrivial_iff.mpr hb₁
  let τ := Equiv.addRight (1 : ZMod b)
  have hτ (i : ZMod b) : τ i = i + 1 := rfl
  have hne : (1 : Equiv.Perm (ZMod b)) ≠ τ := by
    intro he
    have h : (0 : ZMod b) = 0 + 1 := congrArg (fun p : Equiv.Perm (ZMod b) => p 0) he
    simp at h
  have hsign : Equiv.Perm.sign τ = 1 := sign_successor hb
  rw [Matrix.det_apply', Finset.sum_eq_add_of_mem 1 τ (Finset.mem_univ _) (Finset.mem_univ _) hne]
  · simp [weightedShift, hτ, hsign, ZMod.card]
  · rintro p _ ⟨h₁, h₂⟩
    have hbad : ¬ (∀ i, p i = i ∨ p i = i + 1) := fun h =>
      (diag_or_successor p h).elim h₁ h₂
    push Not at hbad
    obtain ⟨i, hi, hi'⟩ := hbad
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [weightedShift, hi, hi']

/-- The coupling factors into the repeated diagonal block and an update whose
compressed matrix is the weighted shift on block indices. -/
theorem coupled_det {J : Type*} [Fintype J] [DecidableEq J] {b : ℕ} [NeZero b]
    (hb : Odd b) (G : Matrix J J ℤ) (r : J) (s : ℤ) (hs : 0 < s)
    (hm : ∀ j, ∑ i, G i j = s) :
    ((coupled (b := b) G r).det : ℝ) = (G.det : ℝ)^b * (1 + (1 / (s : ℝ))^b) := by
  classical
  let R := Int.castRingHom ℝ
  let A := R.mapMatrix G
  let D : Matrix (ZMod b × J) (ZMod b × J) ℝ :=
    fun p q => if p.1 = q.1 then A p.2 q.2 else 0
  let U : Matrix (ZMod b × J) (ZMod b) ℝ := fun p k => if p = (k, r) then 1 else 0
  let V : Matrix (ZMod b) (ZMod b × J) ℝ :=
    fun k p => if k = p.1 + 1 then 1 / (s : ℝ) else 0
  have hD : D.det = (G.det : ℝ)^b := by
    let e := Equiv.prodComm (ZMod b) J
    have h : D = (Matrix.blockDiagonal (fun _ : ZMod b => A)).submatrix e e := rfl
    rw [h, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
      Finset.card_univ, ZMod.card]
    exact congrArg (· ^ b) (R.map_det G).symm
  have hA (j : J) : ∑ i, A i j = (s : ℝ) := by
    change ∑ i, (G i j : ℝ) = _
    exact_mod_cast hm j
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hVD (i : ZMod b) (q : ZMod b × J) :
      (V * D) i q = if i = q.1 + 1 then 1 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q.1]
    · change (∑ j, (if i = q.1 + 1 then 1 / (s : ℝ) else 0) *
          (if q.1 = q.1 then A j q.2 else 0)) = _
      simp only [if_true, ← Finset.mul_sum, hA]
      split <;> simp [hs']
    · intro k _ hk
      apply Finset.sum_eq_zero
      intro j _
      simp [D, hk]
    · simp
  have hfac : R.mapMatrix (coupled (b := b) G r) = (1 + U * V) * D := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    ext ⟨i, a⟩ ⟨k, c⟩
    rw [Matrix.add_apply, Matrix.mul_apply]
    have hshift : (k = i - 1) ↔ i = k + 1 := eq_sub_iff_add_eq.trans eq_comm
    simp only [hVD, U, Prod.mk.injEq]
    change (((if i = k then G a c else 0) + (if a = r ∧ k = i - 1 then 1 else 0) : ℤ) : ℝ) =
      (if i = k then (G a c : ℝ) else 0) + _
    simp only [hshift]
    by_cases har : a = r <;> by_cases hik : i = k <;> simp [har, hik]
  have hVU : V * U = weightedShift (b := b) (1 / (s : ℝ)) := by
    ext i k
    rw [Matrix.mul_apply]
    simp [V, U, mul_ite, weightedShift]
  calc
    ((coupled (b := b) G r).det : ℝ) = (R.mapMatrix (coupled (b := b) G r)).det := R.map_det _
    _ = _ := by
      rw [hfac, Matrix.det_mul, Matrix.det_one_add_mul_comm, hVU, det_one_add_shift hb, hD, mul_comm]

end E1Construction
