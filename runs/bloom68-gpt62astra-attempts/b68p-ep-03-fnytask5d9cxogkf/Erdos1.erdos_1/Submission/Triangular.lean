import Submission.Packing

/-! Upper-trapezoidal reduction by integral row operations. -/

namespace DSS

open Matrix

/-- Coefficients of a determinant-one block sending `(x,y)` to `(*,0)`. -/
private lemma bezoutBlock (x y : ℤ) :
    ∃ a b c d : ℤ, a * d - b * c = 1 ∧ c * x + d * y = 0 := by
  by_cases hy : y = 0
  · exact ⟨1, 0, 0, 1, by decide, by simp [hy]⟩
  obtain ⟨g, u, v, _, hcop, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_right x hy)
  obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  exact ⟨a, b, -v, u, by simpa using hab, by ring⟩

section RowOperation

variable {ι κ ν : Type*} [DecidableEq ι]

/-- Apply a two-by-two block to rows `p,q`, leaving the other rows alone. -/
private def mixRows (p q : ι) (a b c d : ℤ) (M : Matrix ι κ ℤ) : Matrix ι κ ℤ :=
  of fun i j => if i = p then a * M p j + b * M q j
    else if i = q then c * M p j + d * M q j else M i j

private lemma mixRows_mul [Fintype κ] (p q : ι) (a b c d : ℤ)
    (M : Matrix ι κ ℤ) (A : Matrix κ ν ℤ) :
    mixRows p q a b c d M * A = mixRows p q a b c d (M * A) := by
  ext i j
  simp only [mixRows, of_apply, mul_apply, ite_mul, Finset.sum_ite_irrel, add_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- The inverse block is `[d,-b; -c,a]`; in particular there is no division
in the inverse row operation. -/
private def rowUnit [Fintype ι] {p q : ι} (hpq : p ≠ q) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) : (Matrix ι ι ℤ)ˣ :=
  Units.mkOfMulEqOne (mixRows p q a b c d 1) (mixRows p q d (-b) (-c) a 1) (by
    rw [mixRows_mul, Matrix.one_mul]
    ext i j
    by_cases hip : i = p
    · subst i
      simp only [mixRows, of_apply, if_true, if_neg hpq.symm]
      linear_combination (1 : Matrix ι ι ℤ) p j * hdet
    by_cases hiq : i = q
    · subst i
      simp only [mixRows, of_apply, if_true, if_neg hpq.symm]
      linear_combination (1 : Matrix ι ι ℤ) q j * hdet
    · simp [mixRows, hip, hiq])

private lemma rowUnit_mul [Fintype ι] {p q : ι} (hpq : p ≠ q) {a b c d : ℤ}
    (hdet : a * d - b * c = 1) (A : Matrix ι κ ℤ) :
    (rowUnit hpq hdet).val * A = mixRows p q a b c d A := by
  change mixRows p q a b c d 1 * A = _
  rw [mixRows_mul, Matrix.one_mul]

end RowOperation

/-- The subdiagonal entries in columns strictly before `k` have been cleared. -/
private def clearBefore {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (k : ℕ) : Prop :=
  ∀ i j, j.val < k → j.val < i.val → A i j = 0

/-- Sweep one column. The pivot row and each target row are already zero in
all previous columns, so mixing them preserves `clearBefore`. -/
private lemma clearColumn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (j : Fin n)
    (hA : clearBefore A j.val) :
    ∃ E : (Matrix (Fin m) (Fin m) ℤ)ˣ, clearBefore (E.val * A) (j.val + 1) := by
  have sweep (s : Finset (Fin m)) (hs : ∀ i ∈ s, j.val < i.val) :
      ∃ E : (Matrix (Fin m) (Fin m) ℤ)ˣ,
        clearBefore (E.val * A) j.val ∧ ∀ i ∈ s, (E.val * A) i j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simpa using hA, by simp⟩
    | @insert i s hi ih =>
      have hji := hs i (Finset.mem_insert_self _ _)
      let p : Fin m := ⟨j.val, hji.trans i.isLt⟩
      have hpi : p < i := hji
      obtain ⟨E, hprev, hzeros⟩ := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
      let B := E.val * A
      obtain ⟨a, b, c, d, hdet, hzero⟩ := bezoutBlock (B p j) (B i j)
      let F := rowUnit hpi.ne hdet
      have hmul : (F * E).val * A = mixRows p i a b c d B := by
        rw [Units.val_mul, Matrix.mul_assoc, rowUnit_mul]
      refine ⟨F * E, ?_⟩
      rw [hmul]
      constructor
      · intro r l hlj hlr
        have hp : B p l = 0 := hprev p l hlj hlj
        have hi' : B i l = 0 := hprev i l hlj (hlj.trans hji)
        have hr : B r l = 0 := hprev r l hlj hlr
        simp [mixRows, hp, hi', hr]
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · simpa [mixRows, hpi.ne'] using hzero
        · have hrp : p < r := hs r (Finset.mem_insert_of_mem hr)
          have hri : r ≠ i := fun e => hi (e ▸ hr)
          simpa [mixRows, hrp.ne', hri] using hzeros r hr
  obtain ⟨E, hprev, hzeros⟩ := sweep (Finset.univ.filter fun i => j.val < i.val)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  refine ⟨E, fun i l hl hli => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with h | h
  · exact hprev i l h hli
  · have : l = j := Fin.ext h
    subst l
    exact hzeros i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩)

/-- Every rectangular integer matrix can be made upper trapezoidal by a
unimodular transformation on the left alone. -/
theorem triangularize {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    ∃ U : (Matrix (Fin m) (Fin m) ℤ)ˣ,
      ∀ i j, j.val < i.val → (U.val * A) i j = 0 := by
  have advance (k : ℕ) (hk : k ≤ n) :
      ∃ U : (Matrix (Fin m) (Fin m) ℤ)ˣ, clearBefore (U.val * A) k := by
    induction k with
    | zero => exact ⟨1, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨U, hU⟩ := ih (by omega)
      obtain ⟨E, hE⟩ := clearColumn (U.val * A) ⟨k, by omega⟩ hU
      exact ⟨E * U, by simpa only [Units.val_mul, Matrix.mul_assoc] using hE⟩
  obtain ⟨U, hU⟩ := advance n le_rfl
  exact ⟨U, fun i j => hU i j j.isLt⟩

/-- The product of the denominators clears any finite family of rationals. -/
private lemma clearDenominators {ι : Type*} [Fintype ι] (f : ι → ℚ) :
    ∃ (h : ℕ) (z : ι → ℤ), 0 < h ∧ ∀ i, (z i : ℚ) = (h : ℚ) * f i := by
  let h := ∏ i, (f i).den
  have hd (i : ι) : (f i).den ∣ h :=
    Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  choose k hk using hd
  refine ⟨h, fun i => (k i : ℤ) * (f i).num, Finset.prod_pos (fun i _ => (f i).den_pos), ?_⟩
  intro i
  rw [hk i, Nat.cast_mul, mul_comm ((f i).den : ℚ), mul_assoc, Rat.den_mul_eq_num,
    Int.cast_mul, Int.cast_natCast]

/-- Clear denominators in the first `n` columns of a pack and reduce them to
upper-trapezoidal form by a unimodular left transform. -/
theorem triangular_frame {n : ℕ} (P : Pack (Fin (n + 1))) (hp : P.p = Fin.last n) :
    ∃ (h : ℕ) (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
      (H : Matrix (Fin (n + 1)) (Fin n) ℤ),
      0 < h ∧ U * V = 1 ∧ V * U = 1 ∧
      (∀ i j, (((V * H) i j : ℤ) : ℚ) = (h : ℚ) * P.M i j.castSucc) ∧
      (∀ i j, j.val < i.val → H i j = 0) := by
  obtain ⟨h, z, hh, hz⟩ := clearDenominators
    (fun ij : Fin (n + 1) × Fin n => P.M ij.1 (P.p.succAbove ij.2))
  simp only [hp, Fin.succAbove_last] at hz
  let A : Matrix (Fin (n + 1)) (Fin n) ℤ := of fun i j => z (i, j)
  obtain ⟨W, hW⟩ := triangularize A
  refine ⟨h, W.val, W⁻¹.val, W.val * A, hh, W.mul_inv, W.inv_mul, ?_, hW⟩
  intro i j
  rw [← Matrix.mul_assoc, W.inv_mul, Matrix.one_mul]
  exact hz (i, j)

end DSS
