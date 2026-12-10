import Submission.PumpDefs
/-! The exact determinant and column sums of the pivot extension. -/
namespace Pivot
open Equiv Finset Matrix
open scoped Kronecker

private theorem rotate_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : finRotate m i ≠ i := by
  apply Equiv.Perm.mem_support.mp
  rw [support_finRotate_of_le hm]
  exact mem_univ _

private theorem perm_rotate_dichotomy {m : ℕ} (hm : 2 ≤ m) (σ : Equiv.Perm (Fin m))
    (h : ∀ i, σ i = i ∨ σ i = finRotate m i) : σ = 1 ∨ σ = finRotate m := by
  by_cases he : σ = 1
  · exact Or.inl he
  right
  have hx : ∃ i, σ i ≠ i := by
    by_contra! hn
    exact he (Equiv.ext hn)
  obtain ⟨x, hx⟩ := hx
  have hx' := (h x).resolve_left hx
  have prop (i : Fin m) (hi : σ i = finRotate m i) :
      σ (finRotate m i) = finRotate m (finRotate m i) := by
    apply (h (finRotate m i)).resolve_left
    intro e
    exact rotate_ne_self hm i (σ.injective (e.trans hi.symm))
  have grow (n : ℕ) : σ ((finRotate m ^ n) x) = finRotate m ((finRotate m ^ n) x) := by
    induction n with
    | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using hx'
    | succ n ih => simpa only [pow_succ', Equiv.Perm.mul_apply] using prop _ ih
  apply Equiv.ext
  intro y
  obtain ⟨n, rfl⟩ := ((isCycle_finRotate_of_le hm).sameCycle (rotate_ne_self hm x)
    (rotate_ne_self hm y)).exists_nat_pow_eq
  exact grow n

private theorem rot_det {m : ℕ} (hm : 2 ≤ m) (ho : Odd m) (c : ℚ) :
    ((1 : Matrix (Fin m) (Fin m) ℚ) + Matrix.of (fun i j => if i = finRotate m j then c else 0)).det =
      1 + c ^ m := by
  classical
  let R := finRotate m
  have hR (i : Fin m) : R i ≠ i := rotate_ne_self hm i
  have hR1 : (1 : Equiv.Perm (Fin m)) ≠ R := by
    intro hh
    let i : Fin m := ⟨0, by omega⟩
    exact hR i (by rw [←hh]; rfl)
  have hev : Even (m - 1) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨k, by omega⟩
  have hsR : Equiv.Perm.sign R = 1 := by rw [show R = finRotate m from rfl, sign_finRotate, hev.neg_one_pow]
  let M : Matrix (Fin m) (Fin m) ℚ := 1 + Matrix.of (fun i j => if i = R j then c else 0)
  change M.det = _
  let f := fun σ : Equiv.Perm (Fin m) => ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, M (σ i) i
  have h0 (σ : Equiv.Perm (Fin m)) (hσ : σ ∉ ({1,R} : Finset (Equiv.Perm (Fin m)))) : f σ = 0 := by
    by_contra hnot
    have hp : (∏ i, M (σ i) i) ≠ 0 := right_ne_zero_of_mul hnot
    have hx (i : Fin m) : σ i = i ∨ σ i = R i := by
      have hn := Finset.prod_ne_zero_iff.mp hp i (mem_univ _)
      by_contra! hh
      exact hn (by simp only [M, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, if_neg hh.1, if_neg hh.2, add_zero])
    exact hσ (by simpa only [mem_insert, mem_singleton] using perm_rotate_dichotomy hm σ hx)
  have h1 (i : Fin m) : M i i = 1 := by simp only [M, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply_eq, if_neg (hR i).symm, add_zero]
  have h2 (i : Fin m) : M (R i) i = c := by simp only [M, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, if_neg (hR i), if_true, zero_add]
  calc
    M.det = ∑ σ, f σ := Matrix.det_apply' _
    _ = ∑ σ ∈ ({1,R} : Finset _), f σ := (Finset.sum_subset (Finset.subset_univ _) (fun σ _ => h0 σ)).symm
    _ = 1 + c ^ m := by rw [Finset.sum_pair hR1]; simp only [f, Equiv.Perm.one_apply, h1, prod_const_one, map_one, Units.val_one, Int.cast_one, one_mul, hsR, h2, Finset.prod_const, card_univ, Fintype.card_fin]

theorem pump_colSum {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℚ}
    (m : ℕ) (A : Matrix ι ι ℚ) (g : ι) (hA : ∀ j, ∑ i, A i j = s) :
    ∀ j, ∑ i, pump m A g i j = s + 1 / 2 := by
  rintro ⟨j,b⟩
  simp only [Fintype.sum_prod_type, pump, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel]
  simp [hA]

theorem det_pump {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℚ} (hs : s ≠ 0)
    (m : ℕ) (hm : 2 ≤ m) (ho : Odd m) (A : Matrix ι ι ℚ) (g : ι)
    (hA : ∀ j, ∑ i, A i j = s) :
    (pump m A g).det = A.det ^ m * (1 + (1 / (2 * s)) ^ m) := by
  let c : ℚ := 1 / (2 * s)
  have hcs : c*s = 1/2 := by dsimp [c]; field_simp
  let B : Matrix (Fin m × ι) (Fin m × ι) ℚ := (1 : Matrix (Fin m) (Fin m) ℚ) ⊗ₖ A
  let X : Matrix (Fin m × ι) (Fin m) ℚ := Matrix.of (fun i p => if i.1 = finRotate m p ∧ i.2 = g then c else 0)
  let Y : Matrix (Fin m) (Fin m × ι) ℚ := Matrix.of (fun p i => if p = i.1 then 1 else 0)
  have hB (j p : Fin m) (a b : ι) : B (j,a) (p,b) = if j = p then A a b else 0 := by
    simp only [B, Matrix.kronecker_apply, Matrix.one_apply]; split <;> simp
  have hYB (p j : Fin m) (b : ι) : (Y*B) p (j,b) = if p = j then s else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, Y, hB, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, hA]; simp
  have hYX : Y*X = Matrix.of (fun i j => if i = finRotate m j then c else 0) := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, Y, X, ite_mul, one_mul, zero_mul,
      ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]; simp
  have hXYB (i j : Fin m) (a b : ι) : (X * (Y*B)) (i,a) (j,b) = if i = finRotate m j ∧ a = g then 1/2 else 0 := by
    rw [Matrix.mul_apply]
    simp only [hYB, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true, X, Matrix.of_apply]
    split <;> simp [hcs, *]
  have fact : pump m A g = (1+X*Y)*B := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [pump, Matrix.add_apply, hB, hXYB]
  rw [fact, Matrix.det_mul, Matrix.det_one_add_mul_comm, hYX, rot_det hm ho, mul_comm]
  simp only [B, Matrix.det_kronecker, Matrix.det_one, one_pow, Fintype.card_fin, one_mul, c]

end Pivot
