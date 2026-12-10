import Submission.PortDefs
import Submission.CyclicDet

/-! # Column sums and determinant under singleton-port composition -/

namespace Erdos1.Port

open scoped BigOperators Matrix
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ} [NeZero g]

private def copyDiag (g : ℕ) (R : Matrix ι ι ℚ) : Matrix (Fin g × ι) (Fin g × ι) ℚ :=
  fun a b => if a.1 = b.1 then R a.2 b.2 else 0

omit [NeZero g] in
private theorem copyDiag_det (R : Matrix ι ι ℚ) : (copyDiag g R).det = R.det ^ g := by
  let e := Equiv.prodComm ι (Fin g)
  have h : copyDiag g R = (blockDiagonal fun _ : Fin g => R).reindex e e := by rfl
  rw [h, det_reindex_self, det_blockDiagonal]
  simp

private def ports (g : ℕ) [NeZero g] (p : ι) (a : ℚ) : Matrix (Fin g × ι) (Fin g) ℚ :=
  fun i j => if i.2 = p ∧ finRotate g i.1 = j then a else 0

private def collect (g : ℕ) (ι : Type*) : Matrix (Fin g) (Fin g × ι) ℚ :=
  fun i j => if i = j.1 then 1 else 0

private def cyc (g : ℕ) (a : ℚ) : Matrix (Fin g) (Fin g) ℚ :=
  fun i j => if finRotate g i = j then a else 0

private theorem collect_ports (p : ι) (a : ℚ) :
    collect g ι * ports g p a = cyc g a := by
  ext i j
  simp only [mul_apply, Fintype.sum_prod_type, collect, ports, cyc, ite_mul, one_mul, zero_mul]
  classical
  simp only [finRotate_apply] at *
  by_cases h : i + 1 = j <;> simp [h, Finset.sum_ite_irrel]

omit [Fintype ι] in
private theorem ports_collect (p : ι) (a : ℚ) (i j : Fin g × ι) :
    (ports g p a * collect g ι) i j = if i.2 = p ∧ finRotate g i.1 = j.1 then a else 0 := by
  simp [mul_apply, ports, collect, mul_ite]

omit [DecidableEq ι] [NeZero g] in
private theorem collect_copyDiag {R : Matrix ι ι ℚ} {s : ℚ} (hR : ColSum R s) :
    collect g ι * copyDiag g R = s • collect g ι := by
  ext i j
  simp only [mul_apply, Fintype.sum_prod_type, collect, copyDiag, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp [hR]

theorem port_colSum {R : Matrix ι ι ℚ} {p : ι} {s c : ℚ} (hR : ColSum R s) :
    ColSum (portMatrix (g := g) R p c) (s + c) := by
  intro j
  simp only [portMatrix, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, hR, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have he (x : Fin g) : x + 1 = j.1 ↔ x = (finRotate g).symm j.1 := by
    simpa only [finRotate_apply] using ((finRotate g).eq_symm_apply (x := j.1) (y := x)).symm
  simp only [he, and_comm (a := _ = p)]
  simp [ite_and, Finset.sum_ite_irrel]

theorem port_det {R : Matrix ι ι ℚ} {p : ι} {c s : ℚ} (_hdet : R.det ≠ 0)
    (hR : ColSum R s) (hs : s ≠ 0) (hg : Odd g) :
    (portMatrix (g := g) R p c).det = R.det ^ g * (1 + (c / s) ^ g) := by
  have hfac : portMatrix (g := g) R p c = (1 + ports g p (c / s) * collect g ι) * copyDiag g R := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, collect_copyDiag hR,
      Matrix.mul_smul]
    ext i j
    simp only [portMatrix, copyDiag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ports_collect, finRotate_apply]
    split_ifs <;> simp_all <;> field_simp
  have hcyc : (1 + cyc g (c / s)).det = 1 + (c / s)^g := by
    apply Eq.trans _ (Erdos1Port.cycleDet hg (c/s))
    rfl
  rw [hfac, det_mul, det_one_add_mul_comm, collect_ports, hcyc, copyDiag_det, mul_comm]

end Erdos1.Port
