import Submission.Proof.MinorExtractPoor
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Complex.Module

/-! # A moving split wall, tested on the actual real plane
The linear change `(x,y) ↦ (x+iy,x-iy)` does not change the degree budget.
Take ONE nonzero real component, not a squared absolute value. Coefficients
here may be arbitrary complex numbers depending on the ordinary anchors. -/
namespace MinorExtract
open MixedMinor MvPolynomial Finset
open scoped Classical ComplexConjugate
noncomputable section

def split (z : ℂ) : Pt ℂ := (z,conj z)
private def lin : Fin 2 → Plane ℂ := ![X 0 + X 1*C Complex.I, X 0 - X 1*C Complex.I]

private theorem read_lin (x y : ℂ) (W : Plane ℂ) :
    atPt (x,y) (bind₁ lin W) = atPt (x+y*Complex.I,x-y*Complex.I) W := by
  change eval₂Hom (RingHom.id ℂ) ![x,y] (bind₁ lin W) = _
  rw [eval₂Hom_bind₁]; change eval₂Hom _ _ W = eval₂Hom (RingHom.id ℂ) ![x+y*Complex.I,x-y*Complex.I] W
  congr 2; funext j; fin_cases j <;> simp [lin]

private theorem lin_nonzero {W : Plane ℂ} (nw : W ≠ 0) : bind₁ lin W ≠ 0 := by
  intro h; apply nw; apply MvPolynomial.funext; intro z
  let x := (z 0 + z 1)/2; let y := (z 0-z 1)/(2*Complex.I)
  have f := read_lin x y W
  have yi : y*Complex.I = (z 0-z 1)/2 := by dsimp [y]; field_simp
  rw [h,map_zero,yi,show x+(z 0-z 1)/2=z 0 by dsimp [x]; ring,show x-(z 0-z 1)/2=z 1 by dsimp [x]; ring] at f
  have eq : ![z 0,z 1] = z := by funext i; fin_cases i <;> rfl
  simpa [atPt,eq] using f.symm

private theorem lin_degree (W : Plane ℂ) : (bind₁ lin W).totalDegree ≤ W.totalDegree := by
  have y := totalDegree_mul (X 1 : Plane ℂ) (C Complex.I)
  have hy : ((X 1 : Plane ℂ)*C Complex.I).totalDegree ≤ 1 := by simpa using y
  have deg (i : Fin 2) : (lin i).totalDegree ≤ 1 := by
    fin_cases i
    · exact (totalDegree_add ..).trans (max_le (by simp) hy)
    · exact (totalDegree_sub ..).trans (max_le (by simp) hy)
  conv_lhs => rw [W.as_sum,map_sum]
  apply totalDegree_finsetSum_le; intro m hm
  rw [bind₁_monomial]; apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]; apply (totalDegree_finsetProd ..).trans
  apply le_trans _ (le_totalDegree hm)
  exact sum_le_sum fun i _ => (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ (deg i)).trans_eq (Nat.mul_one _))

private def part (l : ℂ →ₗ[ℝ] ℝ) (p : Plane ℂ) : Plane ℝ := ∑ m ∈ p.support, monomial m (l (p.coeff m))
private theorem read_part (l : ℂ →ₗ[ℝ] ℝ) (p : Plane ℂ) (x y : ℝ) :
    atPt (x,y) (part l p) = l (atPt ((x:ℂ),(y:ℂ)) p) := by
  unfold part atPt; rw [map_sum,eval_eq',map_sum]
  apply sum_congr rfl; intro m _
  simp only [eval_monomial,Finsupp.prod_pow,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  have h : p.coeff m * ((x:ℂ)^m 0*(y:ℂ)^m 1) = (x^m 0*y^m 1) • p.coeff m := by simp [Complex.real_smul,mul_comm]
  rw [h,map_smul,smul_eq_mul,mul_comm]

/-- Turn an arbitrary split wall at this ordinary configuration into one real
Cartesian wall covering the same zero tests, with no increase of total degree. -/
theorem real_wall {W : Plane ℂ} (nw : W ≠ 0) : ∃ Q : Plane ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ W.totalDegree ∧
    ∀ z, atPt (split z) W = 0 → OnWall Q z := by
  let p := bind₁ lin W
  obtain ⟨m,hm⟩ := support_nonempty.mpr (lin_nonzero nw)
  have hcoef := mem_support_iff.mp hm
  have ex : ∃ l : ℂ →ₗ[ℝ] ℝ, l (p.coeff m) ≠ 0 := by
    by_cases h : (p.coeff m).re = 0
    · exact ⟨Complex.imLm,fun hh => hcoef (Complex.ext h hh)⟩
    · exact ⟨Complex.reLm,h⟩
  obtain ⟨l,hl⟩ := ex
  refine ⟨part l p,?_,?_,?_⟩
  · intro h; apply hl; have e := congrArg (coeff m) h
    simpa [part,coeff_sum,coeff_monomial,hcoef,show m ∈ p.support from hm] using e
  · exact (totalDegree_finsetSum_le fun m hm => (totalDegree_monomial_le ..).trans (le_totalDegree hm)).trans (lin_degree W)
  · intro z h; rw [OnWall,cart,read_part]
    have eq : (z.re:ℂ)-z.im*Complex.I = conj z := by apply Complex.ext <;> simp
    rw [show atPt ((z.re:ℂ),(z.im:ℂ)) p = atPt (split z) W by dsimp only [p]; rw [read_lin,Complex.re_add_im,eq]; rfl,h,map_zero]

/-- Any product-wall obstruction on actual split coordinates is available
against ordinary Cartesian peeling. -/
theorem split_free {I : Type*} {pos : I → ℂ} {A : Finset I} {d : ℕ} (free : ¬Carried pos d A)
    (W : Plane ℂ) (hd : W.totalDegree ≤ d) (hit : ∀ i ∈ A, atPt (split (pos i)) W = 0) : W = 0 := by
  by_contra nw; obtain ⟨Q,nq,dq,on⟩ := real_wall nw
  exact free ⟨Q,nq,dq.trans hd,fun i hi => on _ (hit i hi)⟩

end
end MinorExtract
