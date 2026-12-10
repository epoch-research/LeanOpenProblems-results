import Submission.Proof.HamPartitionPool
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! # A real line chart and a certificate for unit-circle wall hits

The chart omits just the left pole. All its denominators are strictly positive.
`numerator_eval` is an identity for the actual product wall (or any other
bivariate polynomial), not a generic intersection hypothesis.
-/
namespace MesoPack
noncomputable section
open Finset Polynomial HamPartition
open scoped Classical

abbrev PlanePoly := MvPolynomial (Fin 2) ℝ

def coord (z : ℂ) : V 2 := ![z.re,z.im]

def chart (p : ℂ) (t : ℝ) : ℂ :=
  ⟨p.re + (1-t^2)/(1+t^2),p.im + 2*t/(1+t^2)⟩

def pole (p : ℂ) : ℂ := ⟨p.re-1,p.im⟩

def param (p z : ℂ) : ℝ := (z.im-p.im)/(1+(z.re-p.re))

theorem dist_one_iff (z p : ℂ) : dist z p = 1 ↔ (z.re-p.re)^2+(z.im-p.im)^2 = 1 := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (zero_le_one' ℝ),Complex.sq_norm,
      Complex.normSq_apply,Complex.sub_re,Complex.sub_im]; ring_nf

theorem chart_dist (p : ℂ) (t : ℝ) : dist (chart p t) p = 1 := by
  rw [dist_one_iff]; dsimp [chart]; field_simp; ring

theorem chart_param {p z : ℂ} (hz : dist z p = 1) (hn : z ≠ pole p) : chart p (param p z) = z := by
  let x := z.re-p.re
  let y := z.im-p.im
  have h : x^2+y^2=1 := (dist_one_iff ..).mp hz
  have hx : 1+x ≠ 0 := by
    intro e; have hy : y=0 := by nlinarith [sq_nonneg y,sq_nonneg (x+1)]
    apply hn; apply Complex.ext <;> dsimp [pole] <;> dsimp [x,y] at e hy <;> linarith
  let t := y/(1+x)
  have hd : 1+t^2=2/(1+x) := by dsimp [t]; field_simp; nlinarith only [h]
  have h1 : (1-t^2)/(1+t^2)=x := by
    rw [show 1-t^2=2-(1+t^2) by ring,hd]; field_simp; ring
  have h2 : 2*t/(1+t^2)=y := by rw [hd]; dsimp [t]; field_simp
  apply Complex.ext
  · change p.re + (1-t^2)/(1+t^2) = z.re; rw [h1]; dsimp [x]; ring
  · change p.im + 2*t/(1+t^2) = z.im; rw [h2]; dsimp [y]; ring

/-- Denominator, and the two translated coordinate numerators. -/
def den : ℝ[X] := 1 + X^2
def nx (p : ℂ) : ℝ[X] := C p.re * den + (1-X^2)
def ny (p : ℂ) : ℝ[X] := C p.im * den + C 2 * X

theorem den_deg : den.natDegree ≤ 2 := natDegree_add_le_of_degree_le (by simp) (by simp)

theorem nx_deg (p : ℂ) : (nx p).natDegree ≤ 2 := natDegree_add_le_of_degree_le
  ((natDegree_C_mul_le ..).trans den_deg) ((natDegree_sub_le ..).trans (max_le (by simp) (by simp)))

theorem ny_deg (p : ℂ) : (ny p).natDegree ≤ 2 := natDegree_add_le_of_degree_le
  ((natDegree_C_mul_le ..).trans den_deg) ((natDegree_C_mul_le ..).trans (by simp))

/-- Clear **one total degree** of denominators, not a separate full degree
for each monomial exponent. -/
def numerator (p : ℂ) (W : PlanePoly) : ℝ[X] :=
  ∑ s ∈ W.support, C (W.coeff s) * nx p ^ s 0 * ny p ^ s 1 * den ^ (W.totalDegree - (s 0+s 1))

private theorem exps {W : PlanePoly} {s : Fin 2 →₀ ℕ} (hs : s ∈ W.support) : s 0+s 1 ≤ W.totalDegree := by
  simpa only [Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl),Fin.sum_univ_two] using MvPolynomial.le_totalDegree hs

theorem numerator_degree (p : ℂ) (W : PlanePoly) : (numerator p W).natDegree ≤ 2*W.totalDegree := by
  apply natDegree_sum_le_of_forall_le
  intro s hs
  have powD (Q : ℝ[X]) (hn : Q.natDegree ≤ 2) (k : ℕ) : (Q^k).natDegree ≤ k*2 :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ hn)
  have a := (natDegree_C_mul_le (W.coeff s) _).trans (powD _ (nx_deg p) (s 0))
  have b := natDegree_mul_le.trans (Nat.add_le_add a (powD _ (ny_deg p) (s 1)))
  apply natDegree_mul_le.trans ((Nat.add_le_add b (powD _ den_deg _)).trans ?_)
  have := exps hs; omega

theorem numerator_eval (p : ℂ) (W : PlanePoly) (t : ℝ) :
    (numerator p W).eval t = (1+t^2)^W.totalDegree * MvPolynomial.eval (coord (chart p t)) W := by
  let d := 1+t^2
  let z := chart p t
  have hd : d ≠ 0 := by dsimp [d]; positivity
  have e0 : (nx p).eval t = z.re*d := by simp [nx,den,z,chart,d]; field_simp
  have e1 : (ny p).eval t = z.im*d := by simp [ny,den,z,chart,d]; field_simp
  rw [numerator,eval_finsetSum,MvPolynomial.eval_eq',mul_sum]
  apply sum_congr rfl; intro s hs
  simp only [eval_mul,eval_pow,eval_C,e0,e1,Fin.prod_univ_two,coord,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,den,eval_add,eval_one,eval_X]
  change _ = d^W.totalDegree * (W.coeff s * (z.re^s 0 * z.im^s 1))
  change _ * d ^ (W.totalDegree - (s 0+s 1)) = _
  rw [mul_pow,mul_pow,show d^W.totalDegree = d^(s 0)*d^(s 1)*d^(W.totalDegree-(s 0+s 1)) by
    rw [← pow_add,← pow_add,Nat.add_sub_of_le (exps hs)]]; ring

theorem numerator_root_iff (p : ℂ) (W : PlanePoly) (t : ℝ) :
    (numerator p W).IsRoot t ↔ MvPolynomial.eval (coord (chart p t)) W = 0 := by
  rw [IsRoot.def,numerator_eval]; simp [show 1+t^2 ≠ 0 by positivity]

/-- Every nonzero restriction has at most `2D` chart hits, plus the one pole. -/
theorem circle_hits {p : ℂ} {W : PlanePoly} (hn : numerator p W ≠ 0) (S : Finset ℂ)
    (hs : ∀ z ∈ S, dist z p = 1 ∧ MvPolynomial.eval (coord z) W = 0) : S.card ≤ 2*W.totalDegree+1 := by
  let R := (numerator p W).roots.toFinset
  have hR : R.card ≤ 2*W.totalDegree := (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (numerator_degree ..))
  have sub : S ⊆ insert (pole p) (R.image (chart p)) := by
    intro z hz; by_cases h : z = pole p
    · simp [h]
    · obtain ⟨hi,he⟩ := hs z hz
      have ht := chart_param hi h
      apply mem_insert_of_mem; apply mem_image.mpr ⟨param p z,?_,ht⟩
      exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((numerator_root_iff ..).mpr (by rw [ht]; exact he)))
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans hR) 1))

end
end MesoPack
