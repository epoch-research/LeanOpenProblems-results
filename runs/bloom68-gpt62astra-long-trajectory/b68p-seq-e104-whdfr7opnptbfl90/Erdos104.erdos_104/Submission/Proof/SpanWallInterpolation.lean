import Submission.Proof.SpanWallBasis
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Sqrt

/-!
# Simple-zero interpolation at actual moving affine points

Coefficients are functions on the same field as the points. A rectangular box of
monomials already provides enough independent slots. The target of row `i` has
its *own* pole divisor: the maximum for the two coordinates at `i`, not a maximum
over the whole sample. Duplicate sample rows are allowed.
-/

namespace Audit104.SpanWall
noncomputable section
open Audit104.Height Module
open scoped Classical
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

abbrev PlanePoly (F : Type*) [Field F] := MvPolynomial (Fin 2) F

/-- Ordinary polynomial evaluation in the field `F`, not in a residue field. -/
def atPoint (p : PlanePoly F) (x y : F) : F := MvPolynomial.eval ![x,y] p

theorem atPoint_sum (p : PlanePoly F) (x y : F) :
    atPoint p x y = ∑ m ∈ p.support, p.coeff m * (x ^ m 0 * y ^ m 1) := by
  simp [atPoint, MvPolynomial.eval_eq', Fin.prod_univ_two]

/-- Nonzero equation with a simultaneous divisor bound on **all** coefficients. -/
structure IsWall (C : Div k F) (D : ℕ) (p : PlanePoly F) : Prop where
  ne_zero : p ≠ 0
  degree_le : p.totalDegree ≤ D
  coeff_mem : ∀ m, p.coeff m ∈ L C

private abbrev Box (r : ℕ) := Fin (r+1) × Fin (r+1)

private def expPair {r : ℕ} (a : Box r) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a.1.val + Finsupp.single 1 a.2.val

@[simp] private theorem expPair_zero {r : ℕ} (a : Box r) : expPair a 0 = a.1.val := by simp [expPair]
@[simp] private theorem expPair_one {r : ℕ} (a : Box r) : expPair a 1 = a.2.val := by simp [expPair]

private theorem expPair_inj {r : ℕ} : Function.Injective (expPair (r := r)) := fun _ _ h ↦
  Prod.ext (Fin.ext (by simpa using DFunLike.congr_fun h 0))
    (Fin.ext (by simpa using DFunLike.congr_fun h 1))

private def boxPoly {r : ℕ} (c : Box r → F) : PlanePoly F :=
  ∑ a, MvPolynomial.monomial (expPair a) (c a)

private theorem coeff_boxPoly {r : ℕ} (c : Box r → F) (a : Box r) :
    (boxPoly c).coeff (expPair a) = c a := by
  simp [boxPoly, MvPolynomial.coeff_sum, expPair_inj.eq_iff]

private theorem box_coeff_mem {r : ℕ} {C : Div k F} (c : Box r → L C) (m : Fin 2 →₀ ℕ) :
    (boxPoly (fun a ↦ (c a : F))).coeff m ∈ L C := by
  rw [boxPoly, MvPolynomial.coeff_sum]
  refine (L C).sum_mem fun a _ ↦ ?_
  rw [MvPolynomial.coeff_monomial]; split
  · exact (c a).2
  · exact (L C).zero_mem

private theorem box_degree {r : ℕ} (c : Box r → F) : (boxPoly c).totalDegree ≤ 2*r := by
  refine MvPolynomial.totalDegree_finsetSum_le fun a _ ↦ (MvPolynomial.totalDegree_monomial_le ..).trans ?_
  change (expPair a).degree ≤ 2*r
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, expPair_zero, expPair_one]
  have := a.1.isLt; have := a.2.isLt; omega

private theorem eval_box {r : ℕ} (c : Box r → F) (x y : F) :
    atPoint (boxPoly c) x y = ∑ a, c a * (x ^ a.1.val * y ^ a.2.val) := by
  simp only [atPoint, boxPoly, map_sum, MvPolynomial.eval_monomial]
  congr 1; funext a
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; simp

variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F]

/-- The entire evaluation of a bounded polynomial has poles in `C + D B_(x,y)`. -/
theorem atPoint_mem_L {p : PlanePoly F} {C : Div k F} {D : ℕ} (hd : p.totalDegree ≤ D)
    (hc : ∀ m, p.coeff m ∈ L C) (x y : F) : atPoint p x y ∈ L (C + D • pointDiv k x y) := by
  rw [atPoint_sum]
  refine (L _).sum_mem fun m hm P ↦ ?_
  have hdeg : m.degree ≤ D := (MvPolynomial.le_totalDegree hm).trans hd
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
  apply (pole_mul_le P _ _).trans
  apply add_le_add (hc m P)
  apply (pole_mul_le P _ _).trans
  rw [pole_pow, pole_pow]
  let t := pointDiv k x y P
  have hx : P.pole x ≤ t := le_max_left ..
  have hy : P.pole y ≤ t := le_max_right ..
  change _ ≤ D * t
  calc
    _ ≤ m 0 * t + m 1 * t := add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)
    _ = (m 0 + m 1) * t := (add_mul ..).symm
    _ ≤ D * t := Nat.mul_le_mul_right _ hdeg

private def rowMap (C : Div k F) (r : ℕ) (x y : F) :
    (Box r → L C) →ₗ[k] L (C + (2*r) • pointDiv k x y) where
  toFun c := ⟨atPoint (boxPoly fun a ↦ (c a : F)) x y,
    atPoint_mem_L (box_degree _) (box_coeff_mem c) _ _⟩
  map_add' c d := by
    apply Subtype.ext
    simp [eval_box, add_mul, Finset.sum_add_distrib]
  map_smul' s c := by
    apply Subtype.ext
    simp [eval_box, Algebra.smul_def, Finset.mul_sum, mul_assoc]

variable {ι I : Type*} [Fintype ι] [Fintype I]

/-- Heterogeneous row-price version: no common pole support across points is required. -/
theorem interpolate_of_sum_lt (C : Div k F) (r : ℕ) (x y : I → F)
    (h : ∑ i, ((C + (2*r) • pointDiv k (x i) (y i)).degree + 1) <
      (r+1)^2 * finrank k (L C)) :
    ∃ p : PlanePoly F, IsWall C (2*r) p ∧ ∀ i, atPoint p (x i) (y i) = 0 := by
  let E := Box r → L C
  let B := fun i ↦ C + (2*r) • pointDiv k (x i) (y i)
  let W := (i : I) → L (B i)
  let φ : E →ₗ[k] W := LinearMap.pi (fun i ↦ rowMap C r (x i) (y i))
  have hE : finrank k E = (r+1)^2 * finrank k (L C) := by
    simp [E, finrank_pi_fintype, sq, Box]
  have hW : finrank k W ≤ ∑ i, ((B i).degree + 1) := by
    rw [show finrank k W = ∑ i, finrank k (L (B i)) from finrank_pi_fintype k]
    exact Finset.sum_le_sum fun i _ ↦ finrank_L_le _
  obtain ⟨c, hz, hc⟩ : ∃ c, φ c = 0 ∧ c ≠ 0 := by
    by_contra! hn
    have hi := φ.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).mpr hn)
    exact (not_lt_of_ge (hE ▸ hi.trans hW)) h
  let p := boxPoly (fun a ↦ (c a : F))
  refine ⟨p, ⟨?_, box_degree _, box_coeff_mem c⟩, fun i ↦ ?_⟩
  · intro hp
    apply hc
    funext a; apply Subtype.ext
    have he := coeff_boxPoly (fun a ↦ (c a : F)) a
    change p.coeff (expPair a) = (c a : F) at he
    change (c a : F) = 0
    simpa [hp] using he.symm
  · exact congrArg Subtype.val (congrFun hz i)

/-- The degree cap for at most `N` sample rows; it is zero for the empty budget. -/
def wallDegree (N : ℕ) : ℕ := 4 * N.sqrt

/-- Absolute, floor-square-root interpolation. Write `M = A.degree` and
`d = [F:k(T)]`. Use clock degree `l = ⌊(M+D H)/d⌋`. The coefficient divisor
costs at most `2M + D H`, with **no factor `N` or `d` on `M` or `H`**. -/
theorem interpolate (b : Basis ι (RatFunc k) F) {A : Div k F} (hb : ∀ i, b i ∈ L A)
    (x y : I → F) {N H : ℕ} (hN : Fintype.card I ≤ N)
    (hH : ∀ i, (pointDiv k (x i) (y i)).degree ≤ H) :
    ∃ (C : Div k F) (p : PlanePoly F), C.degree ≤ 2*A.degree + wallDegree N * H ∧
      IsWall C (wallDegree N) p ∧ ∀ i, atPoint p (x i) (y i) = 0 := by
  let d := finrank (RatFunc k) F
  have hd : 0 < d := finrank_pos
  let r := 2*N.sqrt
  have he : 2*r = wallDegree N := by dsimp [r, wallDegree]; omega
  let l := (A.degree + 2*r*H) / d
  let C := coeffDiv A l
  have hl : l*d ≤ A.degree + 2*r*H := Nat.div_mul_le_self ..
  have hld : A.degree + 2*r*H < d*(l+1) := Nat.lt_mul_div_succ _ hd
  have hC : C.degree = A.degree + l*d := degree_coeffDiv A l
  have lower : d*(l+1) ≤ finrank k (L C) := finrank_L_coeffDiv_ge b hb l
  have big : 2*N < (r+1)^2 := by
    have := Nat.lt_succ_sqrt' N
    dsimp [r]; nlinarith
  have row (i : I) : (C + (2*r) • pointDiv k (x i) (y i)).degree + 1 ≤ 2*(d*(l+1)) := by
    rw [map_add, map_nsmul, hC, nsmul_eq_mul]
    change A.degree + l*d + (2*r)*(pointDiv k (x i) (y i)).degree + 1 ≤ 2*(d*(l+1))
    have := Nat.mul_le_mul_left (2*r) (hH i)
    have hle : l*d ≤ d*(l+1) := by rw [mul_add, mul_comm d l]; omega
    omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ row i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  obtain ⟨p, hp, hzeros⟩ := interpolate_of_sum_lt C r x y (hsum.trans_lt (calc
    Fintype.card I * (2*(d*(l+1))) ≤ (2*N)*(d*(l+1)) := by
      rw [← mul_assoc, mul_comm (Fintype.card I) 2]; gcongr
    _ < (r+1)^2*(d*(l+1)) := Nat.mul_lt_mul_of_pos_right big (by positivity)
    _ ≤ (r+1)^2*finrank k (L C) := Nat.mul_le_mul_left _ lower))
  exact ⟨C, p, by rw [hC, ← he]; omega, he ▸ hp, hzeros⟩

end
end Audit104.SpanWall
