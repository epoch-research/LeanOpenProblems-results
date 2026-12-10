import Submission.QuadBox
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A preconditioner front end to `QuadBox`

Input original (not recentered or row-reduced) rational polynomial rows, a rational matrix
`C`, center `z`, positive radii `r`, and `0 ≤ K < 1`. `Newton.Valid` checks image and
Lipschitz bounds for `y ↦ y - C F(z+y)` using the *exact* degree-two expansion. It keeps
the nonlinear bound factored through `|C|`: no dense tensor of transformed quadratics,
no real inequality obligations and no computed determinants. If this triangle bound loses
too much cancellation, one can instead combine monomials in `QuadBox.exists_fixed`.
-/

set_option autoImplicit false

namespace QuadBox.Newton

abbrev QMat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev System (n : ℕ) := Fin n → Row n

variable {n : ℕ}

/-- Optional common-denominator matrix representation for large, e.g. dyadic, tables. -/
def scaled (d : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : QMat n := fun i j => (A i j : ℚ) / d

/-- A certificate generator may do the dense `C * J` product over integers. This equality
is exact; it does not rely on the generator, or on evaluating the rational determinant. -/
theorem scaled_mul (d e : ℕ) (A B : Matrix (Fin n) (Fin n) ℤ) :
    scaled d A * scaled e B = scaled (d * e) (A * B) := by
  ext i j
  change (∑ k, (A i k : ℚ) / d * ((B k j : ℚ) / e)) = ((∑ k, A i k * B k j : ℤ) : ℚ) / (d * e : ℕ)
  simp only [div_mul_div_comm, Int.cast_sum, Int.cast_mul, Nat.cast_mul]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Sparse integer columns; duplicate entries are added. -/
abbrev Columns (n : ℕ) := Fin n → List (Fin n × ℤ)

def ofCols (U : Columns n) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  ((U j).map (fun e => if e.1 = i then e.2 else 0)).sum

/-- Evaluating a dense-times-sparse product need not touch the zero entries of the right factor. -/
def mulCols (A : Matrix (Fin n) (Fin n) ℤ) (U : Columns n) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  ((U j).map (fun e => A i e.1 * e.2)).sum

theorem mul_ofCols (A : Matrix (Fin n) (Fin n) ℤ) (U : Columns n) :
    A * ofCols U = mulCols A U := by
  ext i j
  change ∑ k, A i k * ((U j).map (fun e => if e.1 = k then e.2 else 0)).sum =
    ((U j).map (fun e => A i e.1 * e.2)).sum
  induction U j with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih, mul_ite, mul_zero]
    simp

def valueTerm (t : Term n) (z : QVec n) : ℚ := match t with
  | .lin a j => a * z j
  | .quad a j k => a * z j * z k

def delta (j i : Fin n) (a : ℚ) : ℚ := if j = i then a else 0

def partialTerm (t : Term n) (z : QVec n) (i : Fin n) : ℚ := match t with
  | .lin a j => delta j i a
  | .quad a j k => delta j i (a * z k) + delta k i (a * z j)

def isQuad : Term n → Bool
  | .lin .. => false
  | .quad .. => true

/-- `F(z)` over the rationals. -/
def values (F : System n) (z : QVec n) : QVec n := fun i =>
  (F i).q + ((F i).terms.map (fun t => valueTerm t z)).sum

/-- The exact rational linear coefficient matrix of `F(z+y)` as a polynomial in `y`. -/
def jacobian (F : System n) (z : QVec n) : QMat n := fun i j =>
  ((F i).terms.map (fun t => partialTerm t z j)).sum

/-- The homogeneous quadratic part of `F(z+y)`, unchanged by translation. -/
def remainder (F : System n) : System n := fun i => ⟨0, (F i).terms.filter isQuad⟩

/-- Rowwise nonnegative majorant `|A| b`. -/
def weigh (A : QMat n) (b : QVec n) : QVec n := fun i => ∑ j, |A i j| * b j

/-- Embedding of rational matrices into real matrices. -/
noncomputable abbrev realMat : QMat n →+* Matrix (Fin n) (Fin n) ℝ := (Rat.castHom ℝ).mapMatrix

/-- The finite certificate. Each coordinate must pass both tests, not just the image test. -/
abbrev Valid (F : System n) (C : QMat n) (z r : QVec n) (K : ℚ) : Prop :=
  let b := C.mulVec (values F z)
  let B := 1 - C * jacobian F z
  let m := fun j => (remainder F j).mass r
  let s := fun j => (remainder F j).slope r
  0 ≤ K ∧ K < 1 ∧ ∀ i, 0 < r i ∧
    |b i| + weigh B r i + weigh C m i ≤ r i ∧
    weigh B r i + weigh C s i ≤ K * r i

private theorem delta_dot (j : Fin n) (a : ℚ) (y : Vec n) :
    ∑ i, (delta j i a : ℝ) * y i = (a : ℝ) * y j := by
  simp [delta, apply_ite (fun q : ℚ => (q : ℝ)), ite_mul]

private theorem taylor_term (t : Term n) (z : QVec n) (y : Vec n) :
    t.eval (fun i => (z i : ℝ) + y i) = (valueTerm t z : ℝ) +
      (∑ i, (partialTerm t z i : ℝ) * y i) + (if isQuad t then t.eval y else 0) := by
  cases t <;> simp only [Term.eval, valueTerm, partialTerm, isQuad, Rat.cast_mul,
    Rat.cast_add, add_mul, Finset.sum_add_distrib, delta_dot, Bool.false_eq_true,
    if_false, if_true] <;> ring

private theorem taylor_list (ts : List (Term n)) (z : QVec n) (y : Vec n) :
    (ts.map (fun t => t.eval (fun i => (z i : ℝ) + y i))).sum =
      ((ts.map (fun t => valueTerm t z)).sum : ℝ) +
      (∑ j, ((ts.map (fun t => partialTerm t z j)).sum : ℝ) * y j) +
      ((ts.filter isQuad).map (fun t => t.eval y)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, taylor_term, ih]
    cases h : isQuad t <;>
      simp only [List.filter_cons, h, Bool.false_eq_true, if_false, if_true, List.map_cons,
        List.sum_cons, Rat.cast_add, add_mul, Finset.sum_add_distrib] <;> ring

/-- Exact Taylor identity; no calculus or approximation is used. -/
theorem taylor (F : System n) (z : QVec n) (y : Vec n) :
    (fun i => (F i).eval (fun j => (z j : ℝ) + y j)) = (fun i => (values F z i : ℝ)) +
      (realMat (jacobian F z)).mulVec y + (fun i => (remainder F i).eval y) := by
  funext i
  simp only [Pi.add_apply, Row.eval, values, jacobian, remainder, Rat.cast_zero, zero_add,
    Rat.cast_add, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [taylor_list]
  change _ = _ + (∑ j, (((F i).terms.map (fun t => partialTerm t z j)).sum : ℝ) * y j) + _
  ring

private theorem abs_mulVec_le (A : QMat n) (b : QVec n) {v : Vec n} {d : ℝ}
    (hv : ∀ j, |v j| ≤ (b j : ℝ) * d) (i : Fin n) :
    |(realMat A).mulVec v i| ≤ (weigh A b i : ℝ) * d := by
  change |∑ j, (A i j : ℝ) * v j| ≤ ((∑ j, |A i j| * b j : ℚ) : ℝ) * d
  rw [Rat.cast_sum, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simp only [abs_mul, Rat.cast_mul, Rat.cast_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

private theorem abs_mulVec_le_one (A : QMat n) (b : QVec n) {v : Vec n}
    (hv : ∀ j, |v j| ≤ (b j : ℝ)) (i : Fin n) :
    |(realMat A).mulVec v i| ≤ (weigh A b i : ℝ) := by
  simpa using abs_mulVec_le A b (d := 1) (by simpa using hv) i

private theorem weigh_nonneg (A : QMat n) (b : QVec n) (hb : ∀ j, 0 ≤ b j) (i : Fin n) :
    0 ≤ weigh A b i := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hb j)

private theorem slope_nonneg (p : Row n) (r : QVec n) (hr : ∀ i, 0 ≤ r i) :
    0 ≤ p.slope r := by
  apply List.sum_nonneg
  intro b hb
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
  cases t with
  | lin a j => exact mul_nonneg (abs_nonneg _) (hr j)
  | quad a j k =>
    exact mul_nonneg (by decide : (0 : ℚ) ≤ 2)
      (mul_nonneg (mul_nonneg (abs_nonneg _) (hr j)) (hr k))

/-- For square matrices, the *linear part* of the box test proves `C` is injective. No
inverse, determinant computation, or additional hypothesis about the numerical `C` is needed. -/
theorem injective_of_linear_bound (C J : QMat n) (r : QVec n) (K : ℚ)
    (hr₀ : ∀ i, 0 < r i) (hK₀ : 0 ≤ K) (hK₁ : K < 1)
    (hB : ∀ i, weigh (1 - C * J) r i ≤ K * r i) : Function.Injective (realMat C).mulVec := by
  have hr (i : Fin n) : (0 : ℝ) < r i := by exact_mod_cast hr₀ i
  have hk : (0 : ℝ) ≤ K := by exact_mod_cast hK₀
  have hk' : (K : ℝ) < 1 := by exact_mod_cast hK₁
  have hker (v : Vec n) (hv : (realMat (C * J)).mulVec v = 0) : v = 0 := by
    let u : Vec n := fun i => v i / (r i : ℝ)
    let d := dist u 0
    have hbnd (j : Fin n) : |v j| ≤ (r j : ℝ) * d := by
      have h : |v j / (r j : ℝ)| ≤ d := by
        simpa only [Pi.zero_apply, Real.dist_0_eq_abs] using dist_le_pi_dist u (0 : Vec n) j
      rwa [abs_div, abs_of_pos (hr j), div_le_iff₀ (hr j), mul_comm] at h
    have he : (realMat (1 - C * J)).mulVec v = v := by
      rw [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, hv, sub_zero]
    have hdist : d ≤ (K : ℝ) * d := by
      apply (dist_pi_le_iff (mul_nonneg hk dist_nonneg)).2
      intro j
      change |v j / (r j : ℝ) - 0| ≤ (K : ℝ) * d
      rw [sub_zero, abs_div, abs_of_pos (hr j), div_le_iff₀ (hr j), mul_right_comm,
        ← congrFun he j]
      exact (abs_mulVec_le _ r hbnd j).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hB j) dist_nonneg)
    have hd : d = 0 := le_antisymm (le_of_not_gt fun h =>
      (not_lt_of_ge hdist) (mul_lt_of_lt_one_left h hk')) dist_nonneg
    have hu : u = 0 := dist_eq_zero.mp hd
    funext i
    exact (div_eq_zero_iff.mp (congrFun hu i)).resolve_right (hr i).ne'
  have hCJ : Function.Injective (realMat (C * J)).mulVec := fun x y h =>
    sub_eq_zero.mp (hker (x - y) (by rw [Matrix.mulVec_sub, h, sub_self]))
  have hdet := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hCJ))
  rw [map_mul, Matrix.det_mul] at hdet
  exact Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (mul_ne_zero_iff.mp hdet).1))

/-- Main direct interface: the `F` in the conclusion consists of the ORIGINAL polynomials
and is evaluated at the returned (uncentered) point. All hypotheses apart from the input
data are one finite rational certificate. -/
theorem exists_zero (F : System n) (C : QMat n) (z r : QVec n) (K : ℚ) (H : Valid F C z r K) :
    ∃ x : Vec n, (∀ i, |x i - (z i : ℝ)| ≤ r i) ∧ ∀ i, (F i).eval x = 0 := by
  let J := jacobian F z
  let B := 1 - C * J
  let b := C.mulVec (values F z)
  let R (y : Vec n) : Vec n := fun i => (remainder F i).eval y
  let m : QVec n := fun i => (remainder F i).mass r
  let s : QVec n := fun i => (remainder F i).slope r
  let T (y : Vec n) : Vec n := -(fun i => (b i : ℝ)) + (realMat B).mulVec y - (realMat C).mulVec (R y)
  have hr (i : Fin n) : 0 < r i := (H.2.2 i).1
  have hinj := injective_of_linear_bound C J r K hr H.1 H.2.1 (fun i =>
    (le_add_of_nonneg_right (weigh_nonneg C s (fun j => slope_nonneg _ r (fun k => (hr k).le)) i)).trans
      (H.2.2 i).2.2)
  have key (y : Vec n) : T y = y - (realMat C).mulVec (fun i => (F i).eval (fun j => (z j : ℝ) + y j)) := by
    have hb : (fun i => (b i : ℝ)) = (realMat C).mulVec (fun i => (values F z i : ℝ)) :=
      funext ((Rat.castHom ℝ).map_mulVec C (values F z))
    dsimp only [T, B]
    rw [hb, map_sub, map_one, map_mul, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      taylor, Matrix.mulVec_add, Matrix.mulVec_add]
    dsimp only [J, R]
    abel
  obtain ⟨y, hy, he⟩ := exists_box_map T r K hr H.1 H.2.1 (by
    intro y hy i
    change |-(b i : ℝ) + (realMat B).mulVec y i - (realMat C).mulVec (R y) i| ≤ (r i : ℝ)
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_neg]
    exact (add_le_add (add_le_add le_rfl (abs_mulVec_le_one B r hy i))
      (abs_mulVec_le_one C m (fun j => (remainder F j).abs_eval_le hy) i)).trans
        (by exact_mod_cast (H.2.2 i).2.1)) (by
    intro x y hx hy d hd hxy i
    have hdiff : T x i - T y i = (realMat B).mulVec (x-y) i - (realMat C).mulVec (R x - R y) i := by
      simp only [T, Matrix.mulVec_sub, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; abel
    rw [hdiff]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_mulVec_le B r hxy i)
      (abs_mulVec_le C s (fun j => (remainder F j).abs_sub_eval_le hx hy hd hxy) i)).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (H.2.2 i).2.2) hd)
  refine ⟨fun i => (z i : ℝ) + y i, fun i => by simpa using hy i, ?_⟩
  have hCf := sub_eq_self.mp ((funext he).trans (key y)).symm
  exact congrFun (hinj (hCf.trans (Matrix.mulVec_zero _).symm))

end QuadBox.Newton
