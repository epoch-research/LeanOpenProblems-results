import Submission.E101.Additive.PivotRows

/-! A fraction-free sparse triangular certificate. Its checked identity is
`diag(scale) * minor = lower * upper` **in integer polynomials**. Both
triangular diagonals are units after inverting nonzero integers, `z` and
`z-1`. No polynomial division, modular primality, or determinant evaluation
is part of the trusted computation. -/
namespace E101.Terminal.Pivot
namespace Check
abbrev Poly := List ℤ

def ev (z : ℝ) : Poly → ℝ | [] => 0 | a::l => a + z * ev z l
def cons (a : ℤ) (l : Poly) : Poly := if a=0 ∧ l=[] then [] else a::l
def plus : Poly → Poly → Poly
  | [],v => v | a::l,[] => a::l | a::l,b::k => cons (a+b) (plus l k)
def neg (l : Poly) := l.map (-·)
def smul (a : ℤ) (l : Poly) := if a = 0 then [] else l.map (a*·)
def times : Poly → Poly → Poly
  | [],_ => [] | _::_,[] => [] | a::l,b::k => plus (smul a (b::k)) (cons 0 (times l (b::k)))

@[simp] theorem ev_cons (z a l) : ev z (cons a l) = a+z*ev z l := by
  unfold cons; split <;> simp_all [ev]
@[simp] theorem ev_plus (z a b) : ev z (plus a b) = ev z a + ev z b := by
  induction a generalizing b with
  | nil => simp [ev,plus]
  | cons x l ih => cases b <;> simp [ev,plus,ih] ; ring
@[simp] theorem ev_neg (z a) : ev z (neg a) = -ev z a := by
  induction a with
  | nil => simp [neg,ev]
  | cons x l ih => simp [neg,ev] at ih ⊢; rw [ih]; ring
@[simp] theorem ev_smul (z a b) : ev z (smul a b) = a * ev z b := by
  by_cases h : a = 0
  · simp [h,smul,ev]
  induction b with
  | nil => simp [smul,h,ev]
  | cons x l ih => simp [smul,h,ev] at ih ⊢; rw [ih]; ring
@[simp] theorem ev_times (z a b) : ev z (times a b) = ev z a * ev z b := by
  induction a generalizing b with
  | nil => simp [times,ev]
  | cons x l ih => cases b <;> simp [times,ev,ih] ; ring

def witness (z : ℝ) : Point ℝ := ⟨z,fun i => if i.val%2=0 then 1 else -1,0,0⟩
def spec : Expr → Poly
  | .zero | .left | .right => [] | .one => [1] | .ratio => [0,1]
  | .step i => if i.val%2=0 then [1] else [-1]
  | .neg x => neg (spec x) | .add x y => plus (spec x) (spec y)
  | .sub x y => plus (spec x) (neg (spec y)) | .mul x y => times (spec x) (spec y)

theorem spec_sound (z : ℝ) (e : Expr) : ev z (spec e) = (witness z).eval e := by
  induction e <;> simp_all [spec,ev,witness,Point.eval,apply_ite,sub_eq_add_neg]

structure UnitCode where
  c : ℤ
  a : Nat
  b : Nat

def powP (p : Poly) : Nat → Poly | 0 => [1] | n+1 => times (powP p n) p
def UnitCode.poly (v : UnitCode) := smul v.c (times (powP [0,1] v.a) (powP [-1,1] v.b))

theorem ev_powP (z p n) : ev z (powP p n) = ev z p ^ n := by
  induction n <;> simp_all [powP,ev,pow_succ]
theorem UnitCode.nonzero {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) (v : UnitCode) (hc : v.c ≠ 0) :
    ev z v.poly ≠ 0 := by
  simp only [UnitCode.poly,ev_smul,ev_times,ev_powP,ev,Int.cast_zero,Int.cast_one,
    Int.cast_neg,mul_zero,add_zero,mul_one,zero_add]
  exact mul_ne_zero (Int.cast_ne_zero.mpr hc) (mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (by grind)))

abbrev Row (d : Nat) := List (Fin d × Poly)
def coeff {d} (j : Fin d) : Row d → Poly
  | [] => [] | (k,v)::l => if j=k then plus v (coeff j l) else coeff j l

def dot {d} (v : Fin d → Poly) : Row d → Poly
  | [] => [] | (j,w)::l => plus (times w (v j)) (dot v l)

theorem ev_dot {d} (z : ℝ) (v : Fin d → Poly) (l : Row d) :
    ev z (dot v l) = ∑ j, ev z (coeff j l) * ev z (v j) := by
  induction l with
  | nil => simp [dot,coeff,ev]
  | cons p l ih =>
    obtain ⟨k,b⟩ := p
    simp only [dot,ev_plus,ev_times,ih,coeff]
    have he : ev z b * ev z (v k) = ∑ j, if j=k then ev z b * ev z (v j) else 0 := by simp
    rw [he, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    split_ifs <;> simp_all [add_mul]

structure Cert (m n d : Nat) where
  rows : Fin d → Fin m
  cols : Fin d → Fin n
  lower : Fin d → Row d
  upper : Fin d → Row d
  scale : Fin d → Poly
  lp : Fin d → UnitCode
  up : Fin d → UnitCode

structure Valid {m n d} (a : Fin m → Fin n → Expr) (c : Cert m n d) : Prop where
  product : ∀ i j, times (c.scale i) (spec (a (c.rows i) (c.cols j))) =
    dot (fun k => coeff j (c.upper k)) (c.lower i)
  lower : ∀ i j, i < j → coeff j (c.lower i) = []
  upper : ∀ i j, j < i → coeff j (c.upper i) = []
  lp : ∀ i, coeff i (c.lower i) = (c.lp i).poly ∧ (c.lp i).c ≠ 0
  up : ∀ i, coeff i (c.upper i) = (c.up i).poly ∧ (c.up i).c ≠ 0

open Matrix in
theorem Valid.det_ne {m n d} {a : Fin m → Fin n → Expr} {c : Cert m n d} (h : Valid a c)
    {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) : ((matrix (witness z) a).submatrix c.rows c.cols).det ≠ 0 := by
  let L : Matrix (Fin d) (Fin d) ℝ := fun i j => ev z (coeff j (c.lower i))
  let U : Matrix (Fin d) (Fin d) ℝ := fun i j => ev z (coeff j (c.upper i))
  have htL : L.IsLowerTriangular := fun {i j} hlt => by change ev z _ = 0; rw [h.lower i j hlt]; rfl
  have htU : U.IsUpperTriangular := fun {i j} hlt => by change ev z _ = 0; rw [h.upper i j hlt]; rfl
  have hnL : L.det ≠ 0 := by
    rw [det_of_isLowerTriangular _ htL]; apply Finset.prod_ne_zero_iff.mpr; intro i _
    change ev z _ ≠ 0; rw [(h.lp i).1]; exact (c.lp i).nonzero hz h1 (h.lp i).2
  have hnU : U.det ≠ 0 := by
    rw [det_of_isUpperTriangular htU]; apply Finset.prod_ne_zero_iff.mpr; intro i _
    change ev z _ ≠ 0; rw [(h.up i).1]; exact (c.up i).nonzero hz h1 (h.up i).2
  have eqn : diagonal (fun i => ev z (c.scale i)) * (matrix (witness z) a).submatrix c.rows c.cols = L*U := by
    ext i j; rw [diagonal_mul, Matrix.mul_apply]; simpa only [submatrix_apply,matrix,mul_apply,L,U,ev_dot,ev_times,spec_sound] using congrArg (ev z) (h.product i j)
  have H := congrArg Matrix.det eqn
  rw [det_mul,det_mul] at H
  intro he; exact mul_ne_zero hnL hnU (H.symm.trans (by rw [he,mul_zero]))

end Check
end E101.Terminal.Pivot
