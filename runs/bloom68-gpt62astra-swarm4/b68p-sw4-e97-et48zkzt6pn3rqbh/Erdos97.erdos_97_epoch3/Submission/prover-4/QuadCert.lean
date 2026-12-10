import FormalConjecturesUtil

/-!
# Rational box certificates for quadratic systems

Research infrastructure, independent of `Submission`. The norm on `Fin n → ℝ` is the sup norm.
A bound on `I - P J` strictly below one already certifies the preconditioner for a **square**
system; no determinant, inverse matrix, or second matrix product is needed.
-/

namespace QuadCert

open Metric Matrix

section Banach

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- A self-mapping check at the center and a Lipschitz check on a closed ball suffice. -/
theorem fixedPoint_box (T : E → E) {r k : ℝ} (hr : 0 ≤ r) (hk : 0 ≤ k) (hk' : k < 1)
    (hcenter : ‖T 0‖ + k * r ≤ r)
    (hlip : ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖T x - T y‖ ≤ k * ‖x - y‖) :
    ∃ y : E, ‖y‖ ≤ r ∧ T y = y := by
  let s := closedBall (0 : E) r
  have hm : Set.MapsTo T s s := by
    intro x hx
    have hxr := mem_closedBall_zero_iff.mp hx
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖T x‖ ≤ ‖T x - T 0‖ + ‖T 0‖ := norm_le_norm_sub_add _ _
      _ ≤ k * ‖x - 0‖ + ‖T 0‖ := add_le_add_left (hlip x 0 hxr (by simpa using hr)) _
      _ ≤ k * r + ‖T 0‖ := by simpa only [sub_zero] using
                                  add_le_add_left (mul_le_mul_of_nonneg_left hxr hk) _
      _ ≤ r := by linarith
  let K : NNReal := ⟨k, hk⟩
  have hL : LipschitzOnWith K T s := lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
    change dist (T x) (T y) ≤ k * dist x y
    simpa only [dist_eq_norm] using hlip x y (mem_closedBall_zero_iff.mp hx)
      (mem_closedBall_zero_iff.mp hy)
  have hc : ContractingWith K (hm.restrict T s s) := ⟨hk', hL.mapsToRestrict hm⟩
  obtain ⟨y, hy, heq, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hm hc (mem_closedBall_self hr) (edist_ne_top _ _)
  exact ⟨y, mem_closedBall_zero_iff.mp hy, heq⟩

end Banach

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional space a *one-sided* defect bound makes `P` invertible. -/
theorem preconditioner_bijective (P J : E →ₗ[ℝ] E) {a : ℝ} (ha : a < 1)
    (hdef : ∀ v, ‖v - P (J v)‖ ≤ a * ‖v‖) : Function.Bijective P := by
  have hinj : Function.Injective (P.comp J) := by
    intro x y hxy
    change P (J x) = P (J y) at hxy
    have h := hdef (x - y)
    simp only [map_sub, hxy, sub_self, sub_zero] at h
    by_contra hne
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    linarith [mul_lt_mul_of_pos_right ha hpos]
  have hs : Function.Surjective P := by
    intro z
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) z
    exact ⟨J x, hx⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

/-- A centered model `c + J y + Q y`. The nonlinear remainder need not be differentiable:
only a local Lipschitz bound after applying `P` is required. -/
theorem exists_zero_model (c : E) (P J : E →ₗ[ℝ] E) (Q : E → E) {r a d : ℝ}
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hd : 0 ≤ d) (hsmall : a + d < 1)
    (hcenter : ‖P c‖ + (a + d) * r ≤ r) (hdef : ∀ v, ‖v - P (J v)‖ ≤ a * ‖v‖)
    (hQ0 : Q 0 = 0) (hQ : ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖P (Q x - Q y)‖ ≤ d * ‖x - y‖) :
    ∃ y : E, ‖y‖ ≤ r ∧ c + J y + Q y = 0 := by
  let T (y : E) := y - P (c + J y + Q y)
  have hT0 : ‖T 0‖ + (a + d) * r ≤ r := by simpa [T, hQ0] using hcenter
  have hLip (x y : E) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
      ‖T x - T y‖ ≤ (a + d) * ‖x - y‖ := by
    have heq : T x - T y = ((x - y) - P (J (x - y))) - P (Q x - Q y) := by
      simp only [T, map_add, map_sub]; abel
    rw [heq, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hdef _) (hQ _ _ hx hy))
  obtain ⟨y, hy, heq⟩ := fixedPoint_box T hr (add_nonneg ha hd) hsmall hT0 hLip
  refine ⟨y, hy, (preconditioner_bijective P J (by linarith : a < 1) hdef).1 ?_⟩
  rw [map_zero]
  change y - P (c + J y + Q y) = y at heq
  exact sub_eq_self.mp heq

end Model

abbrev Vec (n : ℕ) (K : Type*) := Fin n → K
abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

variable {n : ℕ}

/-- An ordered monomial `coeff * x j * x k`. No symmetry convention/factors of two. -/
structure Term (n : ℕ) where
  coeff : ℚ
  j : Fin n
  k : Fin n

/-- The terms of the bilinear part of one equation. Zeros may be omitted. -/
abbrev Row (n : ℕ) := List (Term n)

namespace Row

/-- Evaluate the bilinear form in a sparse row. -/
def bi {K : Type*} [Field K] (x y : Vec n K) : Row n → K
  | [] => 0
  | t :: ts => t.coeff * x t.j * y t.k + bi x y ts

/-- An upper bound for the bilinear norm of a row. -/
def mass : Row n → ℚ
  | [] => 0
  | t :: ts => |t.coeff| + mass ts

/-- Coefficient of `y i` in the row's expansion at `x`. -/
def deriv (x : Vec n ℚ) (i : Fin n) : Row n → ℚ
  | [] => 0
  | t :: ts => (if i = t.j then t.coeff * x t.k else 0) +
               (if i = t.k then t.coeff * x t.j else 0) + deriv x i ts

theorem mass_nonneg (q : Row n) : 0 ≤ mass q := by
  induction q with
  | nil => exact le_rfl
  | cons t ts ih => exact add_nonneg (abs_nonneg _) ih

private theorem abs_coord (x : Vec n ℝ) (i : Fin n) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i

/-- Elementary absolute-value bound for a sparse bilinear form in the sup norm. -/
theorem abs_bi_le (q : Row n) (x y : Vec n ℝ) : |bi x y q| ≤ (mass q : ℝ) * ‖x‖ * ‖y‖ := by
  induction q with
  | nil => simp [bi, mass]
  | cons t ts ih =>
    have ht : |(t.coeff : ℝ) * x t.j * y t.k| ≤ |(t.coeff : ℝ)| * ‖x‖ * ‖y‖ := by
      rw [abs_mul, abs_mul]
      gcongr
      · exact abs_coord x _
      · exact abs_coord y _
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add ht ih
      _ = _ := by simp only [mass, Rat.cast_add, Rat.cast_abs]; ring

theorem bi_zero (q : Row n) : bi (0 : Vec n ℝ) 0 q = 0 := by
  induction q with
  | nil => rfl
  | cons t ts ih => simp [bi, ih]

/-- The difference of the quadratic evaluations splits into two bilinear evaluations. -/
theorem bi_sub_diag (q : Row n) (x y : Vec n ℝ) :
    bi x x q - bi y y q = bi (x-y) x q + bi y (x-y) q := by
  induction q with
  | nil => simp [bi]
  | cons t ts ih => simp only [bi, Pi.sub_apply]; linear_combination ih

end Row

/-- Entrywise rational-to-real casts. -/
def realVec (x : Vec n ℚ) : Vec n ℝ := fun i => x i
noncomputable def realMat : Mat n ℚ →+* Mat n ℝ := (Rat.castHom ℝ).mapMatrix

@[simp] theorem realMat_apply (A : Mat n ℚ) (i j : Fin n) : realMat A i j = (A i j : ℝ) := rfl

/-- Exact Taylor expansion of a sparse row, without differentiability theory. -/
theorem Row.bi_shift (q : Row n) (x : Vec n ℚ) (y : Vec n ℝ) :
    bi (realVec x + y) (realVec x + y) q = (bi x x q : ℚ) +
      (∑ j, (deriv x j q : ℝ) * y j) + bi y y q := by
  induction q with
  | nil => simp [bi, deriv]
  | cons t ts ih =>
    simp only [bi, deriv, Pi.add_apply, realVec, Rat.cast_add, Rat.cast_mul, Rat.cast_id,
      apply_ite Rat.cast, Rat.cast_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at ih ⊢
    rw [ih]; ring

/-- A list-based finite sum on the numerical side, definitionally computable. -/
def qsum (f : Fin n → ℚ) : ℚ := (List.ofFn f).sum

theorem qsum_eq (f : Fin n → ℚ) : qsum f = ∑ i, f i := List.sum_ofFn

/-- A square system `c + L*x + (Qᵢ(x,x))ᵢ`; dense linear part, sparse quadratic part. -/
structure System (n : ℕ) where
  c : Vec n ℚ
  L : Mat n ℚ
  Q : Fin n → Row n

namespace System

/-- Real equations to be solved. -/
noncomputable def eval (F : System n) (x : Vec n ℝ) : Vec n ℝ :=
  realVec F.c + (realMat F.L) *ᵥ x + fun i => (F.Q i).bi x x

/-- Exactly computed constant term of the shifted equations. -/
def value (F : System n) (x : Vec n ℚ) : Vec n ℚ := fun i =>
  F.c i + qsum (fun j => F.L i j * x j) + (F.Q i).bi x x

/-- Exactly computed Jacobian at a rational center. -/
def jac (F : System n) (x : Vec n ℚ) : Mat n ℚ := fun i j => F.L i j + (F.Q i).deriv x j

/-- Bridge between the numerical computations and the original real equations. -/
theorem eval_shift (F : System n) (x : Vec n ℚ) (y : Vec n ℝ) :
    F.eval (realVec x + y) = realVec (F.value x) + realMat (F.jac x) *ᵥ y +
      fun i => (F.Q i).bi y y := by
  funext i
  simp only [eval, Pi.add_apply, value, jac, Matrix.mulVec, dotProduct, realMat_apply, realVec,
    Rat.cast_add, qsum_eq, Rat.cast_sum, Rat.cast_mul, mul_add, add_mul, Finset.sum_add_distrib]
  rw [Row.bi_shift]; ring

end System

/-- Rational matrix-vector product used by the row checker. -/
def mv (P : Mat n ℚ) (c : Vec n ℚ) : Vec n ℚ := fun i => qsum (fun j => P i j * c j)

/-- Entries of `I - P*J` with a computable finite sum. -/
def defect (P J : Mat n ℚ) : Mat n ℚ := fun i j =>
  (if i = j then 1 else 0) - qsum (fun k => P i k * J k j)

/-- The row-sum bound on `P*B`; cheap for sparse equations, no three-index `P*B` required. -/
def quadBound (P : Mat n ℚ) (Q : Fin n → Row n) (i : Fin n) : ℚ :=
  qsum (fun j => |P i j| * (Q j).mass)

/-- Certificate bounds: radius, linear defect, preconditioned bilinear part, center residual. -/
structure Bounds where
  r : ℚ
  a : ℚ
  b : ℚ
  e : ℚ

/-- Uniform Lipschitz bound on the box. -/
def Bounds.lip (u : Bounds) : ℚ := u.a + 2 * u.b * u.r

/-- All purely scalar checks (including the center-based self-mapping inequality). -/
def Bounds.Valid (u : Bounds) : Prop :=
  0 ≤ u.r ∧ 0 ≤ u.a ∧ 0 ≤ u.b ∧ 0 ≤ u.e ∧ u.lip < 1 ∧ u.e + u.lip * u.r ≤ u.r

instance (u : Bounds) : Decidable u.Valid := by unfold Bounds.Valid; infer_instance

/-- All matrix checks are inequalities over **rationals**, one independent triple per row. -/
def RowOK (P J : Mat n ℚ) (c : Vec n ℚ) (Q : Fin n → Row n) (u : Bounds) (i : Fin n) : Prop :=
  |mv P c i| ≤ u.e ∧ qsum (fun j => |defect P J i j|) ≤ u.a ∧ quadBound P Q i ≤ u.b

instance (P J : Mat n ℚ) (c : Vec n ℚ) (Q : Fin n → Row n) (u : Bounds) (i : Fin n) :
    Decidable (RowOK P J c Q u i) := by unfold RowOK; infer_instance

theorem realVec_mv (P : Mat n ℚ) (c : Vec n ℚ) : realVec (mv P c) = realMat P *ᵥ realVec c := by
  funext i
  simp [realVec, mv, qsum_eq, Matrix.mulVec, dotProduct]

theorem defect_eq (P J : Mat n ℚ) : defect P J = 1 - P * J := by
  ext i j; simp [defect, qsum_eq, Matrix.one_apply, Matrix.mul_apply]

/-- Componentwise matrix-vector bound (also useful with nonuniform input intervals). -/
theorem abs_mulVec_le (A : Mat n ℝ) (x w : Vec n ℝ) (hw : ∀ j, |x j| ≤ w j) (i : Fin n) :
    |(A *ᵥ x) i| ≤ ∑ j, |A i j| * w j := by
  change |∑ j, A i j * x j| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)

/-- Row sums on the rational defect control the real induced sup norm. -/
theorem norm_defect_le (P J : Mat n ℚ) {a : ℚ} (ha : 0 ≤ a)
    (h : ∀ i, qsum (fun j => |defect P J i j|) ≤ a) (x : Vec n ℝ) :
    ‖x - realMat P *ᵥ realMat J *ᵥ x‖ ≤ (a : ℝ) * ‖x‖ := by
  have heq : x - realMat P *ᵥ realMat J *ᵥ x = realMat (defect P J) *ᵥ x := by
    rw [defect_eq, map_sub, map_one, map_mul, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec]
  rw [heq]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by exact_mod_cast ha) (norm_nonneg _))).mpr
  intro i
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ j, |realMat (defect P J) i j| * ‖x‖ := abs_mulVec_le _ _ _ (Row.abs_coord x) i
    _ = (qsum (fun j => |defect P J i j|) : ℝ) * ‖x‖ := by simp [qsum_eq, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (norm_nonneg _)

/-- A componentwise row majorant on rational sparse terms gives a bound on the *real*
preconditioned bilinear map. -/
theorem norm_precond_bi_le (P : Mat n ℚ) (Q : Fin n → Row n) {b : ℚ} (hb : 0 ≤ b)
    (h : ∀ i, quadBound P Q i ≤ b) (x y : Vec n ℝ) :
    ‖realMat P *ᵥ (fun j => (Q j).bi x y)‖ ≤ (b : ℝ) * ‖x‖ * ‖y‖ := by
  have hb' : 0 ≤ (b : ℝ) := by exact_mod_cast hb
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ j, |realMat P i j| * ((Row.mass (Q j) : ℝ) * ‖x‖ * ‖y‖) :=
      abs_mulVec_le _ _ _ (fun j => Row.abs_bi_le (Q j) x y) i
    _ = (quadBound P Q i : ℝ) * ‖x‖ * ‖y‖ := by simp [quadBound, qsum_eq, Finset.sum_mul, mul_assoc]
    _ ≤ _ := by gcongr; exact_mod_cast h i

/-- Kernel-checkable rational certificate for equations *already centered* at zero. `J`, `c`
may be supplied as simplified rational tables; no computation over reals appears in the premises. -/
theorem exists_zero_centered (P J : Mat n ℚ) (c : Vec n ℚ) (Q : Fin n → Row n) (u : Bounds)
    (hu : u.Valid) (hrow : ∀ i, RowOK P J c Q u i) :
    ∃ y : Vec n ℝ, ‖y‖ ≤ (u.r : ℝ) ∧
      realVec c + realMat J *ᵥ y + (fun i => (Q i).bi y y) = 0 := by
  obtain ⟨hr, ha, hb, he, hk, hball⟩ := hu
  have hr' : 0 ≤ (u.r : ℝ) := by exact_mod_cast hr
  have ha' : 0 ≤ (u.a : ℝ) := by exact_mod_cast ha
  have hb' : 0 ≤ (u.b : ℝ) := by exact_mod_cast hb
  have he' : 0 ≤ (u.e : ℝ) := by exact_mod_cast he
  have hc : ‖realMat P *ᵥ realVec c‖ ≤ (u.e : ℝ) := by
    rw [← realVec_mv, pi_norm_le_iff_of_nonneg he']
    intro i
    simp only [Real.norm_eq_abs, realVec]
    exact_mod_cast (hrow i).1
  let B (x y : Vec n ℝ) : Vec n ℝ := fun i => (Q i).bi x y
  have hB (x y : Vec n ℝ) : ‖realMat P *ᵥ B x y‖ ≤ (u.b : ℝ) * ‖x‖ * ‖y‖ :=
    norm_precond_bi_le P Q hb (fun i => (hrow i).2.2) x y
  have hcast : (u.lip : ℝ) = (u.a : ℝ) + 2 * u.b * u.r := by simp [Bounds.lip]
  apply exists_zero_model (realVec c) (realMat P).mulVecLin (realMat J).mulVecLin
    (fun x => B x x) hr' ha' (show 0 ≤ 2 * (u.b : ℝ) * u.r by positivity)
  · rw [← hcast]; exact_mod_cast hk
  · rw [← hcast]
    exact (add_le_add_left hc _).trans (by exact_mod_cast hball)
  · exact norm_defect_le P J ha (fun i => (hrow i).2.1)
  · exact funext fun i => Row.bi_zero (Q i)
  · intro x y hx hy
    have heq : B x x - B y y = B (x-y) x + B y (x-y) :=
      funext fun i => Row.bi_sub_diag (Q i) x y
    rw [heq, map_add]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (hB (x-y) x) (hB y (x-y))
      _ ≤ (u.b : ℝ) * ‖x-y‖ * u.r + u.b * u.r * ‖x-y‖ := by gcongr
      _ = _ := by ring

/-- There is an exact real zero in the certified box around the rational approximate solution.
The `RowOK` goals admit direct kernel reduction, or rewriting to cached rational Jacobian/value
tables followed by per-row checks. -/
theorem System.exists_root (F : System n) (x₀ : Vec n ℚ) (P : Mat n ℚ) (u : Bounds)
    (hu : u.Valid) (hrow : ∀ i, RowOK P (F.jac x₀) (F.value x₀) F.Q u i) :
    ∃ x : Vec n ℝ, (∀ i, |x i - (x₀ i : ℝ)| ≤ (u.r : ℝ)) ∧ F.eval x = 0 := by
  obtain ⟨y, hy, hzero⟩ := exists_zero_centered P _ _ _ _ hu hrow
  refine ⟨realVec x₀ + y, ?_, (F.eval_shift x₀ y).trans hzero⟩
  intro i
  simpa only [Pi.add_apply, realVec, add_sub_cancel_left] using (Row.abs_coord y i).trans hy

/-- A rational bound on the variation of *another* quadratic expression (row `i`) over
an entire radius-`r` box. This system need not be the one whose root was certified. -/
def System.variation (F : System n) (x₀ : Vec n ℚ) (r : ℚ) (i : Fin n) : ℚ :=
  qsum (fun j => |F.jac x₀ i j|) * r + (F.Q i).mass * r * r

theorem System.abs_eval_sub_value_le (F : System n) (x₀ : Vec n ℚ) (x : Vec n ℝ)
    {r : ℚ} (hr : 0 ≤ r) (hx : ∀ j, |x j - (x₀ j : ℝ)| ≤ (r : ℝ)) (i : Fin n) :
    |F.eval x i - (F.value x₀ i : ℝ)| ≤ (F.variation x₀ r i : ℝ) := by
  let y := x - realVec x₀
  have hr' : 0 ≤ (r : ℝ) := by exact_mod_cast hr
  have hy : ‖y‖ ≤ (r : ℝ) := (pi_norm_le_iff_of_nonneg hr').mpr fun j => by
    simpa only [y, Pi.sub_apply, realVec, Real.norm_eq_abs] using hx j
  have hshift : realVec x₀ + y = x := by dsimp [y]; abel
  have hrow := congrFun (F.eval_shift x₀ y) i
  rw [hshift] at hrow
  simp only [Pi.add_apply, realVec] at hrow
  have heq : F.eval x i - (F.value x₀ i : ℝ) = (realMat (F.jac x₀) *ᵥ y) i + (F.Q i).bi y y := by
    rw [hrow]; ring
  have hm : 0 ≤ (Row.mass (F.Q i) : ℝ) := by exact_mod_cast Row.mass_nonneg (F.Q i)
  have hq : |(F.Q i).bi y y| ≤ ((F.Q i).mass : ℝ) * r * r := by
    apply (Row.abs_bi_le _ _ _).trans
    gcongr
  rw [heq]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (abs_mulVec_le (realMat (F.jac x₀)) y (fun _ => (r : ℝ)) hx i) hq
    _ = _ := by simp [variation, qsum_eq, Finset.sum_mul]

/-- A strict rational margin at the center certifies a strict sign everywhere in the box. -/
theorem System.pos_on_box (F : System n) (x₀ : Vec n ℚ) (x : Vec n ℝ) {r : ℚ} (hr : 0 ≤ r)
    (hx : ∀ j, |x j - (x₀ j : ℝ)| ≤ (r : ℝ)) (i : Fin n)
    (hm : F.variation x₀ r i < F.value x₀ i) : 0 < F.eval x i := by
  have h := (abs_le.mp (F.abs_eval_sub_value_le x₀ x hr hx i)).1
  have hm' : (F.variation x₀ r i : ℝ) < (F.value x₀ i : ℝ) := by exact_mod_cast hm
  linarith

end QuadCert
