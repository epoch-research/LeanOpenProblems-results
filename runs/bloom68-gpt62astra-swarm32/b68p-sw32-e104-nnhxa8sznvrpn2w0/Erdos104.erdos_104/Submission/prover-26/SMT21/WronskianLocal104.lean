import Submission.Wronskian104

/-! # Local order bounds for Wronskians

We use the multiplicative valuation `v`, so that an additive order bound `l` means
`v x ≤ WithZero.exp (-l)`. In particular, zero has every lower order bound.
-/

namespace Erdos104.Wronskian

open scoped WithZero BigOperators

section Valuation

variable {R : Type*} [CommRing R]

/-- The order of `x` at `v` is at least `l` (including `x = 0`). -/
def AtLeast (v : Valuation R ℤᵐ⁰) (l : ℤ) (x : R) : Prop :=
  v x ≤ WithZero.exp (-l)

theorem atLeast_zero_iff_mem_integer (v : Valuation R ℤᵐ⁰) (x : R) :
    AtLeast v 0 x ↔ x ∈ v.integer := Iff.rfl

namespace AtLeast

variable {v : Valuation R ℤᵐ⁰} {l k : ℤ} {x y : R}

/-- A lower order bound can be weakened. -/
theorem mono (hx : AtLeast v l x) (h : k ≤ l) : AtLeast v k x :=
  le_trans hx (WithZero.exp_le_exp.mpr (neg_le_neg h))

@[simp] theorem zero (v : Valuation R ℤᵐ⁰) (l : ℤ) : AtLeast v l 0 := by
  simp [AtLeast]

@[simp] theorem one (v : Valuation R ℤᵐ⁰) : AtLeast v 0 1 := by
  simp [AtLeast]

theorem intCast (v : Valuation R ℤᵐ⁰) (m : ℤ) : AtLeast v 0 (m : R) :=
  (atLeast_zero_iff_mem_integer v _).2 (intCast_mem v.integer m)

theorem neg (hx : AtLeast v l x) : AtLeast v l (-x) := by
  simpa only [AtLeast, Valuation.map_neg] using hx

theorem add (hx : AtLeast v l x) (hy : AtLeast v l y) : AtLeast v l (x + y) :=
  v.map_add_le hx hy

theorem add_min (hx : AtLeast v l x) (hy : AtLeast v k y) : AtLeast v (min l k) (x + y) :=
  (hx.mono (min_le_left _ _)).add (hy.mono (min_le_right _ _))

theorem sub (hx : AtLeast v l x) (hy : AtLeast v l y) : AtLeast v l (x - y) :=
  v.map_sub_le hx hy

theorem mul (hx : AtLeast v l x) (hy : AtLeast v k y) : AtLeast v (l + k) (x * y) := by
  rw [AtLeast, v.map_mul, neg_add, WithZero.exp_add]
  exact mul_le_mul' hx hy

variable {ι : Type*} {s : Finset ι} {f c : ι → R}

theorem sum (hf : ∀ i ∈ s, AtLeast v l (f i)) : AtLeast v l (∑ i ∈ s, f i) :=
  v.map_sum_le hf

theorem prod {a : ι → ℤ} (hf : ∀ i ∈ s, AtLeast v (a i) (f i)) :
    AtLeast v (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Finset.prod_empty] using one v
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- For varying coefficient and entry bounds, it suffices to bound their sum on each term. -/
theorem sum_mul_of_le {p q : ι → ℤ} (hc : ∀ i ∈ s, AtLeast v (p i) (c i))
    (hf : ∀ i ∈ s, AtLeast v (q i) (f i)) (hl : ∀ i ∈ s, l ≤ p i + q i) :
    AtLeast v l (∑ i ∈ s, c i * f i) :=
  sum fun i hi ↦ ((hc i hi).mul (hf i hi)).mono (hl i hi)

/-- A finite linear combination with integral coefficients preserves a common lower bound. -/
theorem sum_mul (hc : ∀ i ∈ s, AtLeast v 0 (c i)) (hf : ∀ i ∈ s, AtLeast v l (f i)) :
    AtLeast v l (∑ i ∈ s, c i * f i) :=
  sum_mul_of_le hc hf (fun _ _ ↦ (zero_add l).ge)

/-- Scalar-action version: only the images of the coefficients need to be integral. -/
theorem sum_smul {S : Type*} [CommSemiring S] [Algebra S R] {c : ι → S}
    (hc : ∀ i ∈ s, AtLeast v 0 (algebraMap S R (c i))) (hf : ∀ i ∈ s, AtLeast v l (f i)) :
    AtLeast v l (∑ i ∈ s, c i • f i) := by
  simpa only [Algebra.smul_def] using sum_mul hc hf

end AtLeast

/-- If every entry of column `j` has order at least `l j`, the determinant has
order at least `∑ j, l j`. Each Leibniz monomial uses exactly one entry from each column. -/
theorem atLeast_det_of_columns {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Valuation R ℤᵐ⁰) (M : Matrix ι ι R) (l : ι → ℤ)
    (hM : ∀ i j, AtLeast v (l j) (M i j)) : AtLeast v (∑ j, l j) M.det := by
  rw [Matrix.det_apply']
  exact AtLeast.sum_mul (fun σ _ ↦ AtLeast.intCast v _) (fun σ _ ↦
    AtLeast.prod fun j _ ↦ hM (σ j) j)

end Valuation

section DifferentialField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (D : Derivation K F F) (v : Valuation F ℤᵐ⁰)

/-- A one-step derivative loss of `b` gives a loss of `m * b` for `m` derivatives. -/
theorem atLeast_iterate_deriv {b : ℤ}
    (hD : ∀ t x, AtLeast v t x → AtLeast v (t - b) (D x))
    (m : ℕ) {l : ℤ} {x : F} (hx : AtLeast v l x) :
    AtLeast v (l - (m : ℤ) * b) (D^[m] x) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    simpa only [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, sub_add_eq_sub_sub]
      using hD _ _ ih

variable {n : ℕ}

/-- Local order bound for the Wronskian. Every row uses at most `n` derivatives,
so each column loses at most `n * b` and the determinant loses at most `n * n * b`. -/
theorem atLeast_wr {b : ℤ} (hb : 0 ≤ b)
    (hD : ∀ t x, AtLeast v t x → AtLeast v (t - b) (D x))
    (f : Fin n → F) (l : Fin n → ℤ) (hf : ∀ j, AtLeast v (l j) (f j)) :
    AtLeast v ((∑ j, l j) - (n : ℤ) * n * b) (wr D f) := by
  have hM (i j : Fin n) : AtLeast v (l j - (n : ℤ) * b) (mat D f i j) :=
    (atLeast_iterate_deriv D v hD i.val (hf j)).mono <|
      sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hb) _
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc, wr] using atLeast_det_of_columns v (mat D f) _ hM

/-- For integral inputs only stability of the valuation ring under `D` is needed;
no derivative estimate at other levels is required. -/
theorem atLeast_wr_integral (hD : ∀ x, AtLeast v 0 x → AtLeast v 0 (D x))
    (f : Fin n → F) (hf : ∀ j, AtLeast v 0 (f j)) : AtLeast v 0 (wr D f) := by
  have stable : Set.MapsTo (D : F → F) (AtLeast v 0) (AtLeast v 0) := fun x hx ↦ hD x hx
  simpa only [Finset.sum_const_zero, wr] using
    atLeast_det_of_columns v (mat D f) (fun _ ↦ 0) (fun i j ↦ stable.iterate i.val (hf j))

end DifferentialField

end Erdos104.Wronskian
