import FormalConjecturesUtil

/-!
# Common interfaces and integer-kernel algebra

The column-surjectivity and adjugate identities below control the full integer
kernel of the matrix pencil used in the sum-distinct construction.
-/

open Matrix
open scoped BigOperators

namespace Erdos1Counterexample

variable {m : ℕ}

/-- The exact positive-integer sum-distinct condition used in the specification. -/
def GoodSet (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (fun (S : A.powerset) => S.val.sum id).Injective

/-- Equal-cardinality subset sums are distinct modulo the positive modulus. -/
def BalancedMod {n : ℕ} (a : Fin n → ℤ) (r : ℕ) : Prop :=
  ∀ z : Fin n → ℤ, (∀ i, -1 ≤ z i ∧ z i ≤ 1) →
    (∑ i, z i) = 0 → (r : ℤ) ∣ ∑ i, a i * z i → z = 0

/-- The leading row lattice avoids the open cube and the doubled sum slab. -/
def GapTwo (B : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∀ z : Fin m → ℤ, (∀ i, |(B.transpose *ᵥ z) i| < 2) →
    |2 * ∑ i, (B.transpose *ᵥ z) i| < 2 → z = 0


/-- Columns v, Bv, ..., B^(m-1)v. B acts on column vectors; its lattice rows
are represented separately by B.transpose.mulVec. -/
def krylov (B : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) :
    Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => ((B ^ j.val) *ᵥ v) i

/-- The cofactor sign for [C | -v] is (+ adj(C)v, det(C)). -/
theorem cofactor_equation (C : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) :
    C *ᵥ (C.adjugate *ᵥ v) = C.det • v := by
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

/-- The constant term of det(I+tB) is 1, in an integer divisibility form. -/
theorem parameter_dvd_det_sub_one (B : Matrix (Fin m) (Fin m) ℤ) (t : ℤ) :
    t ∣ (1 + t • B).det - 1 := by
  let P : Matrix (Fin m) (Fin m) (Polynomial ℤ) := Matrix.of fun i j =>
    Polynomial.C ((1 : Matrix (Fin m) (Fin m) ℤ) i j) +
      Polynomial.X * Polynomial.C (B i j)
  have heval (s : ℤ) : P.det.eval s = (1 + s • B).det := by
    change Polynomial.evalRingHom s P.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    change (P i j).eval s = (1 : Matrix (Fin m) (Fin m) ℤ) i j + s * B i j
    simp [P]
  have h := Polynomial.sub_dvd_eval_sub t 0 P.det
  simpa [heval] using h

/-- A submodule containing the columns of I+tB and v is the entire lattice
when det[v,Bv,...] divides t. This avoids finite fields, Smith normal form,
and genericity. No invertibility of I+tB is needed here. -/
theorem submodule_eq_top_of_krylov
    (B : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (t : ℤ)
    (L : Submodule ℤ (Fin m → ℤ))
    (hC : ∀ x, (1 + t • B) *ᵥ x ∈ L) (hv : v ∈ L)
    (hdiv : (krylov B v).det ∣ t) : L = ⊤ := by
  let C : Matrix (Fin m) (Fin m) ℤ := 1 + t • B
  obtain ⟨h, hh⟩ := parameter_dvd_det_sub_one B t
  have hd : C.det = 1 + t * h := by
    dsimp [C]
    linarith
  have hdmem (x : Fin m → ℤ) : C.det • x ∈ L := by
    simpa only [C, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
      using hC (C.adjugate *ᵥ x)
  have combine (x : Fin m → ℤ) (htx : t • x ∈ L) : x ∈ L := by
    have hmem := L.sub_mem (hdmem x) (L.smul_mem h htx)
    have hid : C.det • x - h • (t • x) = x := by
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hd]
      ring
    rwa [hid] at hmem
  have hB (x : Fin m → ℤ) (hx : x ∈ L) : B *ᵥ x ∈ L := by
    apply combine
    have hc := L.sub_mem (hC x) hx
    simpa only [add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_left] using hc
  have hpow (j : ℕ) : (B ^ j) *ᵥ v ∈ L := by
    induction j with
    | zero => simpa using hv
    | succ j ih => simpa [pow_succ', mulVec_mulVec] using hB ((B ^ j) *ᵥ v) ih
  have hW (x : Fin m → ℤ) : (krylov B v) *ᵥ x ∈ L := by
    rw [mulVec_eq_sum]
    apply L.sum_mem
    intro j _
    change (MulOpposite.op (x j)) • ((B ^ j.val) *ᵥ v) ∈ L
    simpa only [op_smul_eq_smul] using L.smul_mem (x j) (hpow j.val)
  have hD (x : Fin m → ℤ) : (krylov B v).det • x ∈ L := by
    simpa only [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
      using hW ((krylov B v).adjugate *ᵥ x)
  apply top_unique
  intro x _
  apply combine
  obtain ⟨s, hs⟩ := hdiv
  simpa [hs, mul_smul, mul_comm] using L.smul_mem s (hD x)

/-- The actual row matrix, with its required minus sign. -/
def rowMatrix (B : Matrix (Fin m) (Fin m) ℤ) (t : ℤ) :
    Matrix (Fin m) ((Fin m) ⊕ Unit) ℤ :=
  Matrix.fromCols (1 + t • B) (Matrix.of fun i (_ : Unit) => -t * (B *ᵥ (fun _ => 1)) i)

/-- Primitivity stated as surjectivity of the integer column map. -/
theorem rowMatrix_surjective
    (B : Matrix (Fin m) (Fin m) ℤ) (t : ℤ)
    (hdiv : (krylov B (fun _ => 1)).det ∣ t) :
    Function.Surjective ((rowMatrix B t).mulVecLin) := by
  let R := rowMatrix B t
  let L := LinearMap.range R.mulVecLin
  have hC (x : Fin m → ℤ) : (1 + t • B) *ᵥ x ∈ L := by
    refine ⟨Sum.elim x (fun _ => 0), ?_⟩
    change (rowMatrix B t) *ᵥ (Sum.elim x (fun _ => 0)) = _
    rw [rowMatrix, fromCols_mulVec_sumElim]
    rw [show (fun _ : Unit => (0 : ℤ)) = 0 from rfl, mulVec_zero, add_zero]
  have hv : (fun _ : Fin m => (1 : ℤ)) ∈ L := by
    refine ⟨Sum.elim (fun _ => 1) (fun _ => 1), ?_⟩
    change (rowMatrix B t) *ᵥ (Sum.elim (fun _ => 1) (fun _ => 1)) = _
    rw [rowMatrix, fromCols_mulVec_sumElim, add_mulVec, one_mulVec, smul_mulVec]
    ext i
    simp [Matrix.mulVec, dotProduct]
  have htop : L = ⊤ := submodule_eq_top_of_krylov B _ t L hC hv hdiv
  exact LinearMap.range_eq_top.mp htop

/-- Integral right inverses imply saturation of the rational row space. -/
theorem integral_coefficients_of_right_inverse
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (R : Matrix ι κ ℤ) (T : Matrix κ ι ℤ) (hRT : R * T = 1)
    (z : ι → ℚ) (u : κ → ℤ)
    (hu : (R.map (Int.castRingHom ℚ)).transpose *ᵥ z = fun j => (u j : ℚ)) :
    ∃ v : ι → ℤ, (fun i => (v i : ℚ)) = z := by
  refine ⟨T.transpose *ᵥ u, ?_⟩
  have hm : (R.map (Int.castRingHom ℚ)) * (T.map (Int.castRingHom ℚ)) = 1 := by
    rw [← Matrix.map_mul, hRT]
    simp
  change (Int.castRingHom ℚ) ∘ (T.transpose *ᵥ u) = z
  simp_rw [Function.comp_def, RingHom.map_mulVec]
  change (T.map (Int.castRingHom ℚ)).transpose *ᵥ (fun j => (u j : ℚ)) = z
  rw [← hu, mulVec_mulVec, ← transpose_mul, hm, transpose_one, one_mulVec]

/-- Choose preimages of the standard basis to obtain an integral right inverse. -/
theorem exists_right_inverse_of_surjective
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (R : Matrix ι κ ℤ) (hsurj : Function.Surjective R.mulVecLin) :
    ∃ T : Matrix κ ι ℤ, R * T = 1 := by
  classical
  choose f hf using fun i : ι => hsurj (Pi.single i 1)
  refine ⟨Matrix.of (fun j i => f i j), ?_⟩
  ext i j
  change (R *ᵥ f j) i = (1 : Matrix ι ι ℤ) i j
  simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using congrFun (hf j) i

/-- The primitive-progression lemma gives saturation, not merely a nonzero normal. -/
theorem rowMatrix_integral_coefficients
    (B : Matrix (Fin m) (Fin m) ℤ) (t : ℤ)
    (hdiv : (krylov B (fun _ => 1)).det ∣ t)
    (z : Fin m → ℚ) (u : (Fin m) ⊕ Unit → ℤ)
    (hu : ((rowMatrix B t).map (Int.castRingHom ℚ)).transpose *ᵥ z =
      fun j => (u j : ℚ)) :
    ∃ v : Fin m → ℤ, (fun i => (v i : ℚ)) = z := by
  obtain ⟨T, hT⟩ := exists_right_inverse_of_surjective (rowMatrix B t)
    (rowMatrix_surjective B t hdiv)
  exact integral_coefficients_of_right_inverse (rowMatrix B t) T hT z u hu

/-- The needed leading-cofactor limits are just continuity at s=0, where s=1/t.
This avoids proving degrees of determinant polynomials or using Neumann series. -/
theorem normalized_cofactor_limit (B : Matrix (Fin m) (Fin m) ℝ) :
    Filter.Tendsto
      (fun s : ℝ =>
        (((B + s • (1 : Matrix (Fin m) (Fin m) ℝ)).adjugate *ᵥ
            (B *ᵥ (fun _ => 1))), (B + s • (1 : Matrix (Fin m) (Fin m) ℝ)).det))
      (nhds 0) (nhds (B.det • (fun _ => (1 : ℝ)), B.det)) := by
  have hE : Continuous (fun s : ℝ => B + s • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
    fun_prop
  have hc : Continuous (fun s : ℝ =>
      (((B + s • (1 : Matrix (Fin m) (Fin m) ℝ)).adjugate *ᵥ
          (B *ᵥ (fun _ => 1))), (B + s • (1 : Matrix (Fin m) (Fin m) ℝ)).det)) :=
    (hE.matrix_adjugate.matrix_mulVec continuous_const).prodMk hE.matrix_det
  simpa [mulVec_mulVec, adjugate_mul, smul_mulVec] using hc.continuousAt.tendsto (x := 0)


end Erdos1Counterexample
