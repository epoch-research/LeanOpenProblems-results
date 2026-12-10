import Mathlib

/-! Extending a derivation to coordinates of a moving algebraic frame.
The coefficient-field derivative is separated from the polynomial velocity field, so
that weighted-degree loss and differentiation after specialization can be controlled. -/

namespace Erdos1083.FrameDerivation

open MvPolynomial

noncomputable section

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- The linear map extending a derivation coefficient by coefficient. -/
def onCoeffs (d : Derivation k K K) : MvPolynomial σ K →ₗ[k] MvPolynomial σ K :=
  (AddMonoidAlgebra.coeffLinearEquiv k).symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap d.toLinearMap
    ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

@[simp] theorem coeff_onCoeffs (d : Derivation k K K) (m : σ →₀ ℕ) (p : MvPolynomial σ K) :
    coeff m (onCoeffs d p) = d (coeff m p) := rfl

@[simp] theorem onCoeffs_monomial (d : Derivation k K K) (m : σ →₀ ℕ) (a : K) :
    onCoeffs d (monomial m a) = monomial m (d a) := by
  classical
  ext s
  by_cases h : m = s <;> simp [h, coeff_monomial]

@[simp] theorem onCoeffs_one (d : Derivation k K K) :
    onCoeffs d (1 : MvPolynomial σ K) = 0 := by
  rw [MvPolynomial.one_def, onCoeffs_monomial, d.map_one_eq_zero, map_zero]

theorem onCoeffs_leibniz (d : Derivation k K K) (p q : MvPolynomial σ K) :
    onCoeffs d (p * q) = p • onCoeffs d q + q • onCoeffs d p := by
  simp only [smul_eq_mul]
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [add_mul, map_add, map_add, add_mul, mul_add, hp, hp']; abel
  | monomial m a =>
    induction q using MvPolynomial.induction_on' with
    | add q q' hq hq' => rw [mul_add, map_add, map_add, mul_add, add_mul, hq, hq']; abel
    | monomial n b =>
      simp only [monomial_mul, onCoeffs_monomial, d.leibniz, smul_eq_mul, map_add]
      rw [add_comm n m]

/-- The extension fixing all polynomial variables. -/
def coeffDer (d : Derivation k K K) : Derivation k (MvPolynomial σ K) (MvPolynomial σ K) where
  toLinearMap := onCoeffs d
  map_one_eq_zero' := onCoeffs_one d
  leibniz' := onCoeffs_leibniz d

@[simp] theorem coeffDer_apply (d : Derivation k K K) (p : MvPolynomial σ K) :
    coeffDer d p = onCoeffs d p := rfl

/-- Extend a derivation with specified polynomial velocities of every variable. -/
def lift (d : Derivation k K K) (v : σ → MvPolynomial σ K) :
    Derivation k (MvPolynomial σ K) (MvPolynomial σ K) :=
  coeffDer d + (mkDerivation K v).restrictScalars k

@[simp] theorem lift_C (d : Derivation k K K) (v : σ → MvPolynomial σ K) (a : K) :
    lift d v (C a) = C (d a) := by
  simp only [lift, Derivation.add_apply, coeffDer_apply, Derivation.restrictScalars_apply,
    derivation_C, add_zero]
  exact onCoeffs_monomial d 0 a

@[simp] theorem lift_X (d : Derivation k K K) (v : σ → MvPolynomial σ K) (i : σ) :
    lift d v (X i) = v i := by
  simp only [lift, Derivation.add_apply, coeffDer_apply, Derivation.restrictScalars_apply,
    mkDerivation_X]
  rw [X, onCoeffs_monomial, d.map_one_eq_zero, map_zero, zero_add]

/-- Chain rule under a possibly moving specialization into a `K`-algebra carrying its own
derivation. It suffices to check the compatibility of the vector fields on the coordinates. -/
theorem chain_rule {F : Type*} [Field F] [Algebra K F] [Algebra k F] [IsScalarTower k K F]
    (d : Derivation k K K) (d' : Derivation k F F)
    (hd : ∀ c : K, d' (algebraMap K F c) = algebraMap K F (d c))
    (v : σ → MvPolynomial σ K) (z : σ → F) (hz : ∀ i, d' (z i) = aeval z (v i))
    (p : MvPolynomial σ K) : aeval z (lift d v p) = d' (aeval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hd]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [Derivation.leibniz, smul_eq_mul, hz, hp]


/-- Each monomial in the derivative of a monomial loses one coordinate and gains one
monomial of the velocity in that coordinate. -/
theorem weight_mkDerivation_monomial_le (w : σ → ℕ) (v : σ → MvPolynomial σ K) (B : ℕ)
    (hv : ∀ i, weightedTotalDegree w (v i) ≤ w i + B)
    (a : σ →₀ ℕ) (c : K) (b : σ →₀ ℕ)
    (hb : b ∈ (mkDerivation K v (monomial a c)).support) :
    Finsupp.weight w b ≤ Finsupp.weight w a + B := by
  classical
  rw [mkDerivation_monomial] at hb
  have hs := MvPolynomial.support_smul hb
  obtain ⟨i, hi, hb⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
  change b ∈ ((monomial (a - Finsupp.single i 1) (a i : K)) * v i).support at hb
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hb)
  have ha : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.mpr <| by
    have := Finsupp.mem_support_iff.mp hi
    omega
  have hb1 : b₁ = a - Finsupp.single i 1 := Finset.mem_singleton.mp
    (MvPolynomial.support_monomial_subset hb₁)
  have H := congrArg (Finsupp.weight w) (tsub_add_cancel_of_le ha)
  simp only [map_add, Finsupp.weight_single, one_smul] at H
  have := (le_weightedTotalDegree w hb₂).trans (hv i)
  rw [map_add, hb1]
  omega

/-- A derivation prescribed by velocities of weight `≤ wᵢ+B` raises the weighted total
degree of every polynomial by at most `B`. No bound on coefficient-field derivatives is needed. -/
theorem weightedTotalDegree_lift (d : Derivation k K K) (w : σ → ℕ)
    (v : σ → MvPolynomial σ K) (B : ℕ) (hv : ∀ i, weightedTotalDegree w (v i) ≤ w i + B)
    (p : MvPolynomial σ K) :
    weightedTotalDegree w (lift d v p) ≤ weightedTotalDegree w p + B := by
  classical
  apply Finset.sup_le
  intro m hm
  rw [p.as_sum, map_sum] at hm
  obtain ⟨a, ha, hm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  simp only [lift, Derivation.add_apply, coeffDer_apply, onCoeffs_monomial,
    Derivation.restrictScalars_apply] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · have hma : m = a := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)
    exact hma ▸ le_trans (le_weightedTotalDegree w ha) (Nat.le_add_right ..)
  · exact (weight_mkDerivation_monomial_le w v B hv a _ m h).trans
      (Nat.add_le_add_right (le_weightedTotalDegree w ha) B)

end

end Erdos1083.FrameDerivation
