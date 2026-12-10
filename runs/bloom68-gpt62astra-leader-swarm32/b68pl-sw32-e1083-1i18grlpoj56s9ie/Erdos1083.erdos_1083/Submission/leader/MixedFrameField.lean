import Submission.CayleyTangent
import Submission.PrimeBaseChange

/-! # The generic frame field remains independent over the physical generic point

For a horizontal prime in physical coordinates, `ker(eval_x)` over the frame field is
obtained from the constant-field ideal just by extending coefficients. Consequently the
coordinates of `x` and the original frame field are linearly disjoint. This proves algebraic
independence of the Cayley parameters also over the constant-data function field.
-/

open Matrix Module MvPolynomial Set
open scoped Matrix

noncomputable section
namespace Erdos1083.MixedFrameField

variable {k E Ω σ : Type*} [Field k] [Field E] [Field Ω] [Algebra k E] [Algebra E Ω] [Algebra k Ω] [IsScalarTower k E Ω]

/-- Factor coordinate rational functions as quotients with nonvanishing denominator. -/
private lemma repr_fraction (x : σ → Ω) (p : IntermediateField.adjoin k (range x)) :
    ∃ g h : MvPolynomial σ k, aeval x h ≠ 0 ∧ (p : Ω) * aeval x h = aeval x g := by
  obtain ⟨g,h,hh⟩ := (IntermediateField.mem_adjoin_range_iff k x p).mp p.property
  by_cases h0 : aeval x h = 0
  · exact ⟨0,1,by simp,by simp [hh,h0]⟩
  · exact ⟨g,h,h0,(eq_div_iff h0).mp hh⟩

/-- Linear disjointness at a constant-coefficient component, in the actual common field. -/
theorem linearlyDisjoint_of_ker_eq_map (x : σ → Ω) (I : Ideal (MvPolynomial σ k))
    (hI : RingHom.ker (aeval (R:=E) x).toRingHom = I.map (BaseChange.newCoeffs E)) :
    (IntermediateField.adjoin k (range x)).LinearDisjoint E := by
  classical
  let W := IntermediateField.adjoin k (range x)
  let b := Module.Free.chooseBasis k E
  apply IntermediateField.LinearDisjoint.of_basis_right' b
  apply linearIndependent_iff'.mpr
  intro S c hsum j hj
  choose r s hs hrs using fun i => repr_fraction x (c i)
  let H : Ω := ∏ i ∈ S, aeval x (s i)
  have hn : H ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hs i)
  let g i := r i * ∏ a ∈ S.erase i, s a
  have hg i (hi : i ∈ S) : aeval x (g i) = (c i : Ω) * H := by
    simp only [g, map_mul, map_prod, ← hrs i]; rw [mul_assoc, Finset.mul_prod_erase S (fun i => aeval x (s i)) hi]
  let G := ∑ i ∈ S, b i • BaseChange.newCoeffs E (g i)
  have hG : G ∈ I.map (BaseChange.newCoeffs E) := by
    rw [← hI]; change aeval (R:=E) x G = 0
    simp only [G, map_sum, ← MvPolynomial.C_mul', map_mul, aeval_C, BaseChange.newCoeffs, aeval_map_algebraMap]
    calc ∑ i ∈ S, (algebraMap E Ω) (b i) * (aeval x) (g i)
          = H * ∑ i ∈ S, (c i : Ω) * algebraMap E Ω (b i) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; rw [hg _ hi]; ring
         _ = 0 := by
              have he : (∑ i ∈ S, (c i : Ω) * algebraMap E Ω (b i)) = 0 := hsum
              simp [he]
  have hpart : g j ∈ I := by
    have ha := BaseChange.part_mem_of_mem_map (b.coord j) hG
    simpa [G, BaseChange.part_smul_map, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hj,
      Finset.sum_ite_eq] using ha
  have hval := Ideal.mem_map_of_mem (BaseChange.newCoeffs E) hpart
  rw [←hI] at hval
  change aeval x (BaseChange.newCoeffs E (g j)) = 0 at hval
  rw [BaseChange.newCoeffs, aeval_map_algebraMap, hg j hj] at hval
  exact Subtype.ext ((mul_eq_zero.mp hval).resolve_right hn)

private lemma independent_iff_monomial_linearIndependent {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    (u : ι → L) : AlgebraicIndependent K u ↔
      LinearIndependent K (fun m : ι →₀ ℕ => m.prod fun j p => u j ^ p) := by
  constructor
  · intro h
    have hi := (MvPolynomial.basisMonomials ι K).linearIndependent.map' (aeval u).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp h))
    simpa [coe_basisMonomials,Function.comp_def, aeval_monomial] using hi
  · intro h
    apply algebraicIndependent_iff.mpr; intro p hp
    have hs : ∑ i ∈ p.support, p.coeff i • (i.prod fun j e => u j ^ e) = 0 := by
      rw [← p.support_sum_monomial_coeff] at hp
      simpa only [map_sum, aeval_monomial, Algebra.smul_def] using hp
    have hz := linearIndependent_iff'.mp h _ _ hs
    exact MvPolynomial.ext_iff.mpr fun m => by
      by_cases hm : m ∈ p.support
      · simpa using hz m hm
      · simpa using MvPolynomial.notMem_support_iff.mp hm

/-- Algebraic independence survives after adjoining a linearly disjoint constant-data field. -/
theorem independent_over_disjoint {ι : Type*} (W : IntermediateField k Ω) (h : W.LinearDisjoint E)
    (u : ι → E) (hu : AlgebraicIndependent k u) :
    AlgebraicIndependent W (algebraMap E Ω ∘ u) := by
  rw [independent_iff_monomial_linearIndependent] at hu ⊢
  simpa only [Function.comp_def, map_finsuppProd, map_pow] using h.linearIndependent_right' hu

/-- The Cayley variables can be used over the constant-data generic tangent's field,
not merely over the ground constants. -/
theorem independent_of_ker_eq_map {ι : Type*} (x : σ → Ω) (I : Ideal (MvPolynomial σ k))
    (hI : RingHom.ker (aeval (R:=E) x).toRingHom = I.map (BaseChange.newCoeffs E))
    (u : ι → E) (hu : AlgebraicIndependent k u) :
    AlgebraicIndependent (IntermediateField.adjoin k (range x)) (algebraMap E Ω ∘ u) :=
  independent_over_disjoint _ (linearlyDisjoint_of_ker_eq_map x I hI) u hu

/-- One signed representative of the Cayley chart; postcomposition by a fixed coordinate
sign matrix is unnecessary even after extending the field. -/
def signedCayley {F : Type} [Field F] {d : ℕ} (t : Fin d) (sgn : F) (u : CayleyCenter.Edge d → F) :
    Matrix (Fin d) (Fin d) F := CayleyCenter.cayley u * Matrix.diagonal (fun i => if i = t then sgn else 1)

section Signed
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {d : ℕ}

/-- Canonical signed generic Cayley matrix: importantly the *same formula* for every
ground field over which the skew coefficients are independent. -/
theorem signedCayley_spec (t : Fin d) (sgn : F) (hs : sgn = 1 ∨ sgn = -1) (u : CayleyCenter.Edge d → F)
    (hu : AlgebraicIndependent K u) :
    (signedCayley t sgn u)ᵀ * signedCayley t sgn u = 1 ∧ (signedCayley t sgn u).det = sgn ∧
      CayleyTangent.NoSmallCenter K (signedCayley t sgn u) := by
  let w (i : Fin d) := if i = t then sgn else 1
  let S := Matrix.diagonal w
  have hS : Sᵀ * S = 1 := by
    ext i j; simp only [S, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    by_cases h : i=j
    · subst j; by_cases he : i=t <;> rcases hs with rfl|rfl <;> simp [w, he]
    · simp [h]
  have hdetS : S.det = sgn := by simp [S, Matrix.det_diagonal, w]
  obtain ⟨_,ho,hd⟩ := CayleyCenter.cayley_facts u hu
  change ((CayleyCenter.cayley u * S)ᵀ * (CayleyCenter.cayley u * S) = 1) ∧
    (CayleyCenter.cayley u * S).det = sgn ∧ CayleyTangent.NoSmallCenter K (CayleyCenter.cayley u * S)
  refine ⟨by rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc (CayleyCenter.cayley u)ᵀ, ho, one_mul, hS],
    by rw [Matrix.det_mul,hd,hdetS,one_mul], ?_⟩
  intro W hW x y hxW hyW hx hy
  have hxS : S *ᵥ x ≠ 0 := by
    intro he; apply hx; have h := congrArg (fun v => Sᵀ *ᵥ v) he
    simpa [Matrix.mulVec_mulVec, hS] using h
  apply not_lt_of_ge (CayleyCenter.trdeg_of_cayley_collision u hu W _ y ?_ hyW hxS
    (by simpa [Matrix.mulVec_mulVec] using hy)) hW
  intro i
  have hsw (i : Fin d) : w i ∈ W := by by_cases he : i=t <;> rcases hs with rfl|rfl <;> simp [w, he]
  simpa [S, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul] using W.mul_mem (hsw i) (hxW i)

omit [CharZero F] in
/-- Signed Cayley commutes with every embedding of the generic skew-coefficient field. -/
theorem map_signedCayley {L : Type} [Field L] (f : F →+* L) (t : Fin d) (sgn : F) (u : CayleyCenter.Edge d → F)
    (hu : AlgebraicIndependent K u) :
    f.mapMatrix (signedCayley t sgn u) = signedCayley t (f sgn) (f ∘ u) := by
  let A := 1 + CayleyCenter.skew u
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (CayleyCenter.det_skew_add_ne_zero u hu)
  have hInv : f.mapMatrix A⁻¹ = (f.mapMatrix A)⁻¹ := by
    symm; apply Matrix.inv_eq_right_inv; rw [← map_mul, Matrix.mul_nonsing_inv A hunit, map_one]
  simp only [signedCayley, CayleyCenter.cayley, map_mul, map_sub, map_one, CayleyCenter.map_skew]
  have hInv' : f.mapMatrix (1 + CayleyCenter.skew u)⁻¹ = (1 + CayleyCenter.skew (f ∘ u))⁻¹ := by
    rw [hInv]; change (f.mapMatrix (1+CayleyCenter.skew u))⁻¹ = _; rw [map_add, map_one,CayleyCenter.map_skew]
  rw [hInv']; congr 1
  ext i j; by_cases h : i=j
  · subst j; by_cases he : i=t <;> simp [RingHom.mapMatrix_apply,he]
  · simp [RingHom.mapMatrix_apply,h]
end Signed

section Mixed
variable {K F L σ : Type} [Field K] [Field F] [Field L] [CharZero L] [Algebra K F]
  [Algebra F L] [Algebra K L] [IsScalarTower K F L] {d : ℕ}

/-- Combined generic field-mixing certificate in the format needed after horizontal
ideal descent. The original frame in `F` simply maps (entrywise) into the point field `L`. -/
theorem signedCayley_spec_of_ker_eq_map (x : σ → L) (I : Ideal (MvPolynomial σ K))
    (hx : RingHom.ker (aeval (R:=F) x).toRingHom = I.map (BaseChange.newCoeffs F))
    (t : Fin d) (sgn : F) (hs : sgn = 1 ∨ sgn = -1) (u : CayleyCenter.Edge d → F) (hu : AlgebraicIndependent K u) :
    let U := (algebraMap F L).mapMatrix (signedCayley t sgn u)
    Uᵀ * U = 1 ∧ U.det = algebraMap F L sgn ∧ CayleyTangent.NoSmallCenter (IntermediateField.adjoin K (range x)) U := by
  dsimp only
  rw [map_signedCayley _ _ _ _ hu]
  apply signedCayley_spec _ _ _ _ (independent_of_ker_eq_map x I hx u hu)
  rcases hs with rfl|rfl <;> simp
end Mixed

end Erdos1083.MixedFrameField
