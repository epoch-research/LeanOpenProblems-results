import FormalConjecturesUtil
import Submission.CoordinateKoszul

/-! # Transition determinants of systems of parameters

An elementary comparison of determinants via Koszul rows and adjugates.  The
comparison is useful in the local Bézoutian construction of separators.
-/

namespace Erdos1083.Jets

open Matrix
section Comparison
variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]

/-- The span of the elementary commutativity relations between the entries of `x`. -/
def koszulRows (x : ι → R) : Submodule R (ι → R) :=
  Submodule.span R {r | ∃ i j : ι, r = x j • Pi.single i 1 - x i • Pi.single j 1}

private theorem cofactor_cross_zero (M : Matrix ι ι R) (x : ι → R) (a i j : ι)
    (hz : ∀ b, b ≠ a → (M *ᵥ x) b = 0) :
    x j * M.adjugate i a - x i * M.adjugate j a = 0 := by
  let T := M.updateRow a (Pi.single j 1)
  have hT : T *ᵥ x = Pi.single a (x j) := by
    ext b
    by_cases hb : b = a
    · subst b
      simp [T, Matrix.mulVec, dotProduct, Pi.single_apply]
    · simpa [Matrix.mulVec, T, Matrix.updateRow_ne hb, Pi.single_eq_of_ne hb] using hz b hb
  have h := congrArg (fun v => T.adjugate *ᵥ v) hT
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_single] at h
  have hp := congrFun h i
  simpa [T, Matrix.adjugate_apply, Matrix.col, Pi.smul_apply, mul_comm, sub_eq_zero] using hp.symm

private theorem det_koszul_row (M : Matrix ι ι R) (x : ι → R) (a : ι)
    (hz : ∀ b, b ≠ a → (M *ᵥ x) b = 0) (g : ι → R) (hg : g ∈ koszulRows x) :
    (M.updateRow a g).det = 0 := by
  change g ∈ Submodule.span R _ at hg
  rw [← Matrix.cramer_transpose_apply]
  induction hg using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,j,rfl⟩ := hw
    rw [map_sub, map_smul, map_smul]
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
      ← Matrix.adjugate_apply] using cofactor_cross_zero M x a i j hz
  | zero => simp
  | add u v _ _ hu hv => simp [hu,hv]
  | smul c v _ hv => simp [hv]

/-- If two matrices annihilate `x` and their corresponding rows differ by
Koszul relations of `x`, their determinants are equal. -/
theorem det_eq_of_koszul_rows (M D : Matrix ι ι R) (x : ι → R)
    (hM : M *ᵥ x = 0) (hD : D *ᵥ x = 0) (hdiff : ∀ a, M a - D a ∈ koszulRows x) :
    M.det = D.det := by
  classical
  let mix (U : Finset ι) : Matrix ι ι R := Matrix.of fun i => if i ∈ U then M i else D i
  have hmix (U : Finset ι) (b : ι) : (mix U *ᵥ x) b = 0 := by
    simp only [Matrix.mulVec, mix, Matrix.of_apply]
    split
    · exact congrFun hM b
    · exact congrFun hD b
  have h (U : Finset ι) : (mix U).det = D.det := by
    induction U using Finset.induction_on with
    | empty => simp [mix]; rfl
    | @insert a U ha ih =>
      have e : mix (insert a U) = (mix U).updateRow a (M a) := by
        ext i j
        by_cases hai : i = a
        · subst i; simp [mix]
        · simp [mix, hai]
      have ea : (mix U).updateRow a (D a) = mix U := by
        have : D a = mix U a := by change D a = if a ∈ U then M a else D a; simp [ha]
        rw [this, Matrix.updateRow_eq_self]
      have hz := det_koszul_row (mix U) x a (fun b _ => hmix U b) _ (hdiff a)
      rw [← Matrix.cramer_transpose_apply, map_sub] at hz
      rw [Pi.sub_apply, sub_eq_zero, Matrix.cramer_transpose_apply, Matrix.cramer_transpose_apply, ea] at hz
      exact e ▸ hz.trans ih
  have hu : mix Finset.univ = M := by ext i j; simp [mix]
  exact hu ▸ h Finset.univ

omit [Fintype ι] in
theorem map_mem_koszulRows (φ : R →+* S) (x g : ι → R) (hg : g ∈ koszulRows x) :
    φ ∘ g ∈ koszulRows (φ ∘ x) := by
  change g ∈ Submodule.span R _ at hg
  induction hg using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,j,rfl⟩ := hw
    apply Submodule.subset_span
    refine ⟨i,j,?_⟩
    ext k
    simp [Pi.single_apply, mul_ite, apply_ite φ]
  | zero =>
    have h0 : φ ∘ (0 : ι → R) = 0 := by ext; simp
    rw [h0]; exact (koszulRows (φ ∘ x)).zero_mem
  | add u v _ _ hu hv =>
    convert (koszulRows (φ ∘ x)).add_mem hu hv using 1
    ext i; simp
  | smul c v _ hv =>
    convert (koszulRows (φ ∘ x)).smul_mem (φ c) hv using 1
    ext i; simp

/-- Transition determinants agree after reduction modulo an ideal containing
all parameters `M *ᵥ x`, provided the syzygies of `x` are Koszul-generated. -/
theorem map_det_eq_of_parameter_system (φ : R →+* S) (x : ι → R) (M D : Matrix ι ι R)
    (hM : ∀ i, φ ((M *ᵥ x) i) = 0) (hMD : M *ᵥ x = D *ᵥ x)
    (hs : ∀ g : ι → R, g ⬝ᵥ x = 0 → g ∈ koszulRows x) :
    φ M.det = φ D.det := by
  rw [φ.map_det, φ.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  refine det_eq_of_koszul_rows _ _ (φ ∘ x) ?_ ?_ ?_
  · ext i; simpa [← φ.map_mulVec] using hM i
  · ext i; simpa [← φ.map_mulVec, ← hMD] using hM i
  · intro i
    have hrow : (M i - D i) ⬝ᵥ x = 0 := by
      rw [sub_dotProduct, sub_eq_zero]
      exact congrFun hMD i
    have he : φ ∘ (M i - D i) = M.map (⇑φ) i - D.map (⇑φ) i := by ext j; simp
    exact he ▸ map_mem_koszulRows φ x (M i - D i) (hs _ hrow)

end Comparison

section Socle
open MvPolynomial
variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
local notation "P" => MvPolynomial ι k

/-- A rectangular monomial ideal of (potentially different) powers of the variables. -/
noncomputable def powerBox (e : ι → ℕ) : Ideal P := Ideal.span (Set.range (fun i => X (R:=k) i ^ (e i + 1)))

/-- Nonzero constant coefficients survive multiplication by the upper-right corner
monomial in the quotient by the rectangular powers. -/
theorem corner_mul_not_mem_powerBox (e : ι → ℕ) (v : P) (hv : constantCoeff v ≠ 0) :
    v * ∏ i, X i ^ e i ∉ powerBox e := by
  classical
  let τ : ι →₀ ℕ := ∑ i, Finsupp.single i (e i)
  have hτ (i : ι) : τ i = e i := by simp [τ, Finsupp.single_apply]
  have he : ∏ i, (X i ^ e i : P) = monomial τ 1 := by
    simp_rw [X_pow_eq_monomial]
    exact (monomial_sum_one _ _).symm
  let U : Set (ι →₀ ℕ) := Set.range fun i => Finsupp.single i (e i + 1)
  have hU : powerBox (k:=k) e = Ideal.span ((fun p => monomial p (1:k)) '' U) := by
    unfold powerBox U
    simp_rw [X_pow_eq_monomial]
    rw [← Set.range_comp]
    rfl
  rw [hU, he, mem_ideal_span_monomial_image]
  intro h
  have hmem : τ ∈ (v * monomial τ 1).support := by
    rw [mem_support_iff]
    simpa [constantCoeff_eq] using (show coeff ((0 : ι →₀ ℕ) + τ) (v * monomial τ 1) ≠ 0 by
      rw [coeff_mul_monomial, mul_one]
      exact hv)
  obtain ⟨p,⟨i,rfl⟩,hi⟩ := h τ hmem
  have := hi i
  simp [hτ] at this

/-- In any ring, if `C *ᵥ f` is zero modulo `J`, then `det C` annihilates each entry
of `f` modulo `J`. -/
theorem det_mul_entry_mem {R : Type*} [CommRing R] (C : Matrix ι ι R) (f : ι → R)
    (J : Ideal R) (hJ : ∀ i, (C *ᵥ f) i ∈ J) (i : ι) : C.det * f i ∈ J := by
  have hh : ∑ j, C.adjugate i j * (C *ᵥ f) j ∈ J :=
    J.sum_mem fun j _ => J.mul_mem_left _ (hJ j)
  change (C.adjugate *ᵥ (C *ᵥ f)) i ∈ J at hh
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hh

/-- An elementary form of the CI socle lemma before localization. Suppose the
equations `fᵢ` decompose in the maximal ideal at the origin as `f = A X`, and
the localization of `(f)` at the origin contains powers of all coordinates
(as witnessed by `hisol`). Then `det A` is nonzero in this local algebra:
no polynomial nonzero at the origin can clear it into `(f)`.
-/
theorem transition_det_survives (f : ι → P) (A : Matrix ι ι P)
    (hf : A *ᵥ X = f)
    (hisol : ∀ i, ∃ (e : ℕ) (u : P), constantCoeff u ≠ 0 ∧
      u * X i ^ (e + 1) ∈ Ideal.span (Set.range f))
    (v : P) (hv : constantCoeff v ≠ 0) : v * A.det ∉ Ideal.span (Set.range f) := by
  classical
  have hs (g : ι → P) (hg : g ⬝ᵥ X = 0) : g ∈ koszulRows X := by
    apply (Submodule.span_le.mpr (fun w hw => ?_) : coordinateKoszulSpan ι k ≤ koszulRows X) (coordinateSyzygy_mem_span g hg)
    obtain ⟨⟨i,j⟩,rfl⟩ := hw
    exact Submodule.subset_span ⟨i,j,rfl⟩
  choose e u hu he using hisol
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (he i)
  let C : Matrix ι ι P := Matrix.of c
  let J := powerBox (k:=k) e
  let φ := Ideal.Quotient.mk J
  let D : Matrix ι ι P := Matrix.diagonal fun i => u i * X i ^ e i
  have hC (i : ι) : (C *ᵥ f) i = u i * X i ^ (e i + 1) := by exact hc i
  have hJ (i : ι) : (C *ᵥ f) i ∈ J := by
    rw [hC]
    apply J.mul_mem_left
    exact Ideal.subset_span (Set.mem_range_self i)
  have hCA : (C * A) *ᵥ X = D *ᵥ X := by
    rw [← mulVec_mulVec, hf]
    funext i
    rw [hC]
    simp [D, Matrix.mulVec_diagonal, pow_succ, mul_assoc]
  have hdet := map_det_eq_of_parameter_system φ (X : ι → P) (C * A) D
    (fun i => (Ideal.Quotient.eq_zero_iff_mem).mpr (by simpa [← mulVec_mulVec, hf] using hJ i)) hCA hs
  intro hbad
  obtain ⟨t,ht⟩ := Ideal.mem_span_range_iff_exists_fun.mp hbad
  have hvca : v * (C * A).det ∈ J := by
    rw [Matrix.det_mul, mul_left_comm v, ← ht, Finset.mul_sum]
    exact J.sum_mem fun i _ => by
      rw [mul_left_comm]
      exact J.mul_mem_left _ (det_mul_entry_mem C f J hJ i)
  have hD : v * D.det ∈ J := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    change φ (v * D.det) = 0
    rw [map_mul, ← hdet, ← map_mul]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hvca
  rw [show D.det = (∏ i, u i) * (∏ i, X i ^ e i) by simp [D, Finset.prod_mul_distrib], ← mul_assoc] at hD
  exact corner_mul_not_mem_powerBox e _ (by rw [map_mul, map_prod]; exact mul_ne_zero hv (Finset.prod_ne_zero_iff.mpr (fun i _ => hu i))) hD

end Socle

section Separation
open MvPolynomial
variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
local notation "P" => MvPolynomial ι k

/-- Contraction to polynomials of the ideal at the origin. No construction of
fractions is needed for the separation argument. -/
noncomputable def originSaturation (I : Ideal P) : Ideal P where
  carrier := {p | ∃ u : P, constantCoeff u ≠ 0 ∧ u * p ∈ I}
  zero_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro p q ⟨u,hu,hp⟩ ⟨v,hv,hq⟩
    refine ⟨u*v, by simpa using mul_ne_zero hu hv, ?_⟩
    have hyd : (u*v)*(p+q) = v*(u*p) + u*(v*q) := by ring
    rw [hyd]; exact I.add_mem (I.mul_mem_left _ hp) (I.mul_mem_left _ hq)
  smul_mem' := by
    rintro a p ⟨u,hu,hp⟩
    exact ⟨u,hu,by rw [smul_eq_mul, mul_left_comm]; exact I.mul_mem_left _ hp⟩

/-- A dual functional on the coefficients of the Bézoutian distinguishes the
origin from *every* other common zero of the equations (including any positive-
dimensional components). `F q` is the divided-difference matrix evaluated at
`X=q`; only the standard difference identity is required. -/
theorem exists_separator_functional (f : ι → P) (F : (ι → k) → Matrix ι ι P)
    (hF : ∀ q, F q *ᵥ (fun j => C (q j) - X j) = fun i => C (eval q (f i)) - f i)
    (hf : ∀ i, eval 0 (f i) = 0)
    (hisol : ∀ i, ∃ (e : ℕ) (u : P), constantCoeff u ≠ 0 ∧
      u * X i ^ (e+1) ∈ Ideal.span (Set.range f)) :
    ∃ L : P →ₗ[k] k, L (F 0).det = 1 ∧
      ∀ q : ι → k, q ≠ 0 → (∀ i, eval q (f i) = 0) → L (F q).det = 0 := by
  classical
  let I := Ideal.span (Set.range f)
  let J := originSaturation I
  have h0 : F 0 *ᵥ X = f := by
    have h0F := hF 0
    have e : (fun j => C ((0 : ι → k) j) - X (R:=k) j) = -X := by ext1 j; simp
    rw [e, Matrix.mulVec_neg] at h0F
    ext1 i
    have := congrFun h0F i
    change (-(F 0 *ᵥ X)) i = C (eval 0 (f i)) - f i at this
    rw [hf i] at this
    simpa using this
  have hn : (F 0).det ∉ J := by
    rintro ⟨u,hu,hi⟩
    exact transition_det_survives f (F 0) h0 hisol u hu hi
  let π := (Ideal.Quotient.mkₐ k J).toLinearMap
  have hp : π (F 0).det ≠ 0 := (Ideal.Quotient.eq_zero_iff_mem).not.mpr hn
  obtain ⟨ell,hell⟩ := Module.Projective.exists_dual_eq_one k hp
  refine ⟨ell.comp π, hell, ?_⟩
  intro q hq hz
  obtain ⟨j,hj⟩ : ∃ j, q j ≠ 0 := by contrapose! hq; exact funext hq
  let v : ι → P := fun i => C (q i) - X i
  have hIv (i : ι) : (F q *ᵥ v) i ∈ I := by
    have := congrFun (hF q) i
    change (F q *ᵥ (fun j => C (q j) - X j)) i = C (eval q (f i)) - f i at this
    rw [hz i, map_zero, zero_sub] at this
    change (F q *ᵥ (fun j => C (q j) - X j)) i ∈ I
    rw [this]; exact I.neg_mem (Ideal.subset_span (Set.mem_range_self _))
  have hj' : constantCoeff (v j) ≠ 0 := by simpa [v] using hj
  have hvan : (F q).det ∈ J :=
    ⟨v j, hj', by rw [mul_comm]; exact det_mul_entry_mem (F q) v I hIv j⟩
  have hp' : π (F q).det = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hvan
  simp [LinearMap.comp_apply, hp']

end Separation
end Erdos1083.Jets
