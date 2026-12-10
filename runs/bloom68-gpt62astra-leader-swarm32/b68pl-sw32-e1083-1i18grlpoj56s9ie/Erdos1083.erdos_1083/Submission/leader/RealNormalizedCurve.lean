import Submission.NormalizedPlaneModel
import Submission.ProjectionLower
import Submission.ModelArcData

/-!
# A real prime space curve as input to the physical arc interface

We work in the fraction field of the specified prime quotient. The first row of the
returned projection is a finite linear normalization; the second is primitive over
that normalization. The Hilbert bound controls the field degree of the first row.
In the degree-one case all real sites are on one affine line, including exceptional sites.
-/

namespace Erdos1083.RealNormalizedCurve

open Module MvPolynomial NormField ModelArcData ArcPlane

noncomputable section

abbrev FirstRows := Fin 1 → Fin 3 → ℝ

/-- The hypothesis is on the quotient ring, not on a previously supplied model. -/
abbrev QuotientBound (I : Ideal SpacePoly) (e : ℕ) : Prop := ∀ D,
  finrank ℝ ((restrictTotalDegree (Fin 3) ℝ D).map (Ideal.Quotient.mkₐ ℝ I).toLinearMap) ≤ e * (D + 1)

/-- All real sites of the ideal; no density of real points is assumed. -/
abbrev realSites (I : Ideal SpacePoly) : Set Space := {q | I ≤ RingHom.ker (aeval q)}

variable (I : Ideal SpacePoly) [I.IsPrime]

omit [I.IsPrime] in
/-- The generic-point equations are exactly the original ideal, including when its
real locus is empty. -/
theorem ker_fracCoord : RingHom.ker (aeval (R := ℝ) (fracCoord ℝ I)) = I := by
  ext p
  exact fracCoord_eval_eq_zero ℝ I p

/-- Literal compatibility of the physical arc membership condition with the ideal. -/
theorem onCurve_iff (q : Space) : OnCurve (fracCoord ℝ I) q ↔ q ∈ realSites I := by
  change (RingHom.ker (aeval (fracCoord ℝ I)) ≤ RingHom.ker (aeval q)) ↔ I ≤ RingHom.ker (aeval q)
  rw [ker_fracCoord]

omit [I.IsPrime] in
/-- Equality, degree by degree, of the two filtered Hilbert functions. -/
theorem finrank_fracCoord (D : ℕ) :
    finrank ℝ ((restrictTotalDegree (Fin 3) ℝ D).map (aeval (fracCoord ℝ I)).toLinearMap) =
      finrank ℝ ((restrictTotalDegree (Fin 3) ℝ D).map (Ideal.Quotient.mkₐ ℝ I).toLinearMap) := by
  have h := (BezoutCut.hilb_ker_eq (aeval (fracCoord ℝ I) : SpacePoly →ₐ[ℝ] funcField ℝ I) D).symm
  rw [ker_fracCoord] at h
  exact h

theorem hilbertBound_fracCoord {e : ℕ} (hH : QuotientBound I e) : HilbertBound (fracCoord ℝ I) e :=
  fun D ↦ (finrank_fracCoord I D).le.trans (hH D)

/-- The normalized extension degree associated to a particular first row. -/
abbrev firstField (c : FirstRows) := base ℝ (linParam c (fracCoord ℝ I))

abbrev projectionDegree (c : FirstRows) : ℕ := finrank (firstField I c) (funcField ℝ I)

/-- Use the singleton case of simultaneous normalization, with the **exact**
one-row arity determined by the dimension of the quotient. -/
theorem exists_finite_projection (hd : (Algebra.trdeg ℝ (SpacePoly ⧸ I)).toNat = 1) :
    ∃ c : FirstRows, FiniteProjection c (fracCoord ℝ I) := by
  obtain ⟨r, _, c, hc⟩ := exists_simultaneous_primes (fun _ : Unit ↦ I) (fun _ _ ↦ rfl)
  have hp := hc ()
  let A := SpacePoly ⧸ I
  let L := funcField ℝ I
  have hdim : r = (Algebra.trdeg ℝ L).toNat := by
    simpa using congrArg Cardinal.toNat hp.basis.lift_cardinalMk_eq_trdeg
  have : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  have hfrac : Algebra.trdeg ℝ A = Algebra.trdeg ℝ L := by
    simpa only [trdeg_eq_zero (R := A) (A := L), add_zero] using trdeg_add_eq ℝ A (A := L)
  have hr : r = 1 := hdim.trans ((congrArg Cardinal.toNat hfrac.symm).trans hd)
  subst hr
  exact ⟨c, hp⟩

/-- A fixed shift in the lower Hilbert function does not affect its slope. At
`n = b*s`, a slope of `b+1` would already exceed the upper bound by one. -/
private lemma slope_le {a b s : ℕ} (h : ∀ n, a * (n+1) ≤ b * (n+s+1)) : a ≤ b := by
  by_contra! ha
  have := (Nat.mul_le_mul_right (b*s+1) (show b+1 ≤ a from ha)).trans (h (b*s))
  nlinarith

/-- The upper bound holds for **any** supplied one-row finite projection, not
merely for a separately chosen projection of unspecified relation to the model. -/
theorem projectionDegree_bounds {c : FirstRows} (hp : FiniteProjection c (fracCoord ℝ I))
    {e : ℕ} (hH : QuotientBound I e) : 0 < projectionDegree I c ∧ projectionDegree I c ≤ e := by
  have : FiniteDimensional (firstField I c) (funcField ℝ I) := hp.finite
  refine ⟨finrank_pos, ?_⟩
  obtain ⟨s, hs⟩ := FiniteProjection.shifted_lower ℝ I hp
  apply slope_le (s := s)
  intro n
  exact (by simpa only [Nat.choose_one_right] using hs n :
    projectionDegree I c * (n+1) ≤ finrank ℝ ((restrictTotalDegree (Fin 3) ℝ (n+s)).map
      (Ideal.Quotient.mkₐ ℝ I).toLinearMap)).trans (hH (n+s))

/-- In degree one the coordinate functions, not just their values on a dense
open set, are affine functions of the normalizing parameter. -/
theorem affine_coords_of_degree_one {c : FirstRows} (hp : FiniteProjection c (fracCoord ℝ I))
    (h1 : projectionDegree I c = 1) :
    ∀ i, ∃ a b : ℝ, fracCoord ℝ I i = algebraMap ℝ (funcField ℝ I) a *
      linParam c (fracCoord ℝ I) 0 + algebraMap ℝ (funcField ℝ I) b := by
  let y := linParam c (fracCoord ℝ I)
  let F := firstField I c
  let t : F := ⟨y 0, IntermediateField.subset_adjoin ℝ _ ⟨0, rfl⟩⟩
  have : FiniteDimensional F (funcField ℝ I) := hp.finite
  apply PlaneModel.affine_of_degree_one (k := ℝ) t (fracCoord ℝ I) h1
  intro i
  obtain ⟨q, hq, hd⟩ := hp.exists_norm_polynomial (X i)
  have hparam : (aeval (fun _ : Fin 1 ↦ t) : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] F) = polyHom ℝ y := by
    apply MvPolynomial.algHom_ext
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [polyHom, t]
  exact ⟨q, by simpa only [totalDegree_X, mul_one] using hd, by
    rw [hparam]; simpa only [aeval_X] using hq⟩

/-- Specialization uses a polynomial identity, not a homomorphism from the whole
function field to the reals. Thus it covers every real site with no excluded fiber. -/
theorem affine_sites_of_degree_one {c : FirstRows} (hp : FiniteProjection c (fracCoord ℝ I))
    (h1 : projectionDegree I c = 1) : ∃ A B : Space, ∀ q ∈ realSites I, ∀ i,
      q i = A i * linParam c q 0 + B i := by
  choose A B hAB using affine_coords_of_degree_one I hp h1
  let T : SpacePoly := linParam c X 0
  have hT {L : Type} [Field L] [Algebra ℝ L] (y : Fin 3 → L) : aeval y T = linParam c y 0 := by
    simp [T, linParam]
  refine ⟨A, B, ?_⟩
  intro q hq i
  let p : SpacePoly := X i - (C (A i) * T + C (B i))
  have hpi : p ∈ I := (fracCoord_eval_eq_zero ℝ I p).mp (by
    simpa only [p, map_sub, map_add, map_mul, aeval_X, aeval_C, hT (fracCoord ℝ I), sub_eq_zero] using hAB i)
  simpa only [p, map_sub, map_add, map_mul, aeval_X, aeval_C, hT q, sub_eq_zero,
    Algebra.algebraMap_self_apply] using (RingHom.mem_ker.mp (hq hpi) : aeval q p = 0)

/-- A rank-one projection forces the **whole real locus** into one line. -/
theorem collinear_of_degree_one {c : FirstRows} (hp : FiniteProjection c (fracCoord ℝ I))
    (h1 : projectionDegree I c = 1) : Collinear ℝ (realSites I) := by
  obtain ⟨A, B, H⟩ := affine_sites_of_degree_one I hp h1
  refine (collinear_iff_exists_forall_eq_smul_vadd _).2 ⟨B, A, ?_⟩
  intro q hq
  refine ⟨linParam c q 0, ?_⟩
  funext i
  change q i = linParam c q 0 * A i + B i
  rw [H q hq i, mul_comm (A i)]

/-- The one-row normalization extracted from an actual pair of projection rows. -/
abbrev firstRow (ℓ : Rows) : FirstRows := fun _ ↦ ℓ 0

/-- Identify the base of the measured field degree with `ℝ(t)` for the actual
first `ModelArcData.generic` coordinate. -/
theorem firstField_eq_adjoin (ℓ : Rows) : firstField I (firstRow ℓ) =
    IntermediateField.adjoin ℝ ({generic ℓ (fracCoord ℝ I) 0} : Set (funcField ℝ I)) := by
  have h : linParam (firstRow ℓ) (fracCoord ℝ I) = fun _ : Fin 1 ↦ generic ℓ (fracCoord ℝ I) 0 := by
    funext i
    simp only [firstRow, linParam, generic, Algebra.smul_def]
  simp only [firstField, base, h, Set.range_const]

private abbrev pairedRows (c : FirstRows) (b : ℝ) : Rows := ![c 0, fun j ↦ b ^ j.val]

private lemma firstRow_pairedRows (c : FirstRows) (b : ℝ) : firstRow (pairedRows c b) = c := by
  funext i
  exact congrArg c (Subsingleton.elim 0 i)

private lemma generic_pairedRows {L : Type*} [Field L] [Algebra ℝ L] (c : FirstRows) (b : ℝ) (x : Fin 3 → L) :
    generic (pairedRows c b) x = ![linParam c x 0, ∑ j : Fin 3, algebraMap ℝ L b ^ j.val * x j] := by
  funext i
  fin_cases i <;> simp [generic, pairedRows, linParam, Algebra.smul_def]

/-- Certificates for the same two real rows that one can apply to the physical
sites: the first normalizes and the second generates over that normalization. -/
structure NormalizedRows (e : ℕ) (ℓ : Rows) : Prop where
  finiteProjection : FiniteProjection (firstRow ℓ) (fracCoord ℝ I)
  degree_pos : 0 < projectionDegree I (firstRow ℓ)
  degree_le : projectionDegree I (firstRow ℓ) ≤ e
  primitive : IntermediateField.adjoin (firstField I (firstRow ℓ))
    ({generic ℓ (fracCoord ℝ I) 1} : Set (funcField ℝ I)) = ⊤

/-- Plane data in the exact evaluations used by `ModelArcData.exists_family`. -/
structure NonlinearModel {L : Type*} [Field L] [Algebra ℝ L] (x : Fin 3 → L) (ℓ : Rows)
    (e : ℕ) (f : Poly) (N : Fin 3 → Poly) : Prop where
  two_le_degree : 2 ≤ f.totalDegree
  degree_le : f.totalDegree ≤ 2 * e
  numer_le : ∀ i, (N i).totalDegree ≤ 2 * e
  irreducible : Irreducible f
  kernel : RingHom.ker (aeval (generic ℓ x)) = Ideal.span {f}
  zero_eqn : aeval (generic ℓ x) f = 0
  regular : aeval (generic ℓ x) (dy f) ≠ 0
  reconstruct : ∀ i, aeval (generic ℓ x) (N i) = x i * aeval (generic ℓ x) (dy f)

/-- For a given finite normalization, take a primitive second linear row.
The degree-one branch is global collinearity; otherwise the actual plane generator
has degree at least two and at most twice the input Hilbert slope. -/
theorem complete_projection {c : FirstRows} (hp : FiniteProjection c (fracCoord ℝ I))
    {e : ℕ} (hH : QuotientBound I e) :
    ∃ ℓ : Rows, firstRow ℓ = c ∧ NormalizedRows I e ℓ ∧ (Collinear ℝ (realSites I) ∨
      ∃ (f : Poly) (N : Fin 3 → Poly), NonlinearModel (fracCoord ℝ I) ℓ e f N) := by
  let x := fracCoord ℝ I
  obtain ⟨hpos, hle⟩ := projectionDegree_bounds I hp hH
  obtain ⟨b, hu, ⟨M⟩⟩ := hp.exists_plane_model x c (fracCoord_gen ℝ I)
  have hf := firstRow_pairedRows c b
  have hv := generic_pairedRows c b x
  refine ⟨pairedRows c b, hf, ⟨hf.symm ▸ hp, hf.symm ▸ hpos, hf.symm ▸ hle, ?_⟩, ?_⟩
  · change IntermediateField.adjoin (firstField I (firstRow (pairedRows c b))) {generic (pairedRows c b) x 1} = ⊤
    rw [hf, hv]
    exact hu
  · by_cases h1 : projectionDegree I c = 1
    · exact Or.inl (collinear_of_degree_one I hp h1)
    · have h2 : 2 ≤ projectionDegree I c := by omega
      have h2e := Nat.mul_le_mul_left 2 hle
      right
      refine ⟨M.eqn, M.numer, h2.trans M.le_degree, M.degree_le.trans h2e,
        fun i ↦ (M.numer_le i).trans h2e, M.irreducible, ?_, ?_, ?_, ?_⟩
      · simpa only [← hv] using M.kernel
      · simpa only [← hv] using M.zero_eqn
      · simpa only [← hv] using M.regular
      · simpa only [← hv] using M.reconstruct

/-- Entry point for a prime real spatial curve: the original ideal and Hilbert
function pass to `fracCoord`, and the returned rows and nonlinear witnesses can be
used directly by the physical arc lemmas. `hd` is definitionally `Affine.dim ℝ I = 1`.
An equality version of the Hilbert hypothesis implies `hH` by `fun D ↦ (H D).le`. -/
theorem of_prime (hd : (Algebra.trdeg ℝ (SpacePoly ⧸ I)).toNat = 1)
    {e : ℕ} (hH : QuotientBound I e) :
    RingHom.ker (aeval (R := ℝ) (fracCoord ℝ I)) = I ∧ HilbertBound (fracCoord ℝ I) e ∧
    ∃ ℓ : Rows, NormalizedRows I e ℓ ∧ (Collinear ℝ (realSites I) ∨
      ∃ (f : Poly) (N : Fin 3 → Poly), NonlinearModel (fracCoord ℝ I) ℓ e f N) := by
  obtain ⟨c, hp⟩ := exists_finite_projection I hd
  obtain ⟨ℓ, _, hs, hc⟩ := complete_projection I hp hH
  exact ⟨ker_fracCoord I, hilbertBound_fracCoord I hH, ℓ, hs, hc⟩

end
end Erdos1083.RealNormalizedCurve
