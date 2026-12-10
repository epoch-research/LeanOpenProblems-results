import Submission.NormField
import Submission.LinearNormalization

/-!
# A common finite linear normalization and generic sheets of finitely many components
-/

namespace Erdos1083.NormField

open MvPolynomial IntermediateField Function Set LinearNormalization

variable {K J : Type*} [Field K] {T : J → Type*} [∀ j, Field (T j)]
variable [∀ j, Algebra K (T j)] {d r : ℕ}

/-- A family of linear combinations in the given coordinates. -/
noncomputable abbrev linParam {A : Type*} [AddCommMonoid A] [Module K A]
    (c : Fin r → Fin d → K) (x : Fin d → A) (j : Fin r) : A := ∑ i, c j i • x i

/-- A normalization supplies the transcendence basis, field finiteness and the
all-scale chart integrality in the actual presentation. -/
structure FiniteProjection {L : Type*} [Field L] [Algebra K L] (c : Fin r → Fin d → K)
    (x : Fin d → L) : Prop where
  basis : IsTranscendenceBasis K (linParam c x)
  finite : FiniteDimensional (base K (linParam c x)) L
  scaled : ∀ (u : L) i, IsIntegral (scaledAdjoin (K := K) u (linParam c x)) (u * x i)

/-- Simultaneous degree-preserving linear normalization of any nonempty finite list
of equidimensional components. No reducedness assumptions on their union are needed.
The same matrix `c` gives a transcendence basis on each component separately. -/
theorem exists_simultaneous [Infinite K] [Finite J] [Nonempty J]
    (x : ∀ j, Fin d → T j) (hg : ∀ j, base K (x j) = ⊤)
    (hdim : ∀ j l, Algebra.trdeg K (T j) = Algebra.trdeg K (T l)) :
    ∃ r ≤ d, ∃ c : Fin r → Fin d → K, ∀ j, FiniteProjection c (x j) := by
  classical
  have : Nontrivial (∀ j, T j) := ⟨⟨0, 1, fun h => zero_ne_one (congrFun h (Classical.arbitrary J))⟩⟩
  let v : Fin d → ∀ j, T j := fun i j => x j i
  obtain ⟨r, hr, c, hprod, hρ⟩ := exists_scaled_normalization (K := K) v
  let y (j) : Fin r → T j := linParam c (x j)
  have hscale (j : J) (u : T j) (i : Fin d) :
      IsIntegral (scaledAdjoin (K := K) u (y j)) (u * x j i) :=
    hρ (Pi.evalAlgHom K T j) u i
  have hfin (j : J) : FiniteDimensional (base K (y j)) (T j) := by
    apply finiteDimensional_of_generators K (x j) (hg j)
    let S := scaledAdjoin (K := K) (1 : T j) (y j)
    let B := base K (y j)
    have hSB : S ≤ B.toSubalgebra := by
      apply Algebra.adjoin_le
      rintro a (rfl | ⟨i, rfl⟩)
      · exact one_mem _
      · change 1 * y j i ∈ base K (y j)
        rw [one_mul]
        exact IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    let f := Subalgebra.inclusion hSB
    intro i
    have hSi : IsIntegral S (x j i) := by simpa only [one_mul] using hscale j 1 i
    exact hSi.map_of_comp_eq (T := B) f (RingHom.id _) rfl
  have hprod' : AlgebraicIndependent K (fun i j => y j i) := by
    convert hprod using 2 with i
    funext j
    simp [v, y, linParam]
  exact ⟨r, hr, c, fun j => ⟨simultaneous_basis K (fun i j => y j i) hprod' hdim j,
    hfin j, hscale j⟩⟩

/-- The same theorem for a nonempty finite list of affine prime ideals. -/
theorem exists_simultaneous_primes [Infinite K] [Finite J] [Nonempty J]
    (I : J → Ideal (MvPolynomial (Fin d) K)) [∀ j, (I j).IsPrime]
    (hdim : ∀ j l, Algebra.trdeg K (funcField K (I j)) = Algebra.trdeg K (funcField K (I l))) :
    ∃ r ≤ d, ∃ c : Fin r → Fin d → K, ∀ j, FiniteProjection c (fracCoord K (I j)) :=
  exists_simultaneous _ (fun j => fracCoord_gen K (I j)) hdim

section DistinctGenericFiber

variable {σ : Type*} (K) (I : J → Ideal (MvPolynomial σ K)) [∀ j, (I j).IsPrime]
variable (F Ω : Type*) [Field F] [Field Ω] [Algebra K F] [Algebra K Ω] [Algebra F Ω]
variable [IsScalarTower K F Ω] [IsAlgClosed Ω]
variable [∀ j, Algebra F (funcField K (I j))] [∀ j, IsScalarTower K F (funcField K (I j))]
variable [∀ j, FiniteDimensional F (funcField K (I j))] [∀ j, Algebra.IsSeparable F (funcField K (I j))]

/-- Simultaneously enumerate the distinct sheets of several prime components in a
single algebraically closed overfield `Ω` of the common rational base `F`.  Distinct
input ideals give disjoint sets of points, and the size of each set is the degree of
the corresponding function field extension. -/
theorem exists_sheet_sets (hdist : Injective I) :
    ∃ S : J → Finset (σ → Ω),
      (∀ j, (S j).card = Module.finrank F (funcField K (I j))) ∧
      (∀ j q, q ∈ S j ↔ ∃ φ : funcField K (I j) →ₐ[F] Ω, φ ∘ fracCoord K (I j) = q) ∧
      Pairwise (fun j l => Disjoint (S j) (S l)) := by
  classical
  let E (j : J) := funcField K (I j) →ₐ[F] Ω
  let (j : J) : Fintype (E j) := minpoly.AlgHom.fintype F _ Ω
  let p (j : J) (φ : E j) : σ → Ω := φ ∘ fracCoord K (I j)
  let S j := Finset.univ.image (p j)
  have hinj (j) : Injective (p j) := by
    intro f g h
    have H : f.restrictScalars K = g.restrictScalars K :=
      injective_sheets K (fracCoord K (I j)) (fracCoord_gen K (I j)) h
    ext a
    exact DFunLike.congr_fun H a
  have hmem j q : q ∈ S j ↔ ∃ φ : E j, p j φ = q := by simp [S]
  refine ⟨S, fun j => ?_, hmem, fun {j l} h => ?_⟩
  · rw [Finset.card_image_of_injective _ (hinj j), Finset.card_univ, Fintype.card_eq_nat_card]
    exact card_embeddings F Ω
  · apply Finset.disjoint_left.mpr
    intro q hj hl
    obtain ⟨f, hf⟩ := (hmem j _).mp hj
    obtain ⟨g, hg⟩ := (hmem l _).mp hl
    have H : ((⟨j, f.restrictScalars K⟩ : Σ j, funcField K (I j) →ₐ[K] Ω)) =
        ⟨l, g.restrictScalars K⟩ :=
      injective_union_sheets K I hdist (hf.trans hg.symm)
    exact h (congrArg Sigma.fst H)

end DistinctGenericFiber

/-- The shared-base embeddings all send the selected linear parameters to the standard
rational functions, not just to points on parallel fibers. -/
theorem sheet_params {L Ω : Type*} [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
    [Algebra (rational (Fin r) K) Ω] [IsScalarTower K (rational (Fin r) K) Ω]
    {c : Fin r → Fin d → K} {x : Fin d → L} (hp : FiniteProjection c x) :
    letI := ratAlgebra K (linParam c x) hp.basis.1
    ∀ (φ : L →ₐ[rational (Fin r) K] Ω) j,
      linParam c (φ ∘ x) j = algebraMap (rational (Fin r) K) Ω
        (algebraMap (MvPolynomial (Fin r) K) (rational (Fin r) K) (X j)) := by
  let := ratAlgebra K (linParam c x) hp.basis.1
  have := ratTower K (linParam c x) hp.basis.1
  intro φ j
  have H : algebraMap (rational (Fin r) K) L
      (algebraMap (MvPolynomial (Fin r) K) (rational (Fin r) K) (X j)) = linParam c x j := by
    change ratHom K (linParam c x) hp.basis.1 _ = _
    simpa only [aeval_X] using ratHom_polynomial K (linParam c x) hp.basis.1 (X j)
  rw [← φ.commutes, H]
  change ∑ i, c j i • (φ.restrictScalars K) (x i) = (φ.restrictScalars K) (∑ i, c j i • x i)
  rw [map_sum]
  simp only [map_smul]

end Erdos1083.NormField
