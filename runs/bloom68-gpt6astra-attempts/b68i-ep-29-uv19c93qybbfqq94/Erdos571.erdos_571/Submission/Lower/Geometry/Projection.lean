import Submission.Lower.Geometry.FieldWitness

/-!
# Uniform Chevalley elimination on field-valued points

A `Presentation k V` is a finite union of polynomial equation/inequation
conditions, with coefficients in `k`.  Its interpretation is uniform over all
field extensions.  `Presentation.project` eliminates coordinates, and
`Presentation.realize_project` proves that it has exactly the expected
existential semantics in every algebraically closed extension.
-/

noncomputable section

namespace Submission.Lower.Geometry

open MvPolynomial PrimeSpectrum Topology

variable {k K V W : Type*} [CommRing k] [Field K] [Algebra k K]

/-- The kernel prime associated with a tuple of field elements. -/
def point (x : V → K) : PrimeSpectrum (MvPolynomial V k) :=
  ⟨RingHom.ker (aeval x), RingHom.ker_isPrime _⟩

@[simp] theorem mem_point (x : V → K) (f : MvPolynomial V k) :
    f ∈ (point x).asIdeal ↔ aeval x f = 0 := Iff.rfl

@[simp] theorem point_rename (ρ : W → V) (x : V → K) :
    comap (rename (R := k) ρ).toRingHom (point x) = point (x ∘ ρ) := by
  ext f
  exact show aeval x (rename ρ f) = 0 ↔ aeval (x ∘ ρ) f = 0 by
    rw [aeval_rename]

/-- Fixed finite polynomial data, with no choice of extension field. -/
abbrev Presentation (k V : Type*) [CommRing k] :=
  ConstructibleSetData (MvPolynomial V k)

namespace Presentation

/-- Interpretation of fixed polynomial data in a field extension. -/
def Realize (S : Presentation k V) (x : V → K) : Prop := point x ∈ S.toSet

theorem realize_iff (S : Presentation k V) (x : V → K) :
    S.Realize x ↔ ∃ C ∈ S, aeval x C.f ≠ 0 ∧ ∀ i, aeval x (C.g i) = 0 := by
  simp only [Realize, ConstructibleSetData.toSet, Set.mem_iUnion,
    BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
    Set.range_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_point]
  aesop

/-- Substitution by a coordinate map. -/
def pullback (S : Presentation k W) (ρ : W → V) : Presentation k V :=
  S.map (rename ρ).toRingHom

@[simp] theorem realize_pullback (S : Presentation k W) (ρ : W → V) (x : V → K) :
    (S.pullback ρ).Realize x ↔ S.Realize (x ∘ ρ) := by
  simp only [Realize, pullback, ConstructibleSetData.toSet_map, Set.mem_preimage]
  change comap (rename (R := k) ρ).toRingHom (point x) ∈ S.toSet ↔ _
  rw [point_rename]

/-- The geometric-point bridge for coordinate projections.  The nontrivial
implication amalgamates the residue-field witness with `K`, then uses the
Nullstellensatz to descend back to `K`. -/
theorem point_mem_image_iff [Finite V] [IsAlgClosed K]
    (S : Presentation k V) (ρ : W → V) (a : W → K) :
    point a ∈ comap (rename (R := k) ρ).toRingHom '' S.toSet ↔
      ∃ x : V → K, S.Realize x ∧ x ∘ ρ = a := by
  classical
  constructor
  · rintro ⟨q, hq, hqa⟩
    obtain ⟨C, hC, hqC⟩ : ∃ C ∈ S, q ∈ C.toSet := by
      simpa only [ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop] using hq
    have hqg : ∀ t, C.g t ∈ q.asIdeal := fun t => hqC.1 (Set.mem_range_self t)
    have hqf : C.f ∉ q.asIdeal := by
      simpa only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe] using hqC.2
    let L := q.asIdeal.ResidueField
    let e : MvPolynomial V k →+* L := algebraMap _ _
    let f : MvPolynomial W k →+* K := (aeval a).toRingHom
    let g : MvPolynomial W k →+* L := e.comp (rename ρ).toRingHom
    have hker : RingHom.ker f = RingHom.ker g := by
      calc
        RingHom.ker f = (point a).asIdeal := rfl
        _ = (comap (rename (R := k) ρ).toRingHom q).asIdeal := congrArg _ hqa.symm
        _ = RingHom.ker g := by
          ext p
          change rename ρ p ∈ q.asIdeal ↔ e (rename ρ p) = 0
          exact Ideal.algebraMap_residueField_eq_zero.symm
    obtain ⟨M, hM, i, j, hij⟩ := amalgamate f g hker
    let : Field M := hM
    let z : V → M := fun v => j (e (X v))
    let b : MvPolynomial V k →+* MvPolynomial V K := map (algebraMap k K)
    have hev : (eval₂Hom i z).comp b = j.comp e := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have h := DFunLike.congr_fun hij (MvPolynomial.C r)
        simpa [f, g, b, RingHom.comp_apply] using h
      · intro v
        simp [b, z]
    have hb (p : MvPolynomial V k) : eval₂ i z (b p) = j (e p) :=
      DFunLike.congr_fun hev p
    let t : Set (MvPolynomial V K) :=
      Set.range (fun n => b (C.g n)) ∪
        Set.range (fun w => X (ρ w) - MvPolynomial.C (a w))
    have hbf : eval₂ i z (b C.f) ≠ 0 := by
      rw [hb, map_ne_zero]
      exact (Ideal.algebraMap_residueField_eq_zero (I := q.asIdeal)).not.mpr hqf
    have hbt : ∀ p ∈ t, eval₂ i z p = 0 := by
      intro p hp
      rcases hp with ⟨n, rfl⟩ | ⟨w, rfl⟩
      · rw [hb, Ideal.algebraMap_residueField_eq_zero.mpr (hqg n), map_zero]
      · have h := DFunLike.congr_fun hij (X w)
        have hw : i (a w) = z (ρ w) := by
          simpa [f, g, z, RingHom.comp_apply] using h
        simp [eval₂_sub, hw]
    obtain ⟨x, hxf, hxt⟩ := exists_point_of_extension i (b C.f) t z hbf hbt
    refine ⟨x, (realize_iff S x).mpr ⟨C, hC, ?_, ?_⟩, ?_⟩
    · simpa only [b, ← eval₂_eq_eval_map, ← aeval_def] using hxf
    · intro n
      have h := hxt _ (Or.inl (Set.mem_range_self n))
      simpa only [b, ← eval₂_eq_eval_map, ← aeval_def] using h
    · funext w
      have h := hxt _ (Or.inr (Set.mem_range_self w))
      simpa [sub_eq_zero] using h
  · rintro ⟨x, hx, rfl⟩
    exact ⟨point x, hx, point_rename ρ x⟩

section Elimination

variable [IsNoetherianRing k] [Finite V] [Finite W]

/-- Coordinate substitution is finitely presented over a field. -/
theorem rename_finitePresentation (ρ : W → V) :
    (rename (R := k) ρ).toRingHom.FinitePresentation := by
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := MvPolynomial.C)
  have heq : (rename (R := k) ρ).toRingHom.comp MvPolynomial.C =
      algebraMap k (MvPolynomial V k) := by ext r; simp
  rw [heq]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- A fixed elimination presentation, obtained from spectrum Chevalley. -/
def project (S : Presentation k V) (ρ : W → V) : Presentation k W :=
  (exists_constructibleSetData_iff.mpr
    (isConstructible_comap_image (rename_finitePresentation ρ) S.isConstructible_toSet)).choose

theorem toSet_project (S : Presentation k V) (ρ : W → V) :
    (S.project ρ).toSet = comap (rename (R := k) ρ).toRingHom '' S.toSet :=
  (exists_constructibleSetData_iff.mpr
    (isConstructible_comap_image (rename_finitePresentation ρ) S.isConstructible_toSet)).choose_spec

/-- **Uniform geometric Chevalley:** one fixed polynomial presentation describes
the coordinate projection in every algebraically closed extension field. -/
@[simp] theorem realize_project [IsAlgClosed K]
    (S : Presentation k V) (ρ : W → V) (a : W → K) :
    (S.project ρ).Realize a ↔ ∃ x : V → K, S.Realize x ∧ x ∘ ρ = a := by
  rw [Realize, toSet_project]
  exact point_mem_image_iff S ρ a

end Elimination

end Presentation

end Submission.Lower.Geometry
