import Submission.PointCloudInputs
import Submission.RealSignedRank

/-! # A single projected point-rank theorem suffices for all the local motion estimates

The regular and maximally null terminal budgets for these applications come directly from the
bounded real data in `PointReady`. The extension to the frame field causes no interpolation loss.
-/

noncomputable section
open scoped Matrix Quaternion
open MvPolynomial
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.MotionMoment3
open StudyPackets Hilbert BaseSupport CayleyCenter PolynomialPackets SphericalCoordinates

/-- Ordered, signed projected Hilbert rank of the *original* tags (target-first visible chart). -/
abbrev translatedHilbert {F : Type} [Field F] (μ : ℝ →+* F)
    (t : Fin 3) (s : Bool) (u : Edge 3 → F) {Z : Type*} (a b : Z → Fin 3 → ℝ) (T : Finset Z) (D : ℕ) :=
  imageHilbert (cloud (fun i : T => RealFrame.visible μ
    (cayley u * Matrix.diagonal (fun i => if i = t then (if s then (-1 : F) else 1) else 1))
    (a i) (b i))) D

/-- The regular-leaf budget at the physical degree scale, uniformly over all finite subbags
and all algebras of target functions (in particular every shifted shear quotient). -/
theorem PointReady.regular {Z : Type*} {a b : Z → Fin 3 → ℝ} {C : Finset Z} {D q : ℕ}
    (h : PointReady a b C D q) {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    (μ : ℝ →+* F) (φ : MvPolynomial (Fin 3 ⊕ Fin 3) F →ₐ[F] R) (B : Finset Z) (hB : B ⊆ C)
    (hker : ∀ i ∈ B, RingHom.ker φ ≤ RingHom.ker (aeval (μ ∘ Sum.elim (b i) (a i)))) :
    B.card ≤ imageHilbert φ (q*D) := by
  classical
  choose p hdeg hval using (h.restrict hB).mapDeltas μ
  let v (i : B) : filteredImage φ (q*D) :=
    ⟨φ (p i), ⟨p i,(mem_restrictTotalDegree ..).mpr (hdeg i),rfl⟩⟩
  have hv : LinearIndependent F v := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have hw : (∑ j : B, g j • p j) ∈ RingHom.ker φ := by
      change φ (∑ j : B, g j • p j) = 0
      rw [map_sum]; simp only [map_smul]
      have hh := congrArg Subtype.val hg
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero, v] using hh
    have hh := hker i i.property hw
    change (aeval (μ ∘ Sum.elim (b i.val) (a i.val))) (∑ j : B, g j • p j) = 0 at hh
    have hδ (j : B) : aeval (μ ∘ Sum.elim (b i.val) (a i.val)) (p j) = if j=i then 1 else 0 := by
      rw [congrFun (aeval_eq_eval _)]; simpa using hval j i
    simpa only [map_sum,map_smul,hδ,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true] using hh
  exact (Fintype.card_coe B).symm.le.trans hv.fintype_card_le_finrank

/-- All three hypotheses for the physical projected-charge engine. The last one is over the
arbitrary chosen *constant* field; the Hilbert estimate is over the distinct *frame* field. -/
theorem PointReady.budgets {Z : Type*} {a b : Z → Fin 3 → ℝ} {T : Finset Z} {D q : ℕ}
    (h : PointReady a b T D q) {K F : Type*} [Field K] [Field F] (ι : ℝ →+* K) (μ : ℝ →+* F)
    (R : Type*) [CommRing R] [Algebra F R] :
    T.card ≤ D^3 ∧ (∀ (φ : MvPolynomial (Fin 3 ⊕ Fin 3) F →ₐ[F] R), ∀ B ⊆ T,
      (∀ i ∈ B, RingHom.ker φ ≤ RingHom.ker (aeval (μ ∘ Sum.elim (b i) (a i)))) →
        B.card ≤ imageHilbert φ (q*D)) ∧ ∀ B ⊆ T, (∀ i ∈ B, ∀ j ∈ B,
      (∑ l, (ι (a i l)-ι (a j l))^2) = ∑ l, (ι (b i l)-ι (b j l))^2) → B.card ≤ D^2 :=
  ⟨h.mass,h.regular μ,h.nullsMap ι⟩

/-- Desired projected point-rank conclusion, only on locally realizable input clouds. -/
def LocalProjectionLaw (F : Type) [Field F] (μ : ℝ→+*F) (t : Fin 3) (u : Edge 3 → F)
    (k L : ℕ) := ∀ (Z : Type) (a b : Z → Fin 3 → ℝ) (T : Finset Z) (D : ℕ),
      0<D → PointReady a b T D 4 → ∀ s : Bool, T.card ≤ k*translatedHilbert μ t s u a b T (L*D)

/-- Hereditary rank in the extension field gives real signed interpolation on arbitrary tags. -/
theorem LocalProjectionLaw.split {K F : Type} [Field K] [Field F] [Algebra ℝ K] [Algebra K F]
    {t : Fin 3} {u : Edge 3 → F} {k L : ℕ}
    (h : LocalProjectionLaw F ((algebraMap K F).comp (algebraMap ℝ K)) t u k L)
    (hu : AlgebraicIndependent K u) {Z : Type} {a b : Z → Fin 3 → ℝ} {T : Finset Z} {D : ℕ}
    (hd : 0<D) (hT : PointReady a b T D 4) (s : Bool) : SignedSplit a b T s k (L*D) := by
  exact signedSplit_of_towerRank a b T s k (L*D) t u hu (fun C hC => h Z a b C D hd (hT.restrict hC) s)

/-- Specialization to both geometries' physical `Deltas` packets. No additional chart/point
rank, interpolation, or occupancy premise beyond the single projected-charge law is required. -/
theorem LocalProjectionLaw.both {K F : Type} [Field K] [Field F] [Algebra ℝ K] [Algebra K F]
    {t : Fin 3} {u : Edge 3 → F} {k L : ℕ}
    (h : LocalProjectionLaw F ((algebraMap K F).comp (algebraMap ℝ K)) t u k L)
    (hu : AlgebraicIndependent K u) :
    (∀ P : Finset Euclidean3, EuLocalRank P (Deltas (fun x : Euclidean3 => x.ofLp)) k L) ∧
    (∀ (P : Finset Euclidean4) (S : Frame 3), UnitCloud P → (∀ p ∈ P, S p 0≠0) →
      SphLocalRank P (Deltas (site S)) k L) := by
  constructor
  · intro _ D hd X _ hx nx Y _ hy ny s
    exact h.split hu hd ((localPointReady D hd).1 X Y hx nx hy ny _ (Finset.Subset.refl _)) s
  · intro P S hp hs D hd X hXP hx nx Y hYP hy ny
    obtain ⟨L',R',hden,hr⟩ := (localPointReady D hd).2 S X Y (fun p hX => hp p (hXP hX))
      (fun p hY => hp p (hYP hY)) (fun p hX => hs p (hXP hX)) (fun p hY => hs p (hYP hY)) hx nx hy ny
    refine ⟨L',R',hden,fun s => h.split hu hd (hr _ (Finset.Subset.refl _)) s⟩
end Erdos1083.MotionMoment3
