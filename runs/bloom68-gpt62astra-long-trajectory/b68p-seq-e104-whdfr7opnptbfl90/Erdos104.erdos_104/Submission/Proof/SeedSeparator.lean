import Submission.Proof.SeedSeparatorRealization
import Submission.Proof.SeedSeparatorPole
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Isolated geometric seed sheets

User interface with polynomials over `K`, an actual generating solution in `F`,
and relatively Zariski-open singletons in the geometric zero locus. The
geometric topology is induced from the spectrum **over the realization field**;
points of the same closed point over `K` must not be identified. See also
`exists_separator`, `exists_monomial_basis` and `exists_pole_basis`.
-/
namespace Audit104.SeedSeparator
noncomputable section
open MvPolynomial Module Submodule
open scoped Classical

variable {ι K F : Type*} [Field K] [Field F] [Algebra K F] {h : ℕ}

/-- The geometric zero locus of the *whole* input, not only the target sheets. -/
abbrev Fiber (Ω : Type*) [Field Ω] [Algebra K Ω] (f : ι → Poly h K) :=
  ↥(zeroLocus Ω (Ideal.span (Set.range f)))

/-- Explicit topology; does not install an instance on affine tuples or change
any existing topology on the coefficient/realization field. -/
@[instance_reducible] def fiberZariski (Ω : Type*) [Field Ω] [Algebra K Ω] (f : ι → Poly h K) : TopologicalSpace (Fiber Ω f) :=
  .induced (fun w : Fiber Ω f ↦ pointToPoint (k := Ω) w.val) inferInstance

/-- The principal-open description of isolation is equivalent to topological
isolation in the geometric zero locus; there is no degree bound in the input. -/
theorem isOpen_singleton_iff (Ω : Type*) [Field Ω] [Algebra K Ω] (f : ι → Poly h K) (v : Fiber Ω f) :
    (fiberZariski Ω f).IsOpen {v} ↔ IsIsolatedRoot (fun l ↦ map (algebraMap K Ω) (f l)) v.val := by
  let pt (w : Fiber Ω f) := pointToPoint (k := Ω) w.val
  have hroot (w : Fin h → Ω) : w ∈ zeroLocus Ω (Ideal.span (Set.range f)) ↔
      ∀ l, eval w (map (algebraMap K Ω) (f l)) = 0 := by simp [zeroLocus_span, eval_map, aeval_def]
  have hbasic (w : Fiber Ω f) (q : Poly h Ω) : pt w ∈ PrimeSpectrum.basicOpen q ↔ eval w.val q ≠ 0 :=
    not_congr (mem_vanishingIdeal_singleton_iff w.val q)
  change (∃ U : Set (PrimeSpectrum (Poly h Ω)), IsOpen U ∧ pt ⁻¹' U = {v}) ↔ _
  constructor
  · rintro ⟨U,hU,he⟩
    have hv : pt v ∈ U := show v ∈ pt ⁻¹' U from he ▸ Set.mem_singleton v
    obtain ⟨_, ⟨q,rfl⟩, hq, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hv hU
    refine ⟨(hroot _).mp v.2, q, (hbasic v q).mp hq, fun w hw hqw ↦ ?_⟩
    let z : Fiber Ω f := ⟨w, (hroot w).mpr hw⟩
    have hz : z ∈ ({v} : Set (Fiber Ω f)) := he ▸ hsub ((hbasic z q).mpr hqw)
    exact congrArg Subtype.val (Set.mem_singleton_iff.mp hz)
  · rintro ⟨_,q,hq,huniq⟩
    refine ⟨PrimeSpectrum.basicOpen q, PrimeSpectrum.isOpen_basicOpen, ?_⟩
    ext w; change (pt w ∈ PrimeSpectrum.basicOpen q) ↔ w = v
    rw [hbasic]; exact ⟨fun he ↦ Subtype.ext (huniq w.val ((hroot _).mp w.2) he), fun he ↦ he ▸ hq⟩

/-- An embedding applied to a solution of the original `K` equations. -/
def sheetPoint {Ω : Type*} [Field Ω] [Algebra K Ω] (f : ι → Poly h K) (s : Fin h → F)
    (hs : ∀ l, aeval s (f l) = 0) (e : F →ₐ[K] Ω) : Fiber Ω f :=
  ⟨fun i ↦ e (s i), by
    rw [zeroLocus_span]; rintro _ ⟨l,rfl⟩
    exact (DFunLike.congr_fun (comp_aeval s e) (f l)).symm.trans (by simp [hs])⟩

/-- Geometric version of the seed separator theorem in characteristic zero.
There is no finite-dimensionality, smoothness, or proper-intersection premise. -/
theorem span_of_open_sheets {Ω : Type*} [Fintype ι] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    {D : ℕ} (f : ι → Poly h K) (hd : ∀ l, (f l).totalDegree ≤ D) (s : Fin h → F)
    (hs : ∀ l, aeval s (f l) = 0) (hg : IntermediateField.adjoin K (Set.range s) = ⊤)
    (realized : Nonempty (F →ₐ[K] Ω))
    (ho : ∀ e : F →ₐ[K] Ω, (fiberZariski Ω f).IsOpen {sheetPoint f s hs e}) :
    FiniteDimensional K F ∧ span K (boundedValues s (h * (D-1))) = ⊤ :=
  finite_and_span_of_isolated f hd s hg realized (fun e ↦ (isOpen_singleton_iff Ω f (sheetPoint f s hs e)).mp (ho e))

end
end Audit104.SeedSeparator
