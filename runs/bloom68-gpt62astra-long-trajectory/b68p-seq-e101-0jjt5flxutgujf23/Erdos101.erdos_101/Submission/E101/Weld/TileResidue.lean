import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The residual linear all/few test, independent of the lattice geometry

Take `F` to be the residue field. A finite list is indexed by slots `i ∈ L`:
columns may repeat, so the bounds count wires, not distinct residual vectors.
Only compatibility **off the kernel** is required; on the kernel the target
color is free. Nothing here requires a choice of valuation or good prime.
-/

namespace E101.Weld.Residue

open Finset LinearMap
open scoped Classical

variable {ι F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Every residual source hyperplane (kernel of a nonzero covector) contains
at most `m` list slots. No cap on *target* hyperplanes is assumed. -/
def HyperplaneCap (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (L : Finset ι) (x : ι → V) (m : ℕ) : Prop :=
  ∀ f : V →ₗ[F] F, f ≠ 0 → (L.filter (fun i => f (x i) = 0)).card ≤ m

theorem HyperplaneCap.proper_slice {L : Finset ι} {x : ι → V} {m : ℕ}
    (cap : HyperplaneCap F L x m) (S : Submodule F V) (hS : S ≠ ⊤) :
    (L.filter (fun i => x i ∈ S)).card ≤ m := by
  obtain ⟨f, hf, hSf⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hS)
  apply le_trans _ (cap f hf)
  exact card_le_card (fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, hSf (mem_filter.mp hi).2⟩)

/-- The assigned tile sign is `+` precisely when the *whole image* is in `H`.
This definition does not use the empirical counts or an inferred majority. -/
noncomputable def sign (T : V →ₗ[F] W) (H : Submodule F W) : Bool := decide (T.range ≤ H)

/-- All exceptions lie in one proper source slice: `ker T` on the all side,
`T⁻¹H` on the few side. `E` is an abstract wire color common to the test. -/
theorem exception_slice {L : Finset ι} {x : ι → V} {E : ι → Bool} (T : V →ₗ[F] W) (hT : T ≠ 0)
    (H : Submodule F W) (compat : ∀ i ∈ L, T (x i) ≠ 0 → (E i = true ↔ T (x i) ∈ H)) :
    ∃ S : Submodule F V, S ≠ ⊤ ∧ ∀ i ∈ L, E i ≠ sign T H → x i ∈ S := by
  by_cases him : T.range ≤ H
  · refine ⟨T.ker, ker_eq_top.not.mpr hT, ?_⟩
    intro i hi he
    apply mem_ker.mpr
    by_contra hx
    have hc := (compat i hi hx).mpr (him (mem_range_self T (x i)))
    simp [sign, him, hc] at he
  · refine ⟨H.comap T, range_le_iff_comap.not.mp him, ?_⟩
    intro i hi he
    apply Submodule.mem_comap.mpr
    by_cases hx : T (x i) = 0
    · rw [hx]; exact H.zero_mem
    · apply (compat i hi hx).mp
      exact Bool.eq_true_of_not_eq_false (by simpa [sign, him] using he)

/-- Residual all/few, including singular maps of any nonzero rank. The bound
is on **all** slots whose actual color disagrees with the assigned sign. -/
theorem all_few {L : Finset ι} {x : ι → V} {E : ι → Bool} {m : ℕ}
    (cap : HyperplaneCap F L x m) (T : V →ₗ[F] W) (hT : T ≠ 0) (H : Submodule F W)
    (compat : ∀ i ∈ L, T (x i) ≠ 0 → (E i = true ↔ T (x i) ∈ H)) :
    (L.filter (fun i => E i ≠ sign T H)).card ≤ m := by
  obtain ⟨S, hS, hs⟩ := exception_slice T hT H compat
  apply le_trans _ (cap.proper_slice S hS)
  apply card_le_card
  intro i hi
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, hs i hi he⟩

/-- Concrete vector version. `y i` is a target representative. Whenever the
reduced image survives, the target representative agrees up to nonzero scalar.
When the image vanishes there is **no** constraint on `y i`. -/
theorem all_few_of_projective_compat {L : Finset ι} {x : ι → V} (y : ι → W) {m : ℕ}
    (cap : HyperplaneCap F L x m) (T : V →ₗ[F] W) (hT : T ≠ 0) (H : Submodule F W)
    (parallel : ∀ i ∈ L, T (x i) ≠ 0 → ∃ a : F, a ≠ 0 ∧ y i = a • T (x i)) :
    (L.filter (fun i => decide (y i ∈ H) ≠ sign T H)).card ≤ m := by
  apply all_few cap T hT H
  intro i hi hx
  obtain ⟨a, ha, hy⟩ := parallel i hi hx
  simp [hy, H.smul_mem_iff ha]

/-- A proper image versus a surjective transition really supplies opposite
signs for a *single* target hyperplane, even if the source spaces differ. -/
theorem exists_opposite_hyperplane {V' : Type*} [AddCommGroup V'] [Module F V']
    (T : V →ₗ[F] W) (U : V' →ₗ[F] W) (hT : ¬ Function.Surjective T) (hU : Function.Surjective U) :
    ∃ f : W →ₗ[F] F, f ≠ 0 ∧ sign T f.ker = true ∧ sign U f.ker = false := by
  obtain ⟨f, hf, hTf⟩ := T.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (range_eq_top.not.mpr hT))
  have hUf : ¬ U.range ≤ f.ker := by
    rw [range_eq_top.mpr hU, top_le_iff, ker_eq_top]
    exact hf
  exact ⟨f, hf, by simp [sign, hTf], by simp [sign, hUf]⟩

end E101.Weld.Residue
