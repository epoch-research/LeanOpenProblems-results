import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith

/-!
# Affine coordinates on a grade-one slice

`chartOf` uses a basis of `ker (ℓ.domRestrict U)` for the directions of the slice.
Its origin is the *given* grade-one point; on the slice its inverse subtracts this
origin and takes basis coordinates. There is no positive-dimension assumption on `m`.

In a chart `c`, `c.pullback L` substitutes the coordinates of `L (c.F z)` and does
not increase total degree. `c.quadPoly B` evaluates to `B (c.F z) (c.F z)` and has
total degree at most two. For symmetric `B`, `c.quadPoly_ne_zero` shows it is
nonzero unless *all pairings* on `U` vanish.
-/

namespace RootSlice

noncomputable section

open MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The grade-one points in `U`, with no nullity condition imposed. -/
abbrev Slice (ℓ : V →ₗ[ℝ] ℝ) (U : Submodule ℝ V) := {x : V // x ∈ U ∧ ℓ x = 1}

/-- An origin on the slice and linear coordinates for all its directions. -/
structure Chart (ℓ : V →ₗ[ℝ] ℝ) (U : Submodule ℝ V) (m : ℕ) where
  x0 : V
  x0_mem : x0 ∈ U
  ell_x0 : ℓ x0 = 1
  dir : (Fin m → ℝ) ≃ₗ[ℝ] (ℓ.domRestrict U).ker

/-- Rank-nullity for the restricted functional, which is nonzero at `x0`. -/
theorem finrank_dir (ℓ : V →ₗ[ℝ] ℝ) (U : Submodule ℝ V) [FiniteDimensional ℝ U]
    {m : ℕ} (hdim : Module.finrank ℝ U = m + 1) {x0 : V} (hx0 : x0 ∈ U) (h1 : ℓ x0 = 1) :
    Module.finrank ℝ (ℓ.domRestrict U).ker = m := by
  have hn : ℓ.domRestrict U ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (⟨x0, hx0⟩ : U)
    change ℓ x0 = 0 at he
    exact one_ne_zero (h1.symm.trans he)
  exact Nat.add_right_cancel ((Module.Dual.finrank_ker_add_one_of_ne_zero hn).trans hdim)

/-- Choose a basis of the kernel; the origin is not chosen, but is exactly `x0`.
Finite dimensionality of `U` suffices (in particular it follows from that of `V`). -/
def chartOf (ℓ : V →ₗ[ℝ] ℝ) (U : Submodule ℝ V) [FiniteDimensional ℝ U] {m : ℕ}
    (hdim : Module.finrank ℝ U = m + 1) (x0 : V) (hx0 : x0 ∈ U) (h1 : ℓ x0 = 1) :
    Chart ℓ U m where
  x0 := x0
  x0_mem := hx0
  ell_x0 := h1
  dir := (Module.finBasisOfFinrankEq ℝ _ (finrank_dir ℓ U hdim hx0 h1)).equivFun.symm

namespace Chart

variable {ℓ : V →ₗ[ℝ] ℝ} {U : Submodule ℝ V} {m : ℕ} (c : Chart ℓ U m)

/-- The linear part, regarded as a map into the original ambient space. -/
def A : (Fin m → ℝ) →ₗ[ℝ] V := U.subtype.comp ((ℓ.domRestrict U).ker.subtype.comp c.dir.toLinearMap)

theorem A_injective : Function.Injective c.A := fun _ _ h =>
  c.dir.injective (Subtype.ext (Subtype.ext h))

theorem range_A : LinearMap.range c.A = U ⊓ ℓ.ker := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(c.dir z).val.property, (c.dir z).property⟩
  · rintro ⟨hx, hℓ⟩
    let u : (ℓ.domRestrict U).ker := ⟨⟨x, hx⟩, hℓ⟩
    refine ⟨c.dir.symm u, ?_⟩
    exact congrArg (fun v : (ℓ.domRestrict U).ker => (v.val : V)) (c.dir.apply_symm_apply u)

/-- The affine parametrization with the specified origin and kernel directions. -/
def F (z : Fin m → ℝ) : V := c.x0 + c.A z

@[simp] theorem F_zero : c.F 0 = c.x0 := by simp [F]

theorem F_mem (z : Fin m → ℝ) : c.F z ∈ U := U.add_mem c.x0_mem (c.dir z).val.property

@[simp] theorem ell_F (z : Fin m → ℝ) : ℓ (c.F z) = 1 := by
  rw [F, map_add, c.ell_x0, show ℓ (c.A z) = 0 from (c.dir z).property, add_zero]

theorem F_injective : Function.Injective c.F := fun _ _ h => c.A_injective (add_left_cancel h)

/-- A bijection onto the slice, with inverse obtained from the coordinates of `x - c.x0`. -/
def equiv : (Fin m → ℝ) ≃ Slice ℓ U where
  toFun z := ⟨c.F z, c.F_mem z, c.ell_F z⟩
  invFun x := c.dir.symm ⟨⟨x.val - c.x0, U.sub_mem x.property.1 c.x0_mem⟩, by
    change ℓ (x.val - c.x0) = 0
    rw [map_sub, x.property.2, c.ell_x0, sub_self]⟩
  left_inv z := by
    apply c.dir.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    apply Subtype.ext
    exact add_sub_cancel_left c.x0 (c.A z)
  right_inv x := by
    apply Subtype.ext
    change c.x0 + ((c.dir (c.dir.symm _)).val : V) = x.val
    rw [LinearEquiv.apply_symm_apply]
    exact add_sub_cancel _ _

@[simp] theorem equiv_apply_val (z : Fin m → ℝ) : (c.equiv z).val = c.F z := rfl

@[simp] theorem F_equiv_symm (x : Slice ℓ U) : c.F (c.equiv.symm x) = x.val :=
  congrArg Subtype.val (c.equiv.apply_symm_apply x)

theorem range_F : Set.range c.F = {x | x ∈ U ∧ ℓ x = 1} := by
  ext x
  exact ⟨fun ⟨z, hz⟩ => hz ▸ ⟨c.F_mem z, c.ell_F z⟩,
    fun hx => ⟨c.equiv.symm ⟨x, hx⟩, c.F_equiv_symm ⟨x, hx⟩⟩⟩

end Chart

section Nullity

variable (B : LinearMap.BilinForm ℝ V) (ℓ : V →ₗ[ℝ] ℝ) (U : Submodule ℝ V)
    {x0 : V} (hx0 : x0 ∈ U) (h1 : ℓ x0 = 1)

include hx0 h1

/-- A diagonal vanishing on the slice vanishes throughout `U`. Normalize vectors of
nonzero grade. In the missing kernel directions use the two slice points `x0 ± x`.
This step does not even require symmetry. -/
theorem diag_zero_of_slice (h : ∀ x ∈ U, ℓ x = 1 → B x x = 0) : ∀ x ∈ U, B x x = 0 := by
  intro x hx
  by_cases he : ℓ x = 0
  · have hp := h (x0 + x) (U.add_mem hx0 hx) (by simp [h1, he])
    have hm := h (x0 - x) (U.sub_mem hx0 hx) (by simp [h1, he])
    simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply] at hp hm
    linarith only [hp, hm, h x0 hx0 h1]
  · have hn := h ((ℓ x)⁻¹ • x) (U.smul_mem _ hx) (by simp [smul_eq_mul, he])
    simpa [LinearMap.smul_apply, smul_eq_mul, he] using hn

/-- For a symmetric form, testing the diagonal on the grade-one slice detects total
nullity, expressed as vanishing of *every pair* on the submodule. -/
theorem totallyNull_iff_slice (hs : B.IsSymm) :
    (∀ x ∈ U, ∀ y ∈ U, B x y = 0) ↔ (∀ x ∈ U, ℓ x = 1 → B x x = 0) := by
  refine ⟨fun h x hx _ => h x hx x hx, fun h x hx y hy => ?_⟩
  have hd := diag_zero_of_slice B ℓ U hx0 h1 h
  have hadd := hd (x + y) (U.add_mem hx hy)
  simp only [map_add, LinearMap.add_apply] at hadd
  linarith only [hadd, hd x hx, hd y hy, hs.eq x y]

end Nullity

/-- Substitution of affine polynomials cannot increase total degree. This holds over
any commutative semiring and needs no finiteness assumption on either variable type. -/
theorem totalDegree_bind₁_le_of_le_one {R σ τ : Type*} [CommSemiring R]
    (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ d.support, (g i ^ d i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ d.sum (fun _ n => n) := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d i) (hg i))
    _ ≤ p.totalDegree := le_totalDegree hd

namespace Chart

variable {ℓ : V →ₗ[ℝ] ℝ} {U : Submodule ℝ V} {m : ℕ} (c : Chart ℓ U m)

/-- The columns of the direction map. -/
def axis (i : Fin m) : V := c.A (Pi.basisFun ℝ (Fin m) i)

theorem A_eq_sum (z : Fin m → ℝ) : c.A z = ∑ i, z i • c.axis i := by
  simpa only [axis, Pi.basisFun_repr, map_sum, map_smul] using
    (congrArg c.A ((Pi.basisFun ℝ (Fin m)).sum_repr z)).symm

/-- The same affine parametrization explicitly expanded in its `m` columns. -/
theorem F_eq_sum (z : Fin m → ℝ) : c.F z = c.x0 + ∑ i, z i • c.axis i := by
  rw [F, c.A_eq_sum]

private theorem apply_F (q : V →ₗ[ℝ] ℝ) (z : Fin m → ℝ) :
    q (c.F z) = q c.x0 + ∑ i, z i * q (c.axis i) := by
  rw [c.F_eq_sum]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

/-- The polynomial representing a scalar linear readout in the affine coordinates. -/
def affinePoly (q : V →ₗ[ℝ] ℝ) : MvPolynomial (Fin m) ℝ :=
  C (q c.x0) + ∑ i, X i * C (q (c.axis i))

@[simp] theorem eval_affinePoly (q : V →ₗ[ℝ] ℝ) (z : Fin m → ℝ) :
    eval z (c.affinePoly q) = q (c.F z) := by
  simp only [affinePoly, map_add, eval_C, map_sum, map_mul, eval_X, c.apply_F]

theorem totalDegree_affinePoly_le (q : V →ₗ[ℝ] ℝ) : (c.affinePoly q).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

variable {σ : Type*}

/-- Coordinate polynomials for an arbitrary linear readout, all in the same chart.
Even an infinite target index type works: each input polynomial has finite support. -/
def coordPoly (L : V →ₗ[ℝ] (σ → ℝ)) (i : σ) : MvPolynomial (Fin m) ℝ :=
  c.affinePoly ((LinearMap.proj i).comp L)

@[simp] theorem eval_coordPoly (L : V →ₗ[ℝ] (σ → ℝ)) (i : σ) (z : Fin m → ℝ) :
    eval z (c.coordPoly L i) = L (c.F z) i := c.eval_affinePoly _ _

theorem totalDegree_coordPoly_le (L : V →ₗ[ℝ] (σ → ℝ)) (i : σ) :
    (c.coordPoly L i).totalDegree ≤ 1 := c.totalDegree_affinePoly_le _

/-- Polynomial substitution along `z ↦ L (c.F z)`. -/
def pullback (L : V →ₗ[ℝ] (σ → ℝ)) : MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial (Fin m) ℝ :=
  bind₁ (c.coordPoly L)

@[simp] theorem eval_pullback (L : V →ₗ[ℝ] (σ → ℝ)) (p : MvPolynomial σ ℝ) (z : Fin m → ℝ) :
    eval z (c.pullback L p) = eval (L (c.F z)) p := by
  calc
    _ = eval (fun i => eval z (c.coordPoly L i)) p := eval₂Hom_bind₁ (RingHom.id ℝ) _ _ _
    _ = _ := by simp

/-- In particular, `.trans hp` transports any given degree bound `hp : p.totalDegree ≤ k`. -/
theorem totalDegree_pullback_le (L : V →ₗ[ℝ] (σ → ℝ)) (p : MvPolynomial σ ℝ) :
    (c.pullback L p).totalDegree ≤ p.totalDegree :=
  totalDegree_bind₁_le_of_le_one _ (c.totalDegree_coordPoly_le L) p

/-- The diagonal of `B` on the chart: expand the first argument in columns, and use
an affine readout polynomial for the second. No symmetry is needed for this formula. -/
def quadPoly (B : LinearMap.BilinForm ℝ V) : MvPolynomial (Fin m) ℝ :=
  c.affinePoly (B c.x0) + ∑ i, X i * c.affinePoly (B (c.axis i))

@[simp] theorem eval_quadPoly (B : LinearMap.BilinForm ℝ V) (z : Fin m → ℝ) :
    eval z (c.quadPoly B) = B (c.F z) (c.F z) := by
  simp only [quadPoly, map_add, c.eval_affinePoly, map_sum, map_mul, eval_X]
  exact (c.apply_F (B.flip (c.F z)) z).symm

theorem totalDegree_quadPoly_le (B : LinearMap.BilinForm ℝ V) : (c.quadPoly B).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ((c.totalDegree_affinePoly_le _).trans (by decide))
    (totalDegree_finsetSum_le ?_))
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  exact Nat.add_le_add_left (c.totalDegree_affinePoly_le _) 1

/-- Non-total-nullity guarantees a *nonzero polynomial*, not just a degree bound. -/
theorem quadPoly_ne_zero (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm)
    (hn : ¬ (∀ x ∈ U, ∀ y ∈ U, B x y = 0)) : c.quadPoly B ≠ 0 := by
  intro hf
  apply hn
  apply (totallyNull_iff_slice B ℓ U c.x0_mem c.ell_x0 hs).2
  intro x hx h1
  let t : Slice ℓ U := ⟨x, hx, h1⟩
  have he := c.eval_quadPoly B (c.equiv.symm t)
  rw [hf, map_zero, c.F_equiv_symm] at he
  exact he.symm

/-- Packaged hypersurface witness in the same coordinates as the linear readouts. -/
theorem exists_quad (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm)
    (hn : ¬ (∀ x ∈ U, ∀ y ∈ U, B x y = 0)) :
    ∃ f : MvPolynomial (Fin m) ℝ, f ≠ 0 ∧ f.totalDegree ≤ 2 ∧
      ∀ z, eval z f = B (c.F z) (c.F z) :=
  ⟨c.quadPoly B, c.quadPoly_ne_zero B hs hn, c.totalDegree_quadPoly_le B, c.eval_quadPoly B⟩

end Chart

end

end RootSlice
