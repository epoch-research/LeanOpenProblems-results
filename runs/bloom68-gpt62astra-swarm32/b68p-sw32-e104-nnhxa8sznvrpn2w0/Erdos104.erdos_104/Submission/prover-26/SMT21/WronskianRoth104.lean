import Submission.SMT21.WronskianLocal104
import Submission.SMT21.AnchorSpaces104
import Submission.Foundation19.FieldTheory.FunctionField.Divisor.ProductFormula

/-! # Fixed-place approximation to a finite set of function-field targets -/

open scoped WithZero BigOperators
open TauCeti TauCeti.AlgebraicGeometry
open Finset

namespace Erdos104.Wronskian

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- A change of generators over the base field changes a Wronskian by a base-field factor. -/
theorem wr_span_factor (D : Derivation K F F) {n : ℕ} (f g : Fin n → F)
    (hfg : ∀ j, f j ∈ Submodule.span K (Set.range g)) :
    ∃ c : K, wr D f = algebraMap K F c * wr D g := by
  classical
  choose C hC using fun j => (Submodule.mem_span_range_iff_exists_fun K).1 (hfg j)
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => C j i
  have hiter (m : ℕ) (j : Fin n) : D^[m] (f j) = ∑ i, C j i • D^[m] (g i) := by
    induction m with
    | zero => exact (hC j).symm
    | succ m ih => simp only [Function.iterate_succ_apply', ih, map_sum, D.map_smul]
  have hm : mat D f = mat D g * (algebraMap K F).mapMatrix M := by
    ext i j
    simpa only [mat, M, RingHom.mapMatrix_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply,
      Algebra.smul_def, mul_comm] using hiter i.val j
  exact ⟨M.det, by rw [wr, hm, Matrix.det_mul, ← RingHom.map_det, mul_comm, wr]⟩

/-- If appending `f u` to `v` causes dependence, `f` is the quotient of subsections. -/
theorem append_indep_of_no_quot {m k : ℕ} {u : Fin m → F} {v : Fin k → F}
    (hu : LinearIndependent K u) (hv : LinearIndependent K v) (f : F)
    (hquot : ∀ x ∈ Submodule.span K (Set.range v), ∀ y ∈ Submodule.span K (Set.range u),
      y ≠ 0 → f ≠ x/y) : LinearIndependent K (Fin.append v (fun j => f*u j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let x := ∑ i : Fin k, c (i.castAdd m) • v i
  let y := ∑ j : Fin m, c (j.natAdd k) • u j
  have hxy : x + f*y = 0 := by
    simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, y, x, Finset.mul_sum,
      mul_smul_comm] using hc
  have hy : y = 0 := by
    by_contra hy
    have hxmem : -x ∈ Submodule.span K (Set.range v) :=
      Submodule.neg_mem _ <| (Submodule.mem_span_range_iff_exists_fun K).2 ⟨_,rfl⟩
    have hymem : y ∈ Submodule.span K (Set.range u) :=
      (Submodule.mem_span_range_iff_exists_fun K).2 ⟨_,rfl⟩
    exact hquot _ hxmem _ hymem hy <| (eq_div_iff hy).2 (by linear_combination hxy)
  have hx : x = 0 := by simpa [hy] using hxy
  exact Fin.addCases (Fintype.linearIndependent_iff.1 hv (fun i => c (i.castAdd m)) hx)
    (Fintype.linearIndependent_iff.1 hu (fun j => c (j.natAdd k)) hy)

/-- Changing `f` to `f-a` in the appended block is a constant linear basis change. -/
theorem mem_span_shifted {m k : ℕ} (u : Fin m → F) (v : Fin k → F) (a f : F)
    (hav : ∀ j, a * u j ∈ Submodule.span K (Set.range v)) :
    ∀ i, (Fin.append v (fun j => f*u j)) i ∈
      Submodule.span K (Set.range (Fin.append v (fun j => (f-a)*u j))) := by
  let S := Submodule.span K (Set.range (Fin.append v (fun j => (f-a)*u j)))
  have hv (j : Fin k) : v j ∈ S := Submodule.subset_span ⟨j.castAdd m, Fin.append_left ..⟩
  have hS : Submodule.span K (Set.range v) ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨j,rfl⟩; exact hv j
  refine Fin.addCases (fun j => by simpa only [Fin.append_left] using hv j) (fun j => ?_)
  have hfj : (f-a)*u j ∈ S := Submodule.subset_span ⟨j.natAdd k, Fin.append_right ..⟩
  rw [Fin.append_right]
  change f*u j ∈ S
  simpa only [sub_mul, sub_add_cancel] using S.add_mem hfj (hS (hav j))

section FunctionField

variable (H : IsFunctionField K F)

/-- Principal divisor extended to zero by zero. -/
noncomputable def div0 (x : F) : Divisor K F := by
  classical exact if hx : x = 0 then 0 else Divisor.principal H (Units.mk0 x hx)

@[simp] theorem div0_apply (x : F) (P : Place K F) : div0 H x P = P.ord x := by
  by_cases hx : x = 0
  · simp [div0, hx]
  · rw [div0, dif_neg hx]; exact Divisor.coeff_principal H (Units.mk0 x hx) P

@[simp] theorem div0_degree (x : F) : Divisor.degree (div0 H x) = 0 := by
  classical
  by_cases hx : x = 0
  · simp [div0, hx]
  · rw [div0, dif_neg hx, Divisor.degree_principal]

/-- Pole divisor and height, both `0` at the zero function. -/
noncomputable def poles0 (x : F) : Divisor K F := (div0 H x)⁻
noncomputable def height0 (x : F) : ℤ := Divisor.degree (poles0 H x)

@[simp] theorem poles0_apply (x : F) (P : Place K F) : poles0 H x P = max (-P.ord x) 0 := by
  change ((div0 H x)⁻).coeff P = _
  rw [WeilDivisor.coeff_negPart]; exact congrArg (fun i => max (-i) 0) (div0_apply H x P)

lemma poles0_nonneg (x : F) : 0 ≤ poles0 H x := fun P => by
  change 0 ≤ poles0 H x P; simp [poles0_apply]

lemma height0_nonneg (x : F) : 0 ≤ height0 H x := Divisor.degree_nonneg (poles0_nonneg H x)

lemma atLeast_iff_ord (P : Place K F) (x : F) (j : ℤ) :
    AtLeast P.valuation j x ↔ x = 0 ∨ j ≤ P.ord x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [AtLeast, P.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp]
    simp only [hx, false_or, neg_le_neg_iff]

lemma atLeast_neg_poles (P : Place K F) (x : F) : AtLeast P.valuation (-(poles0 H x P)) x := by
  rw [atLeast_iff_ord, poles0_apply]; exact Or.inr (by omega)

theorem poles0_mul_le (x y : F) : poles0 H (x*y) ≤ poles0 H x + poles0 H y := by
  intro P
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [hx, hy, Finsupp.add_apply, P.ord_mul, poles0_apply]
  omega

theorem height0_mul_le (x y : F) : height0 H (x*y) ≤ height0 H x + height0 H y := by
  exact (Divisor.strictMono_degree H).monotone (poles0_mul_le H x y) |>.trans_eq (Divisor.degree_add ..)

@[simp] lemma height0_inv (x : F) : height0 H x⁻¹ = height0 H x := by
  have h : poles0 H x⁻¹ = (div0 H x)⁺ := by
    ext P; change poles0 H x⁻¹ P = _; rw [poles0_apply, P.ord_inv, neg_neg]
    rw [WeilDivisor.coeff_posPart]; exact (congrArg (fun i => max i 0) (div0_apply H x P)).symm
  have := Divisor.degree_posPart_sub_degree_negPart (div0 H x)
  simp only [div0_degree, sub_eq_zero] at this
  exact (congrArg Divisor.degree h).trans this

lemma height0_div_le (x y : F) : height0 H (x/y) ≤ height0 H x + height0 H y := by
  simpa [div_eq_mul_inv] using height0_mul_le H x y⁻¹

end FunctionField
end Erdos104.Wronskian
