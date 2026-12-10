import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Projection

/-! # Bounded gauge correction in the real span of a log group

Do **not** bound the wire readings or pigeonhole a finitely generated unit
group. Project onto the span of log vectors, then subtract an integer
combination of an actual basis chosen from the image. This coarse cell
argument does not need to compute fundamental units, or to assume that the
image is a full lattice in the space of all readings. -/
namespace E101.Weld.Arithmetic
open Submodule Function Module
noncomputable section
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- One correction function on readings. For an edge from output reading
`X` to input reading `Y`, `L a + Y - X` is intrinsic, while `a + r X - r Y`
is the corrected coefficient (written in additive group notation). -/
theorem round_hom (L : G →+ V) : ∃ r : V → G, ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ X Y a,
    ‖L (a + r X - r Y)‖ ≤ A * ‖L a + Y - X‖ + 2*C := by
  classical
  obtain ⟨v,hv,hs,ind⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range L)
  let E := span ℝ (Set.range v)
  let B := Basis.span ind
  obtain ⟨F,hF⟩ := E.exists_isCompl
  let P : V →L[ℝ] E := LinearMap.toContinuousLinearMap (E.projectionOnto F hF)
  have mem (a : G) : L a ∈ E := by rw [show E = _ from hs]; exact subset_span (Set.mem_range_self a)
  have fix (a : G) : P (L a) = ⟨L a, mem a⟩ := projectionOnto_apply_of_mem_left hF (mem a)
  have lift : span ℤ (Set.range B) ≤ L.range.toIntSubmodule.comap (E.subtype.restrictScalars ℤ) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩; change ((B i : E) : V) ∈ Set.range L; simpa only [B,Basis.coe_span_apply] using hv i
  have step (X : V) : ∃ g : G, ‖P X + P (L g)‖ ≤ ∑ i, ‖B i‖ := by
    let k := ZSpan.floor B (P X)
    obtain ⟨g,hg⟩ : (k.val : V) ∈ L.range := lift k.property
    refine ⟨-g,?_⟩
    have e : P (L g) = k.val := Subtype.ext (by rw [fix]; exact hg)
    simpa only [map_neg,e,← sub_eq_add_neg,ZSpan.fract_apply,k] using (ZSpan.norm_fract_le B (P X))
  choose r hr using step
  refine ⟨r,‖P‖,∑ i, ‖B i‖,P.opNorm_nonneg,Finset.sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro X Y a
  let a' := a + r X - r Y
  calc ‖L a'‖ = ‖P (L a')‖ := by rw [fix]; rfl
       _ = ‖P (L a + Y - X) + (P X + P (L (r X))) - (P Y + P (L (r Y)))‖ := by
         congr 1; simp only [a',map_sub,map_add]; abel
       _ ≤ (‖P (L a + Y - X)‖ + ‖P X + P (L (r X))‖) + ‖P Y + P (L (r Y))‖ :=
         (norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
       _ ≤ _ := by linarith only [P.le_opNorm (L a + Y - X),hr X,hr Y]

end
end E101.Weld.Arithmetic
