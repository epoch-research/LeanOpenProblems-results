import Submission.Proof.MatchedSliceReading
import Submission.Proof.HeightCalibrateBudget

/-! The physical mark has quotient exactly ℂ. All ordinary Gaussian
constants are fixed, enough to identify Cartesian readings. The complex
slice constants as a whole are not fixed by this two-level specialization. -/
namespace Audit104.MatchedSlice.Model
noncomputable section
open MvPolynomial LayerWall LocalDeriv JetDeform HeightCalibrate
open scoped ComplexConjugate IntermediateField Audit104.SliceLine Audit104.JetDeform
variable {k : Type} [Field k] [Algebra k ℂ] {b : ℕ} {ι I E : Type*} {s : Fin b → ℂ}
  {δ : Derivation k ℂ ℂ} {f : ι → Row b k} (M : Model s δ f)

/-- Representatives for physical constants through the *physical copy* of
ℂ in the lift. Not in general the input scalar of `algebraMap ℂ M.field`. -/
theorem physical_constant (c : ℂ) :
    M.mark.Matches (algebraMap ℂ M.field (M.embed (physicalMap M.lift c))) c := by
  apply M.match_two (y := physicalMap M.lift c) <;> simp [Reads,physicalMap]

theorem residue_onto : Function.Surjective M.mark.ev := fun c ↦
  ⟨(M.physical_constant c).entry,(M.physical_constant c).read_entry⟩

def physicalResidueEquiv : M.mark.reg ⧸ RingHom.ker M.mark.ev ≃+* ℂ :=
  RingHom.quotientKerEquivOfSurjective M.residue_onto

theorem small_constant {c : ℂ} (hc : c ∈ k⟮Complex.I⟯) : M.mark.Matches (algebraMap ℂ M.field c) c := by
  simpa only [M.oriented (⟨c,hc⟩ : k⟮Complex.I⟯)] using M.physical_constant c

/-- Cartesian reading without the stronger `HeightCalibrate.AtConstants`
premise. This works even when all given rows have rational coefficients. -/
theorem cart_read {p : Split b k} {z : ℂ} (fit : Split.Fits p s z) (axis : Bool) : M.mark.Matches
    (cart (p.point M.evalHom) axis) ((if axis then z.im else z.re : ℝ) : ℂ) := by
  obtain ⟨⟨hx,hy⟩,_⟩ := M.split_jet fit
  have two : (2 : ℂ) ∈ k⟮Complex.I⟯ := (k⟮Complex.I⟯).natCast_mem 2
  cases axis
  · have h := (hx.add hy).mul (M.small_constant ((k⟮Complex.I⟯).inv_mem two))
    simpa only [cart,Bool.false_eq_true,if_false,Split.point,val,map_inv₀,map_ofNat,div_eq_mul_inv,
      Complex.re_eq_add_conj] using h
  · have h := (hx.sub hy).mul (M.small_constant ((k⟮Complex.I⟯).inv_mem ((k⟮Complex.I⟯).mul_mem two
      (IntermediateField.mem_adjoin_simple_self k Complex.I))))
    simpa only [cart,if_true,Split.point,val,map_inv₀,map_mul,map_ofNat,div_eq_mul_inv,Complex.im_eq_sub_conj] using h

/-- Why one should not replace the composed mark by a ℂ-place fixing every
slice constant: the embedded auxiliary uniformizer is nonzero but reads 0. -/
theorem killed_constant : ∃ c : ℂ, c ≠ 0 ∧ M.mark.Matches (algebraMap ℂ M.field c) 0 := by
  let π := uniformizer M.lift.place
  have ho : M.lift.place.ord π = 1 := ord_uniformizer _
  have hn : π ≠ 0 := fun h ↦ by simp [h] at ho
  refine ⟨M.embed π,(map_ne_zero M.embed).mpr hn,M.match_two (y := π) (by simp [Reads]) ?_⟩
  simpa only [Reads,map_zero,sub_zero] using (M.lift.place.valuation_lt_one_iff_ord_pos hn).mpr (by omega)

theorem not_atConstants {pos : I → ℂ} {center : E → ℂ} {edge : I → E → Prop} (A : Chart s f pos center edge) :
    ¬AtConstants (M.reading A) := by
  intro h; obtain ⟨c,hc,zero⟩ := M.killed_constant
  exact hc ((show M.mark.Matches (algebraMap ℂ M.field c) c from h c).unique zero)

end
end Audit104.MatchedSlice.Model
