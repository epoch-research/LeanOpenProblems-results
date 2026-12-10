import Submission.Proof.PacketPlaneWall

/-! # Reading a moving branch divisor in the unsaturated compositum

The fields on either side can be complete algebraic covers.  A collision is
made in their residues only. In particular the order test is valid for an
arbitrary square-root witness in the *whole* compositum. -/
namespace Audit104.PacketCurve
noncomputable section
open ChordDivisor PacketPlane IntermediateField PowerSeries Height
open scoped LaurentSeries PowerSeries Classical
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
  {P Z : IntermediateField k Ω}

/-- Linear factor with its two coefficients in the two prescribed marginals. -/
abbrev factor (t : Z) (u : P) := right P Z t - left P Z u

theorem factor_ne (t : Z) (ht : Transcendental k t) (ind : PairFree P Z) (u : P) :
    factor t u ≠ 0 := by
  have free := PairFree.indep P Z ind (algebraicIndependent_unique_type_iff (x := fun _ : Unit ↦ t) |>.mpr ht)
  intro h; apply free.transcendental (); change IsAlgebraic P (t:Ω)
  exact (show (t:Ω) = u from congrArg Subtype.val (sub_eq_zero.mp h)) ▸ isAlgebraic_algebraMap u

private theorem factor_order {b : Z →ₐ[k] Ω} {t : Z} (S : Chart P Z P.val b t)
    {u : P} (e : P.val u = b t) (v : P) :
    (S.place e).ord (factor t v) = if u=v then 1 else 0 := by
  rw [S.ord_image]; split_ifs with eq
  · subst v; rw [S.uniformizer_image e,HahnSeries.order_single one_ne_zero]
  · have im : S.embed (factor t v) = ((C (u:Ω)+X-C (v:Ω) : Ω⟦X⟧) : Ω⸨X⸩) := by
      rw [factor,map_sub,S.onRight,S.onLeft,S.line,← e,PowerSeries.coe_sub]; rfl
    rw [im]; apply series_order (n := 0) _ (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
    simp only [coeff_zero_eq_constantCoeff,map_sub,map_add,constantCoeff_C,constantCoeff_X,add_zero]
    exact sub_ne_zero.mpr (P.val.injective.ne eq)

private theorem ord_prod {F : Type*} [Field F] [Algebra k F] (v : Place k F) {ι : Type*}
    (g : ι → F) (ng : ∀ i, g i ≠ 0) (T : Finset ι) :
    v.ord (∏ u ∈ T, g u) = ∑ u ∈ T, v.ord (g u) := by
  induction T using Finset.induction_on with
  | empty => simp [v.ord_one]
  | insert x t hx ih => rw [Finset.prod_insert hx,Finset.sum_insert hx,v.ord_mul (ng x) (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ ng i)),ih]

/-- A square ratio of two products of distinct moving linear factors has
identical branch locations, even after adjoining both entire separate fields. -/
theorem same_locations [CharZero k] [IsAlgClosed k] [IsAlgClosed Ω] [IsAlgClosed P] [IsAlgClosed Z]
    {t : Z} (ht : Transcendental k t) (ind : PairFree P Z) {U V : Finset P}
    (hu : ∀ u∈U, Transcendental k u) (hv : ∀ v∈V, Transcendental k v)
    (sq : IsSquare ((∏ u ∈ U, factor t u) / ∏ v ∈ V, factor t v)) : U=V := by
  have incl {U V : Finset P} (hu : ∀ u∈U, Transcendental k u)
      (sq : IsSquare ((∏ u ∈ U, factor t u) / ∏ v ∈ V, factor t v)) : U ⊆ V := by
    intro u um; by_contra vm
    obtain ⟨j,hj⟩ := exists_sheet (clock_parameter ht) (hu u um)
    obtain ⟨S⟩ := fiber ht ind j
    have e : P.val u = S.b t := (S.prescribed (clock k t) |>.trans (congrArg Subtype.val hj)).symm
    have ord (T : Finset P) : (S.chart.place e).ord (∏ v ∈ T, factor t v) = if u∈T then 1 else 0 := by
      rw [ord_prod _ _ (factor_ne t ht ind)]; simp only [factor_order S.chart e]; simp
    exact class_obstruction _ (.inr (by simpa only [if_pos um] using ord U))
      (Finset.prod_ne_zero_iff.mpr (fun v _ ↦ factor_ne t ht ind v)) (by simpa only [if_neg vm] using ord V) sq
  exact Finset.Subset.antisymm (incl hu sq) (incl hv (by simpa only [inv_div] using sq.inv))

end
end Audit104.PacketCurve
