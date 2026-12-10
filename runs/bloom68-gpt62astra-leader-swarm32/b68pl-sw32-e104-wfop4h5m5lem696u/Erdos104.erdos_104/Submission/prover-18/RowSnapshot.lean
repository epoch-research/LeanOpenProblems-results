import Submission.HeightGain

/-! # Simultaneous transfer of all finite support witnesses to a true row

A single representative row preserves every possible bilinear carrier conclusion on the
label set of a fixed sampled pattern. No specialization of its coefficients is needed.
-/

open Filter Finset
namespace Erdos104.RowField

variable {I : Type*} (U : Ultrafilter I) {K : I → Type*} [∀ i, Field (K i)]

/-- A nonzero dual coefficient vector annihilating the indicated feature rows. -/
def HasForm {F J d : Type*} [Field F] [Fintype d] (v : J → d → F) (s : Finset J) : Prop :=
  ∃ c : d → F, c ≠ 0 ∧ ∀ j ∈ s, ∑ a, v j a*c a = 0

/-- Descent of just the coefficient vector out of an arbitrary extension. -/
theorem descend_form {F L J d : Type*} [Field F] [Field L] [Algebra F L] [Fintype d]
    {v : J → d → F} {s : Finset J}
    (hv : HasForm (fun j a ↦ algebraMap F L (v j a)) s) : HasForm v s := by
  obtain ⟨c,hc,H⟩ := hv
  obtain ⟨b,hb⟩ : ∃ b, c b ≠ 0 := by by_contra! h; exact hc (funext h)
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_ne_zero F hb
  refine ⟨ℓ ∘ c,fun h ↦ hℓ (congrFun h b),?_⟩
  intro j hj
  have h := congrArg ℓ (H j hj)
  simpa only [← Algebra.smul_def,map_sum,map_smul,map_zero,smul_eq_mul,Function.comp_apply] using h

/-- With finitely many labels, one *actual* row of a sample works simultaneously for
every potentially marked subset (including the subset later selected in another limit). -/
theorem snapshot_forms {J d : Type*} [Finite J] [Fintype d] (v : J → d → ∀ i,K i) :
    ∀ᶠ i in U, ∀ s : Finset J, HasForm (fun j a ↦ lift U (v j a)) s →
      HasForm (fun j a ↦ v j a i) s := by
  classical
  apply eventually_all.mpr
  intro s
  by_cases hs : HasForm (fun j a ↦ lift U (v j a)) s
  · have h := descend_form (F:=Ring U K) (L:=Ext U K) (v:=fun j a ↦ mk U (v j a)) hs
    obtain ⟨c,hc,H⟩ := h
    choose C hC using fun a ↦ Ideal.Quotient.mk_surjective (c a)
    obtain ⟨b,hb⟩ : ∃ b, c b ≠ 0 := by by_contra! h; exact hc (funext h)
    have h0 : ∀ᶠ i in U, C b i ≠ 0 :=
      Ultrafilter.eventually_not.mpr (fun hh ↦ hb ((hC b).symm.trans ((mk_zero_iff U).mpr hh)))
    have h1 : ∀ᶠ i in U, ∀ j ∈ s, ∑ a, v j a i * C a i = 0 := by
      apply (eventually_all_finset s).mpr
      intro j hj
      have h2 : mk U (∑ a, v j a*C a) = 0 := by
        rw [map_sum]
        simpa only [map_mul,hC] using H j hj
      simpa only [Finset.sum_apply, Pi.mul_apply] using (mk_zero_iff U).mp h2
    filter_upwards [h0,h1] with i hi hh _
    exact ⟨fun a ↦ C a i, fun h ↦ hi (congrFun h b), hh⟩
  · exact Eventually.of_forall fun i h ↦ (hs h).elim

/-- Ordered feature tuple for the bilinear support test `zw,z,w,1`. -/
def quadRow {R : Type*} [One R] [Mul R] (z w : R) : Fin 4 → R := ![z*w,z,w,1]

/-- One shared finite sample compatibility condition for the first/second ultraproduct
interface: all subsets admitting any common form over the enlarged field already admit
some form over the original function field in almost every proper row. -/
theorem snapshot_quads {J : Type*} [Finite J] (z w : J → ∀ i,K i) :
    ∀ᶠ i in U, ∀ s : Finset J, HasForm (fun j ↦ quadRow (lift U (z j)) (lift U (w j))) s →
      HasForm (fun j ↦ quadRow (z j i) (w j i)) s := by
  have h := snapshot_forms U (fun j a ↦ quadRow (z j) (w j) a)
  have hg : (fun j a ↦ lift U (quadRow (z j) (w j) a)) =
      fun j ↦ quadRow (lift U (z j)) (lift U (w j)) := by
    funext j a; fin_cases a <;> simp [quadRow]
  rw [hg] at h
  exact h

end Erdos104.RowField
