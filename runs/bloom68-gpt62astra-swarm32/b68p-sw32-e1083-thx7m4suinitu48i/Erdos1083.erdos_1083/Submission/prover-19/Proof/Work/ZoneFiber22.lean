import Submission.Proof.Work3.ZoneParams

/-! .                                              

                                                                         
                                                                       
                                                                                
                                                                            

                                                                         
                                                                            
                                                                  
-/

namespace Erdos1083.ZoneFiber22

open BareWitness ZoneChart Matrix
open scoped Matrix

/-- .                                                                              -/
noncomputable def signedForm (A k : ℕ) : LinearMap.BilinForm ℝ (ZLabel A k) :=
  let p : ZLabel A k →ₗ[ℝ] Vec (Fin A) := LinearMap.fst ℝ _ _
  let n : ZLabel A k →ₗ[ℝ] Vec (Fin A) := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
  let r : ZLabel A k →ₗ[ℝ] Vec (Fin (k + 1)) :=
    (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)
  (dotProductBilin ℝ ℝ).compl₁₂ p p -
    ((dotProductBilin ℝ ℝ).compl₁₂ n n + (dotProductBilin ℝ ℝ).compl₁₂ r r)

@[simp] theorem signedForm_apply {A k : ℕ} (u v : ZLabel A k) :
    signedForm A k u v = u.1 ⬝ᵥ v.1 - (u.2.1 ⬝ᵥ v.2.1 + u.2.2 ⬝ᵥ v.2.2) := rfl

/-- .                                                                      -/
theorem signedForm_isSymm (A k : ℕ) : (signedForm A k).IsSymm where
  eq u v := by
    rw [signedForm_apply, signedForm_apply, dotProduct_comm u.1 v.1,
      dotProduct_comm u.2.1 v.2.1, dotProduct_comm u.2.2 v.2.2]

variable {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (x : Vec (Fin (A + B - 1)))

/-- .                                                                              -/
theorem blueFiber_redFiber_dot {b q : ZLabel A (B - A)}
    (hb : b ∈ blueFiber hA hAB K x) (hq : q ∈ redFiber hA hAB K x) :
    b.1 ⬝ᵥ q.1 = b.2.1 ⬝ᵥ q.2.1 + b.2.2 ⬝ᵥ q.2.2 := by
  let y := x ∘ chartOrder hA hAB K.pivot
  obtain ⟨hg, ht⟩ := hb
  obtain ⟨t, hq'⟩ := hq
  have h := compatible_of_tests (chartMatrix_simple K.pivot y) ht hq'
  --                                                                
  have hr := congrArg (fun z => z ⬝ᵥ q.2.2) hg
  simp only [smul_dotProduct, smul_eq_mul] at hr
  rw [hr, add_comm (b.2.1 ⬝ᵥ q.2.1)]
  simpa only [twist_dot, extend_dot, zero_mul, zero_add] using h

/-- .                                                  -/
theorem blueFiber_le_redFiber : blueFiber hA hAB K x ≤ redFiber hA hAB K x :=
  fun _ hb => ⟨0, hb.2⟩

/-- .                                                                                     -/
theorem blueFiber_dot {b b' : ZLabel A (B - A)}
    (hb : b ∈ blueFiber hA hAB K x) (hb' : b' ∈ blueFiber hA hAB K x) :
    b.1 ⬝ᵥ b'.1 = b.2.1 ⬝ᵥ b'.2.1 + b.2.2 ⬝ᵥ b'.2.2 :=
  blueFiber_redFiber_dot hA hAB K x hb (blueFiber_le_redFiber hA hAB K x hb')

/-- .                                                                 -/
theorem blueFiber_null {b : ZLabel A (B - A)} (hb : b ∈ blueFiber hA hAB K x) :
    b.1 ⬝ᵥ b.1 = b.2.1 ⬝ᵥ b.2.1 + b.2.2 ⬝ᵥ b.2.2 :=
  blueFiber_dot hA hAB K x hb hb

/-- .                                                                                   -/
theorem blueFiber_totallyNull : (signedForm A (B - A)).restrict (blueFiber hA hAB K x) = 0 :=
  LinearMap.BilinForm.ext fun b b' =>
    sub_eq_zero.mpr (blueFiber_dot hA hAB K x b.property b'.property)

/-- .                                           -/
theorem redFiber_le_orthogonal_blueFiber :
    redFiber hA hAB K x ≤ (signedForm A (B - A)).orthogonal (blueFiber hA hAB K x) :=
  fun _ hq _ hb => sub_eq_zero.mpr (blueFiber_redFiber_dot hA hAB K x hb hq)

/-- .                                                                                    
                                                                                          -/
private theorem exists_twisted_test {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Mat ι}
    (hM : Simple M) (i j : ι) (c : Bool) (u : Vec ι) : ∃ w, Test M u (twist i j c w) := by
  let T : Vec ι →ₗ[ℝ] Vec ι :=
    { toFun := twist i j c
      map_add' v w := by
        funext l
        by_cases h : c = true ∧ l = i <;> simp [twist, h, add_comm]
      map_smul' := twist_smul i j c }
  let D := (M.mulVecLin + LinearMap.id).comp T
  have hd : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro w hw
    have h : M *ᵥ twist i j c w + twist i j c w = 0 := hw
    have ht : Test M 0 (twist i j c w) := by
      simpa only [Test, zero_add, zero_sub] using eq_neg_of_add_eq_zero_left h
    apply dotProduct_self_eq_zero.mp
    simpa only [twist_dot, zero_dotProduct] using (compatible_of_tests hM ht ht).symm
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hd (u - M *ᵥ u)
  change M *ᵥ T w + T w = u - M *ᵥ u at hw
  refine ⟨w, ?_⟩
  change M *ᵥ (u + T w) = u - T w
  rw [mulVec_add, eq_sub_iff_add_eq, add_assoc, hw]
  abel

/-- .                                                                          -/
theorem blueFiber_fst_surjective :
    Function.Surjective (fun b : blueFiber hA hAB K x => b.val.1) := by
  let y := x ∘ chartOrder hA hAB K.pivot
  let s := chartDir K y
  have hs : s ⬝ᵥ s = 1 := chartDir_unit K y
  intro u
  obtain ⟨w, hw⟩ :=
    exists_twisted_test (chartMatrix_simple K.pivot y) K.i K.j K.flip (extend u 0)
  have hz : s ⬝ᵥ (w none • s) = w none := by rw [dotProduct_smul, hs, smul_eq_mul, mul_one]
  have he : extend (fun l => w (some l)) (w none) = w := by funext r; cases r <;> rfl
  refine ⟨⟨(u, (fun l => w (some l)), w none • s), ?_⟩, rfl⟩
  change w none • s = (s ⬝ᵥ (w none • s)) • s ∧
    Test _ (extend u 0) (twist K.i K.j K.flip (extend _ (s ⬝ᵥ (w none • s))))
  rw [hz, he]
  exact ⟨rfl, hw⟩

/-- .                                                                         -/
theorem blueFiber_finrank : Module.finrank ℝ (blueFiber hA hAB K x) = A := by
  let U := blueFiber hA hAB K x
  let p : U →ₗ[ℝ] Vec (Fin A) := (LinearMap.fst ℝ _ _).comp U.subtype
  have hp : Function.Surjective p := blueFiber_fst_surjective hA hAB K x
  exact le_antisymm (chart_fiber_ranks hA hAB K x).1 (by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_surjective hp)

/-- .                                                                                   
                                                                                         -/
theorem blueFiber_comap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : V ≃ₗ[ℝ] ZLabel A (B - A)) (P : LinearMap.BilinForm ℝ V)
    (hP : ∀ u v, P u v = signedForm A (B - A) (e u) (e v)) :
    let U := (blueFiber hA hAB K x).comap e.toLinearMap
    (∀ u ∈ U, ∀ v ∈ U, P u v = 0) ∧ Module.finrank ℝ U = A :=
  ⟨fun u hu v hv => (hP u v).trans (sub_eq_zero.mpr (blueFiber_dot hA hAB K x hu hv)),
    (e.ofSubmodule' _).finrank_eq.trans (blueFiber_finrank hA hAB K x)⟩

end Erdos1083.ZoneFiber22
