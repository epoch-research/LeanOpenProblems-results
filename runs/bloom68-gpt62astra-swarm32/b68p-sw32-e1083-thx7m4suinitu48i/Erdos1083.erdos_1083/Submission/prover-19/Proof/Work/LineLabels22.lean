import Submission.Proof.Work.PolarCanonical5
import Submission.Proof.Work.RadicalCarrier22

/-! .                                                               

                                                                              
                                                                            
                                                                                
                                                               
-/

namespace Erdos1083.LineLabels22

open PolarClaims5 Submodule
open Module (finrank)
open QuadraticMap (associated)
open scoped RealInnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- .                                                                            -/
theorem line_test {U : Space (Dual V)} {S : Space V} {q b : V}
    (hU : ℝ ∙ associated Q q = U) (hS : ℝ ∙ b = S) :
    Annihilates U S ↔ associated Q q b = 0 := by
  rw [← hU, ← hS, Annihilates, span_singleton_le_iff_mem, mem_dualAnnihilator]
  exact span_singleton_le_iff_mem b (associated Q q).ker

/-- .                                                                          
                                         -/
theorem red_span {U : Space (Dual V)} {q : V} (hU : finrank ℝ U = 1)
    (hq : Q q < 0) (hmem : associated Q q ∈ U) : ℝ ∙ associated Q q = U := by
  refine (eq_span_singleton_of_mem_of_finrank_eq_one hU hmem ?_).symm
  intro hz
  exact hq.ne ((QuadraticMap.associated_eq_self_apply ℝ Q q).symm.trans (DFunLike.congr_fun hz q))

/-- .                                                                                -/
theorem exists_reds (X : Finset (Space (Dual V))) (hX : ∀ U ∈ X, finrank ℝ U = 1)
    (hneg : ∀ U ∈ X, ∃ q : V, Q q < 0 ∧ associated Q q ∈ U) :
    ∃ q : Space (Dual V) → V, ∀ U ∈ X, Q (q U) < 0 ∧ ℝ ∙ associated Q (q U) = U := by
  choose! q hq hmem using hneg
  exact ⟨q, fun U hU => ⟨hq U hU, red_span Q (hX U hU) (hq U hU) (hmem U hU)⟩⟩

/-- .                                                                           -/
theorem exists_blue [FiniteDimensional ℝ V] {S : Space V} (hS : RealCanon (associated Q) 0 S) :
    ∃ b : V, b ≠ 0 ∧ ℝ ∙ b = S ∧ Q b = 0 := by
  obtain ⟨hr, hn⟩ := RadicalCarrier22.carrier_zero_iff.mp hS
  obtain ⟨b, hb, hb0⟩ := exists_mem_ne_zero_of_ne_bot (one_le_finrank_iff.mp hr.ge)
  exact ⟨b, hb0, (eq_span_singleton_of_mem_of_finrank_eq_one hr hb hb0).symm,
    (QuadraticMap.associated_eq_self_apply ℝ Q b).symm.trans (hn b hb b hb)⟩

/-- .                                                                            
                      -/
theorem exists_blues [FiniteDimensional ℝ V] (Y : Finset (Space V))
    (hY : ∀ S ∈ Y, RealCanon (associated Q) 0 S) :
    ∃ b : Space V → V, ∀ S ∈ Y, b S ≠ 0 ∧ ℝ ∙ b S = S ∧ Q (b S) = 0 := by
  choose! b hb using fun S (hS : S ∈ Y) => exists_blue Q (hY S hS)
  exact ⟨b, hb⟩

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] (I : V ≃ₗ[ℝ] E × F)
  (hQ : ∀ x, Q x = ‖(I x).1‖ ^ 2 - ‖(I x).2‖ ^ 2)

include hQ

/-- .                                                                                       -/
theorem signed_polar (q b : V) : associated Q q b =
    ⟪(I b).1, (I q).1⟫ - ⟪(I b).2, (I q).2⟫ := by
  rw [QuadraticMap.associated_isSymm ℝ Q q b, QuadraticMap.associated_apply]
  simp only [Module.End.smul_def, QuadraticMap.half_moduleEnd_apply_eq_half_smul, smul_eq_mul,
    invOf_eq_inv, hQ, map_add, Prod.fst_add, Prod.snd_add, norm_add_sq_real]
  ring

/-- .                                                                                -/
theorem associated_injective : Function.Injective (associated Q) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.separatingLeft_iff_ker_eq_bot.mp
  intro q h
  have test (z : E × F) : ⟪z.1, (I q).1⟫ - ⟪z.2, (I q).2⟫ = 0 := by
    simpa only [signed_polar Q I hQ, LinearEquiv.apply_symm_apply] using h (I.symm z)
  apply I.map_eq_zero_iff.mp
  exact Prod.ext (by simpa [inner_self_eq_zero] using test ((I q).1, 0))
    (by simpa [inner_self_eq_zero] using test (0, (I q).2))

/-- .                                                                                 
                                                                                    -/
noncomputable def mapEquiv [FiniteDimensional ℝ V] : V ≃ₗ[ℝ] Dual V :=
  (associated Q).linearEquivOfInjective (associated_injective Q I hQ) Subspace.dual_finrank_eq.symm

@[simp] theorem mapEquiv_toLinearMap [FiniteDimensional ℝ V] :
    (mapEquiv Q I hQ).toLinearMap = associated Q := rfl

@[simp] theorem mapEquiv_apply [FiniteDimensional ℝ V] (q : V) :
    mapEquiv Q I hQ q = associated Q q := rfl

theorem associated_surjective [FiniteDimensional ℝ V] : Function.Surjective (associated Q) :=
  (mapEquiv Q I hQ).surjective

end Erdos1083.LineLabels22
