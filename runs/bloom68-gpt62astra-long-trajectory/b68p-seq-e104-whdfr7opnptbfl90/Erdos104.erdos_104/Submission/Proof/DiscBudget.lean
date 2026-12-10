import Submission.Proof.DiscBudgetGlobal

/-! # Pole-envelope budget, also after changing the rational subfield

`degree_jetLossDiv_clock_le` and `finrank_le_degree_add_one` use the supplied
`RatFunc k`-algebra on `F`. `parameter_budget` instead accepts a basis over
`k⟮t⟯` for *any* transcendental `t`. It keeps the original `k`-places and the
original jet divisor on the left: no identification of two arbitrarily chosen
field structures or derivations is an input.
-/

namespace Audit104.DiscBudget
open Height LocalDeriv SpanWall Module IntermediateField
noncomputable section
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] {t : F}

/-- The new rational-function map is over the original constant field. -/
def parameterMap (ht : Transcendental k t) : RatFunc k →ₐ[k] F :=
  (k⟮t⟯).val.comp (RatFunc.algEquivOfTranscendental t ht).toAlgHom

@[simp] theorem parameterMap_X (ht : Transcendental k t) : parameterMap ht RatFunc.X = t :=
  RatFunc.algEquivOfTranscendental_X t ht

variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
  [FunctionField k F] [Fintype ι]

/-- Simultaneous quantitative estimates with respect to the new parameter.
The basis and its poles are unchanged by scalar transport; `t` need not be
unramified in the original presentation of the function field. -/
theorem parameter_budget (ht : Transcendental k t) (b : Basis ι k⟮t⟯ F) {A : Div k F}
    (hb : ∀ i, b i ∈ L A) :
    (parameterExcessDiv ht).degree ≤ 2 * A.degree ∧ finrank k⟮t⟯ F ≤ A.degree + 1 := by
  -- Freeze the *original* jet divisor by its intrinsic order characterization.
  let D := parameterExcessDiv ht
  have hD (P : Place k F) (a : Option k) (ha : Above P t a) :
      D P = ramificationIdx P t a - 1 := parameterExcessDiv_apply ht ha
  let e := RatFunc.algEquivOfTranscendental t ht
  let : Algebra (RatFunc k) F := (parameterMap ht).toRingHom.toAlgebra
  have : IsScalarTower k (RatFunc k) F := .of_algebraMap_eq fun c ↦ ((parameterMap ht).commutes c).symm
  have hT : clock k F = t := parameterMap_X ht
  have hs (c : k⟮t⟯) (x : F) : (e.symm c) • x = c • x := by
    change (e (e.symm c) : F) * x = (c : F) * x
    rw [e.apply_symm_apply]
  let b' := b.mapCoeffs e.symm.toRingEquiv hs
  have : FunctionField k F := Module.Finite.of_basis b'
  have hb' (i : ι) : b' i ∈ L A := by
    rw [show b' i = b i from b.mapCoeffs_apply _ _ i]; exact hb i
  have he : D = ramificationDiv k F := by
    ext P
    obtain ⟨a,ha,_⟩ := existsUnique_above P (clock_transcendental k F)
    rw [ramificationDiv_apply ha, hT]
    exact hD P a (hT ▸ ha)
  constructor
  · change D.degree ≤ _
    rw [he]; exact degree_ramificationDiv_le b' hb'
  · simpa only [finrank_eq_card_basis b, finrank_eq_card_basis b'] using finrank_le_degree_add_one b' hb'

/-- Finite-branch first-jet budget in any reparameterization, expressed in
the *given* ambient function-field structure. -/
theorem degree_jetLossDiv_parameter_le (ht : Transcendental k t) (b : Basis ι k⟮t⟯ F) {A : Div k F}
    (hb : ∀ i, b i ∈ L A) : (jetLossDiv ht 1).degree ≤ 2 * A.degree := by
  have h := (parameter_budget ht b hb).1
  rw [parameterExcessDiv, map_add] at h; omega

end
end Audit104.DiscBudget
