import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionCounting

/-! Exact finite all-host projection bounds: 32 three-free cases and two
three-free/one-neighbor cases. No double-cover freeness is assumed. -/
noncomputable section
namespace FanoExtraction
open BinaryPolarity
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {V : Type*} (G : SimpleGraph V) [Fintype V]

lemma collision_case_bound {D : ℕ} (hdeg : ∀ v, G.degree v ≤ D) (k : Fin 34) :
    Fintype.card (Collision G (collisionPair k).1 (collisionPair k).2) ≤
      if k = 23 ∨ k = 28 then Fintype.card V ^ 3 * D else Fintype.card V ^ 3 := by
  fin_cases k
  · change Fintype.card (Collision G 0 9) ≤ _
    exact collision_card_three G 0 9 7 8 13 (recovery_00 G)
  · change Fintype.card (Collision G 0 11) ≤ _
    exact collision_card_three G 0 11 1 12 4 (recovery_01 G)
  · change Fintype.card (Collision G 0 12) ≤ _
    exact collision_card_three G 0 12 7 9 10 (recovery_02 G)
  · change Fintype.card (Collision G 0 13) ≤ _
    exact collision_card_three G 0 13 7 9 8 (recovery_03 G)
  · change Fintype.card (Collision G 0 14) ≤ _
    exact collision_card_three G 0 14 7 9 8 (recovery_04 G)
  · change Fintype.card (Collision G 1 8) ≤ _
    exact collision_card_three G 1 8 0 2 13 (recovery_05 G)
  · change Fintype.card (Collision G 1 10) ≤ _
    exact collision_card_three G 1 10 0 12 5 (recovery_06 G)
  · change Fintype.card (Collision G 1 12) ≤ _
    exact collision_card_three G 1 12 7 8 11 (recovery_07 G)
  · change Fintype.card (Collision G 1 13) ≤ _
    exact collision_card_three G 1 13 7 8 9 (recovery_08 G)
  · change Fintype.card (Collision G 1 14) ≤ _
    exact collision_card_three G 1 14 7 8 9 (recovery_09 G)
  · change Fintype.card (Collision G 2 7) ≤ _
    exact collision_card_three G 2 7 10 1 3 (recovery_10 G)
  · change Fintype.card (Collision G 2 10) ≤ _
    exact collision_card_three G 2 10 7 9 12 (recovery_11 G)
  · change Fintype.card (Collision G 2 11) ≤ _
    exact collision_card_three G 2 11 7 8 12 (recovery_12 G)
  · change Fintype.card (Collision G 2 13) ≤ _
    exact collision_card_three G 2 13 7 8 9 (recovery_13 G)
  · change Fintype.card (Collision G 2 14) ≤ _
    exact collision_card_three G 2 14 7 8 9 (recovery_14 G)
  · change Fintype.card (Collision G 3 8) ≤ _
    exact collision_card_three G 3 8 0 9 4 (recovery_15 G)
  · change Fintype.card (Collision G 3 9) ≤ _
    exact collision_card_three G 3 9 7 8 13 (recovery_16 G)
  · change Fintype.card (Collision G 3 10) ≤ _
    exact collision_card_three G 3 10 0 9 6 (recovery_17 G)
  · change Fintype.card (Collision G 3 11) ≤ _
    exact collision_card_three G 3 11 7 8 12 (recovery_18 G)
  · change Fintype.card (Collision G 4 7) ≤ _
    exact collision_card_three G 4 7 10 1 3 (recovery_19 G)
  · change Fintype.card (Collision G 4 9) ≤ _
    exact collision_card_three G 4 9 7 8 13 (recovery_20 G)
  · change Fintype.card (Collision G 4 10) ≤ _
    exact collision_card_three G 4 10 7 11 13 (recovery_21 G)
  · change Fintype.card (Collision G 4 12) ≤ _
    exact collision_card_three G 4 12 7 8 11 (recovery_22 G)
  · change Fintype.card (Collision G 4 14) ≤ _
    exact collision_card_three_neighbor G 4 14 11 hdeg (recovery_23 G)
  · change Fintype.card (Collision G 5 7) ≤ _
    exact collision_card_three G 5 7 8 1 3 (recovery_24 G)
  · change Fintype.card (Collision G 5 8) ≤ _
    exact collision_card_three G 5 8 7 9 14 (recovery_25 G)
  · change Fintype.card (Collision G 5 11) ≤ _
    exact collision_card_three G 5 11 7 10 14 (recovery_26 G)
  · change Fintype.card (Collision G 5 12) ≤ _
    exact collision_card_three G 5 12 7 10 9 (recovery_27 G)
  · change Fintype.card (Collision G 5 13) ≤ _
    exact collision_card_three_neighbor G 5 13 9 hdeg (recovery_28 G)
  · change Fintype.card (Collision G 6 7) ≤ _
    exact collision_card_three G 6 7 8 1 3 (recovery_29 G)
  · change Fintype.card (Collision G 6 8) ≤ _
    exact collision_card_three G 6 8 7 11 12 (recovery_30 G)
  · change Fintype.card (Collision G 6 9) ≤ _
    exact collision_card_three G 6 9 7 10 12 (recovery_31 G)
  · change Fintype.card (Collision G 6 13) ≤ _
    exact collision_card_three G 6 13 7 10 11 (recovery_32 G)
  · change Fintype.card (Collision G 6 14) ≤ _
    exact collision_card_three G 6 14 7 10 11 (recovery_33 G)

/-- The finite collision bound from the fresh independent certificate. -/
theorem ordinary_collision_bound {D : ℕ} (hdeg : ∀ v, G.degree v ≤ D) :
    Fintype.card {f : RegularLift G // ¬ Function.Injective f.val} ≤
      32 * Fintype.card V ^ 3 + 2 * Fintype.card V ^ 3 * D := by
  let enc : {f : RegularLift G // ¬ Function.Injective f.val} →
      Σ k : Fin 34, Collision G (collisionPair k).1 (collisionPair k).2 := fun f =>
    ⟨Classical.choose (noninjective_covered G f.val.property f.property),
      f.val, Classical.choose_spec (noninjective_covered G f.val.property f.property)⟩
  have hi : Function.Injective enc := by
    intro f g he
    apply Subtype.ext
    exact congrArg (fun z : Σ k : Fin 34, Collision G (collisionPair k).1 (collisionPair k).2 =>
      z.2.val) he
  calc
    _ ≤ ∑ k : Fin 34, Fintype.card (Collision G (collisionPair k).1 (collisionPair k).2) := by
      simpa only [Fintype.card_sigma] using Fintype.card_le_of_injective enc hi
    _ ≤ ∑ k : Fin 34, if k = 23 ∨ k = 28 then Fintype.card V ^ 3 * D
        else Fintype.card V ^ 3 :=
      Finset.sum_le_sum (fun k _ => collision_case_bound G hdeg k)
    _ = 32 * Fintype.card V ^ 3 + 2 * Fintype.card V ^ 3 * D := by
      rw [Finset.sum_ite]
      simp only [Finset.sum_const, smul_eq_mul]
      have h₁ : (Finset.univ.filter (fun k : Fin 34 => k = 23 ∨ k = 28)).card = 2 := by decide
      have h₂ : (Finset.univ.filter (fun k : Fin 34 => ¬ (k = 23 ∨ k = 28))).card = 32 := by decide
      rw [h₁,h₂]
      ring

lemma IsRegular.not_injective_of_free {f : Fin 15 → V} (hf : IsRegular G f)
    (hfree : H2.Free G) : ¬ Function.Injective f := by
  intro hi
  exact hfree ⟨{ toHom := { toFun := f, map_rel' := fun h => hf.map_adj _ _ h }
                 injective' := hi }⟩

/-- In an ordinary H2-free graph, every regular lift belongs to the collision
count. This is NOT a claim that its double cover is H2-free. -/
theorem regular_lifts_bound_of_free {D : ℕ} (hdeg : ∀ v, G.degree v ≤ D)
    (hfree : H2.Free G) :
    Fintype.card (RegularLift G) ≤ 32 * Fintype.card V ^ 3 + 2 * Fintype.card V ^ 3 * D := by
  let e : RegularLift G → {f : RegularLift G // ¬ Function.Injective f.val} :=
    fun f => ⟨f, f.property.not_injective_of_free G hfree⟩
  have hi : Function.Injective e := fun _ _ h => congrArg Subtype.val h
  exact (Fintype.card_le_of_injective e hi).trans (ordinary_collision_bound G hdeg)

end FanoExtraction
