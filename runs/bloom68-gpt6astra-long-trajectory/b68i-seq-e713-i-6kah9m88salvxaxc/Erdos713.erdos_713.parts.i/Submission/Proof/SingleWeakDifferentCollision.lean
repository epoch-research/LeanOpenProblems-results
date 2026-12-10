import Submission.Proof.SingleWeakSameCollision

/-! Collision counts on unordered eight-sets. Each term includes actual
cell witnesses. Distinct-anchor middle events are factored before conditioning
on a clique. The four-index case is covered by discarding its fourth target. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable listFintype
variable {V : Type*} [Fintype V]

lemma differentTerm_expect (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4)
    {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) (hdeg : ∀ v, (K.degree v : ℝ) ≤ M)
    (hmin : ∀ p, role p = 0 → 0 < K.degree p → m ≤ K.degree p) (p p' b z z' : V) :
    (listLaw K).expect (fun B => ((differentTerm G K C H role p p' b z z' B).card : ℝ)) ≤
      (cellDegree G K C H role p b z * cellDegree G K C H role p' b z') *
        (M*(Fintype.card V : ℝ)^5/m^2) := by
  by_cases he : (cellPorts G K C H role p b z).Nonempty ∧ (cellPorts G K C H role p' b z').Nonempty ∧ p ≠ p'
  · have hi := cell_nonempty_info G K C H role p b z he.1
    have hi' := cell_nonempty_info G K C H role p' b z' he.2.1
    have hprob : (listLaw K).prob (DifferentEvent G K C H role p p' b z z') ≤ (1/m)^2 := by
      calc
        _ ≤ (listLaw K).prob (fun B => firstMiddle B p = z ∧ firstMiddle B p' = z') :=
          (listLaw K).prob_mono (fun _ h => h.2.2.2)
        _ = (1/(K.degree p : ℝ))*(1/(K.degree p' : ℝ)) := list_two_coordinates K p p' z z' he.2.2 hi.2.2 hi'.2.2
        _ ≤ (1/m)*(1/m) := mul_le_mul
          (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1) le_rfl hm (hmin p hi.1 hi.2.1))
          (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1) le_rfl hm (hmin p' hi'.1 hi'.2.1))
          (by positivity) (by positivity)
        _ = _ := by ring
    have hr1 : 0 ≤ cellDegree G K C H role p b z := Nat.cast_nonneg _
    have hr2 : 1 ≤ cellDegree G K C H role p' b z' := by
      dsimp [cellDegree]
      exact_mod_cast (Nat.succ_le_iff.2 (card_pos.2 he.2.1))
    have hc : ((differentFamily p p' (cellTargets G K C H role p b z)).card : ℝ) ≤
        cellDegree G K C H role p b z * cellDegree G K C H role p' b z' * M*(Fintype.card V : ℝ)^5 := by
      calc
        _ ≤ ((cellTargets G K C H role p b z).card : ℝ)*(Fintype.card V : ℝ)^5 := by
          exact_mod_cast differentFamily_card p p' (cellTargets G K C H role p b z)
        _ ≤ (cellDegree G K C H role p b z*M)*(Fintype.card V : ℝ)^5 :=
          mul_le_mul_of_nonneg_right (cellTargets_card G K C H role p b z hdeg) (by positivity)
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hr2 (mul_nonneg (mul_nonneg hr1 hM) (by positivity : (0 : ℝ) ≤ (Fintype.card V : ℝ)^5))
          nlinarith
    unfold differentTerm
    rw [expect_card_cond]
    calc
      _ ≤ (cellDegree G K C H role p b z * cellDegree G K C H role p' b z' * M*(Fintype.card V : ℝ)^5)*(1/m)^2 :=
        mul_le_mul hc hprob ((listLaw K).prob_nonneg _) (by
          have : 0 ≤ cellDegree G K C H role p' b z' := Nat.cast_nonneg _
          positivity)
      _ = _ := by ring
  · have hn (B : Lists V) : ¬ DifferentEvent G K C H role p p' b z z' B := fun h => he ⟨h.1,h.2.1,h.2.2.1⟩
    simp only [differentTerm,if_neg (hn _),card_empty,Nat.cast_zero,FiniteLaw.expect_const]
    have hr1 : 0 ≤ cellDegree G K C H role p b z := Nat.cast_nonneg _
    have hr2 : 0 ≤ cellDegree G K C H role p' b z' := Nat.cast_nonneg _
    positivity


end SingleWeak
