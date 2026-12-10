import Submission.Proof.SingleWeakCollisionBasics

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

lemma sameTerm_expect (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4)
    {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) (hdeg : ∀ v, (K.degree v : ℝ) ≤ M)
    (hmin : ∀ p, role p = 0 → 0 < K.degree p → m ≤ K.degree p) (p b z : V) :
    (listLaw K).expect (fun B => ((sameTerm G K C H role p b z B).card : ℝ)) ≤
      cellDegree G K C H role p b z ^ 2 * (M^2*(Fintype.card V : ℝ)^5/m) := by
  by_cases he : (cellPorts G K C H role p b z).Nonempty
  · have hi := cell_nonempty_info G K C H role p b z he
    have hprob : (listLaw K).prob (SameEvent G K C H role p b z) ≤ 1/m := by
      calc
        _ ≤ (listLaw K).prob (fun B => B (p,0) = z) := (listLaw K).prob_mono (fun _ h => h.2)
        _ = 1/(K.degree p : ℝ) := list_coordinate_prob K p z 0 hi.2.2
        _ ≤ _ := div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1) le_rfl hm (hmin p hi.1 hi.2.1)
    have hc : ((sameFamily p (cellTargets G K C H role p b z)).card : ℝ) ≤
        (cellDegree G K C H role p b z * M)^2*(Fintype.card V : ℝ)^5 := by
      have hh : ((sameFamily p (cellTargets G K C H role p b z)).card : ℝ) ≤
        ((cellTargets G K C H role p b z).card : ℝ)^2*(Fintype.card V : ℝ)^5 := by
        exact_mod_cast sameFamily_card p (cellTargets G K C H role p b z)
      exact hh.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (cellTargets_card G K C H role p b z hdeg) 2) (by positivity))
    unfold sameTerm
    rw [expect_card_cond]
    calc
      _ ≤ (cellDegree G K C H role p b z*M)^2*(Fintype.card V : ℝ)^5*(1/m) :=
        mul_le_mul hc hprob ((listLaw K).prob_nonneg _) (by positivity)
      _ = _ := by ring
  · have hn (B : Lists V) : ¬ SameEvent G K C H role p b z B := fun h => he h.1
    simp only [sameTerm,if_neg (hn _),card_empty,Nat.cast_zero,FiniteLaw.expect_const]
    positivity


end SingleWeak
