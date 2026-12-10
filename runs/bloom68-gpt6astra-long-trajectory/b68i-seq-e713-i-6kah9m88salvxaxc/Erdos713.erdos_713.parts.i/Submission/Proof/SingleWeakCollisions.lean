import Submission.Proof.SingleWeakDifferentCollision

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

lemma sameBad_expect (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (role : V → Fin 4)
    {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) (hdeg : ∀ v, (K.degree v : ℝ) ≤ M)
    (hmin : ∀ p, role p = 0 → 0 < K.degree p → m ≤ K.degree p) :
    (listLaw K).expect (fun B => ((sameBad G K C H role B).card : ℝ)) ≤
      (C : ℝ)^2*H*M^2*(Fintype.card V : ℝ)^7/m := by
  let n : ℝ := Fintype.card V
  let c := M^2*n^5/m
  have hc : 0 ≤ c := by dsimp [c,n]; positivity
  have hsum : (listLaw K).expect (fun B => ((sameBad G K C H role B).card : ℝ)) ≤
      ∑ b : V, ∑ p : V, ∑ z : V, cellDegree G K C H role p b z ^ 2 * c := by
    refine (expect_card_biUnion (listLaw K) (univ : Finset V)
      (fun b B => univ.biUnion fun p => univ.biUnion fun z => sameTerm G K C H role p b z B)).trans ?_
    apply sum_le_sum
    intro b _
    refine (expect_card_biUnion (listLaw K) (univ : Finset V)
      (fun p B => univ.biUnion fun z => sameTerm G K C H role p b z B)).trans ?_
    apply sum_le_sum
    intro p _
    refine (expect_card_biUnion (listLaw K) (univ : Finset V)
      (fun z B => sameTerm G K C H role p b z B)).trans ?_
    exact sum_le_sum (fun z _ => sameTerm_expect G K C H role hM hm hdeg hmin p b z)
  calc
    _ ≤ (∑ b : V, ∑ p : V, ∑ z : V, cellDegree G K C H role p b z ^ 2)*c := by simpa only [sum_mul] using hsum
    _ ≤ ((H : ℝ)*totalCells G K C H role)*c := mul_le_mul_of_nonneg_right (cell_second_moment G K hKG C H role) hc
    _ ≤ ((H : ℝ)*((C : ℝ)^2*n^2))*c := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (totalCells_le G K hKG C H role) (Nat.cast_nonneg _)) hc
    _ = _ := by dsimp [c,n]; ring

lemma differentBad_expect (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (role : V → Fin 4)
    {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) (hdeg : ∀ v, (K.degree v : ℝ) ≤ M)
    (hmin : ∀ p, role p = 0 → 0 < K.degree p → m ≤ K.degree p) :
    (listLaw K).expect (fun B => ((differentBad G K C H role B).card : ℝ)) ≤
      (C : ℝ)^2*M^5*(Fintype.card V : ℝ)^6/m^2 := by
  let n : ℝ := Fintype.card V
  let c := M*n^5/m^2
  have hc : 0 ≤ c := by dsimp [c,n]; positivity
  have hsum : (listLaw K).expect (fun B => ((differentBad G K C H role B).card : ℝ)) ≤
      ∑ b : V, ∑ p : V, ∑ z : V, ∑ p' : V, ∑ z' : V,
        (cellDegree G K C H role p b z * cellDegree G K C H role p' b z')*c := by
    refine (expect_card_biUnion (listLaw K) (univ : Finset V)
      (fun b B => univ.biUnion fun p => univ.biUnion fun z => univ.biUnion fun p' =>
        univ.biUnion fun z' => differentTerm G K C H role p p' b z z' B)).trans ?_
    apply sum_le_sum
    intro b _
    refine (expect_card_biUnion (listLaw K) (univ : Finset V)
      (fun p B => univ.biUnion fun z => univ.biUnion fun p' =>
        univ.biUnion fun z' => differentTerm G K C H role p p' b z z' B)).trans ?_
    apply sum_le_sum
    intro p _
    refine (expect_card_biUnion (listLaw K) (univ : Finset V)
      (fun z B => univ.biUnion fun p' => univ.biUnion fun z' => differentTerm G K C H role p p' b z z' B)).trans ?_
    apply sum_le_sum
    intro z _
    refine (expect_card_biUnion (listLaw K) (univ : Finset V)
      (fun p' B => univ.biUnion fun z' => differentTerm G K C H role p p' b z z' B)).trans ?_
    apply sum_le_sum
    intro p' _
    refine (expect_card_biUnion (listLaw K) (univ : Finset V)
      (fun z' B => differentTerm G K C H role p p' b z z' B)).trans ?_
    exact sum_le_sum (fun z' _ => differentTerm_expect G K C H role hM hm hdeg hmin p p' b z z')
  have he : (∑ b : V, centerLoad G K C H role b^2)*c =
      ∑ b : V, ∑ p : V, ∑ z : V, ∑ p' : V, ∑ z' : V,
        (cellDegree G K C H role p b z * cellDegree G K C H role p' b z')*c := by
    simp only [centerLoad,pow_two,sum_mul,mul_sum,mul_assoc,mul_left_comm]
  calc
    _ ≤ (∑ b : V, centerLoad G K C H role b^2)*c := by rw [he]; exact hsum
    _ ≤ ((C : ℝ)^2*n*M^4)*c := mul_le_mul_of_nonneg_right (centerLoad_second_moment G K hKG C H role hM hdeg) hc
    _ = _ := by dsimp [c,n]; ring

/-- Physical bad-count bound, with no clique conditioning or collision oracle. -/
theorem allBad_expect (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (role : V → Fin 4)
    {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m) (hdeg : ∀ v, (K.degree v : ℝ) ≤ M)
    (hmin : ∀ p, role p = 0 → 0 < K.degree p → m ≤ K.degree p) :
    (listLaw K).expect (fun B => ((allBad G K C H role B).card : ℝ)) ≤
      (Fintype.card V : ℝ)*M^3*(Fintype.card V : ℝ)^5 +
      (C : ℝ)^2*H*M^2*(Fintype.card V : ℝ)^7/m +
      (C : ℝ)^2*M^5*(Fintype.card V : ℝ)^6/m^2 := by
  have hcard (B : Lists V) : ((allBad G K C H role B).card : ℝ) ≤
      (outerBad K).card + ((sameBad G K C H role B).card : ℝ) + ((differentBad G K C H role B).card : ℝ) := by
    have h1 := card_union_le (outerBad K) (sameBad G K C H role B)
    have h2 := card_union_le (outerBad K ∪ sameBad G K C H role B) (differentBad G K C H role B)
    exact_mod_cast (show (allBad G K C H role B).card ≤ (outerBad K).card + (sameBad G K C H role B).card + (differentBad G K C H role B).card by
      dsimp [allBad]; omega)
  have he := (listLaw K).expect_mono hcard
  simp only [FiniteLaw.expect_add,FiniteLaw.expect_const] at he
  exact he.trans (add_le_add (add_le_add (outerBad_card K hM hdeg)
    (sameBad_expect G K hKG C H role hM hm hdeg hmin)) (differentBad_expect G K hKG C H role hM hm hdeg hmin))

end SingleWeak
