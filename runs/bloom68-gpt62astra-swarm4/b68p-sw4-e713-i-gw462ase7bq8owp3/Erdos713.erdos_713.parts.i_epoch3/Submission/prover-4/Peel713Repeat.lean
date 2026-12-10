import Submission.Peel713Pairs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Exact Fubini adapter between the centre-first W charge and the
endpoint-first `Route713.repeated` count. No W theorem is used. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The RHS is definitionally the W agent's `Route713.repeated G U`. Even if
there are many alternatives the multiplicity counts each active centre once. -/
theorem repeatMass_pairForm (U : Finset V) : repeatMass G U =
    ∑ h : V, ∑ w ∈ univ.filter (fun w => h ≠ w ∧ 2 ≤ (G.neighborFinset h ∩ G.neighborFinset w).card),
      (U ∩ (G.neighborFinset h ∩ G.neighborFinset w)).card := by
  let C (h w : V) := G.neighborFinset h ∩ G.neighborFinset w
  let test (h w : V) := h ≠ w ∧ 2 ≤ (C h w).card
  have cm (x h w : V) : x ∈ C h w ↔ G.Adj x h ∧ G.Adj x w := by
    rw [show C h w = _ from rfl,mem_inter,G.mem_neighborFinset,G.mem_neighborFinset,G.adj_comm h,G.adj_comm w]
  have eqF (x : V) : repeated G x = univ.filter fun p : V × V => test p.1 p.2 ∧ x ∈ C p.1 p.2 := by
    ext ⟨h,w⟩; rw [repeated,mem_filter,mem_wedges,mem_filter_univ]; constructor
    · rintro ⟨⟨hh,hw,hne⟩,y,hy,hyh,hyw⟩
      exact ⟨⟨hne,one_lt_card.mpr ⟨x,(cm ..).mpr ⟨hh,hw⟩,y,(cm ..).mpr ⟨hyh,hyw⟩,hy.symm⟩⟩,(cm ..).mpr ⟨hh,hw⟩⟩
    · rintro ⟨⟨hne,h2⟩,hx⟩; obtain ⟨hh,hw⟩ := (cm ..).mp hx
      obtain ⟨y,hy,hyx⟩ := exists_mem_ne h2 x; exact ⟨⟨hh,hw,hne⟩,y,hyx,(cm ..).mp hy⟩
  have row (x : V) : (repeated G x).card = ∑ h : V, ∑ w ∈ univ.filter (test h), if x ∈ C h w then 1 else 0 := by
    rw [eqF,card_filter,← univ_product_univ,sum_product]
    apply sum_congr rfl; intro h _; rw [sum_filter]; apply sum_congr rfl; intro w _
    change (if test h w ∧ x ∈ C h w then (1:ℕ) else 0) = if test h w then (if x ∈ C h w then 1 else 0) else 0
    by_cases ht : test h w <;> by_cases hx : x ∈ C h w <;> simp only [ht,hx,true_and,false_and,ite_true,ite_false]
  change (∑ x ∈ U, (repeated G x).card) = ∑ h : V, ∑ w ∈ univ.filter (test h), (U ∩ C h w).card
  simp_rw [row]; rw [sum_comm]; apply sum_congr rfl; intro h _; rw [sum_comm]
  apply sum_congr rfl; intro w _; rw [← card_filter,filter_mem_eq_inter]

end
end Erdos713.Peel
