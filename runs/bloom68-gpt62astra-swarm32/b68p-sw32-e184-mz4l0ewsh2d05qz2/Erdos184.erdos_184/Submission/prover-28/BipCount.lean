import Submission.CircuitRefine

/-! Every alternating edge circuit has two descents in the two-step vertex sequence. -/
noncomputable section
namespace Erdos184Aux
open Finset Equiv Equiv.Perm
open scoped Classical

/-- For any partition into circuits of a bipartite directed graph, the two color classes
within each circuit each force at least one two-step descent. -/
theorem bipartite_winding_lower {E V : Type*} [Fintype E] (a b : E → V) (rank : V → ℕ)
    (σ : Perm E) (hconn : ∀ e, b e = a (σ e)) (color : V → Bool)
    (hc : ∀ e, color (a e) ≠ color (b e)) :
    2 * circuitCount σ ≤ windingCount a b (fun _ ↦ rank) σ := by
  classical
  let q : E → Circuits σ := Quotient.mk _
  have hq (e : E) : q (σ e) = q e := Quotient.sound <| sameCycle_apply_left.mpr SameCycle.rfl
  have bool_neq : ∀ p q r : Bool, p ≠ q → q ≠ r → p = r := by decide
  have hc' (e : E) : color (b (σ e)) ≠ color (b e) := by
    rw [hconn e]
    exact (hc (σ e)).symm
  have hc'' (e : E) : color (b (σ (σ e))) = color (b e) := by
    exact bool_neq _ _ _ (hc' (σ e)) (hc' e)
  let Bad := univ.filter (fun e : E => rank (b (σ e)) ≤ rank (a e))
  let F : Bad → Circuits σ × Bool := fun e => (q e.val,color (b e.val))
  have hs : Function.Surjective F := by
    rintro ⟨c,t⟩
    obtain ⟨z,hz⟩ : ∃ z, q z = c := Quotient.mk_surjective c
    let S := univ.filter (fun e : E => q e = c ∧ color (b e) = t)
    have hS : S.Nonempty := by
      by_cases h : color (b z) = t
      · exact ⟨z, mem_filter.mpr ⟨mem_univ _,hz,h⟩⟩
      · refine ⟨σ z, mem_filter.mpr ⟨mem_univ _,(hq z).trans hz,?_⟩⟩
        exact bool_neq _ _ _ (hc' z) h
    obtain ⟨e,he,hmax⟩ := Finset.exists_max_image S (fun i => rank (a i)) hS
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp he).2
    have hmem : σ (σ e) ∈ S := mem_filter.mpr ⟨mem_univ _,
      (hq _).trans ((hq e).trans h₁), (hc'' e).trans h₂⟩
    have hbad : e ∈ Bad := mem_filter.mpr ⟨mem_univ _,hconn (σ e) ▸ hmax _ hmem⟩
    exact ⟨⟨e,hbad⟩,Prod.ext h₁ h₂⟩
  change 2 * circuitCount σ ≤ Bad.card
  simpa [circuitCount, Nat.card_eq_fintype_card, Nat.mul_comm] using
    Fintype.card_le_of_surjective F hs

/-- Counting bound for a simple refinement of any consistent bipartite circuit permutation. -/
theorem bipartite_refine_bound {E V : Type*} [Fintype E] (a b : E → V) (rank : V → ℕ)
    (σ : Perm E) (hconn : ∀ e, b e = a (σ e)) (color : V → Bool)
    (hc : ∀ e, color (a e) ≠ color (b e)) :
    ∃ τ : Perm E, (∀ e, b e = a (τ e)) ∧ (∀ x y, τ.SameCycle x y → b x = b y → x = y) ∧
      circuitCount τ ≤ windingCount a b (fun _ ↦ rank) σ := by
  obtain ⟨τ,hτ,hs,hi⟩ := refine_circuits a b (fun _ ↦ rank) σ hconn
  have hl := bipartite_winding_lower a b rank τ hτ color hc
  exact ⟨τ,hτ,hs,by omega⟩

end Erdos184Aux
