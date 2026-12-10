import Submission.Proof.Finite713Extensions

/-! Generic finite certificate utilities; no source-specific decoder. -/
set_option autoImplicit false
namespace F160
universe u
variable {α : Type u}

theorem connected_of_parent_rank (G : SimpleGraph α) (root : α)
    (rank : α → ℕ) (parent : α → α)
    (hlt : ∀ v, v ≠ root → rank (parent v) < rank v)
    (hedge : ∀ v, v ≠ root → G.Adj v (parent v)) : G.Connected := by
  letI : Nonempty α := ⟨root⟩
  have hr : ∀ k : ℕ, ∀ v, rank v = k → G.Reachable v root := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases h : v = root
      · subst v; exact SimpleGraph.Reachable.refl _
      · exact (hedge v h).reachable.trans
          (ih (rank (parent v)) (by simpa only [← hv] using hlt v h) (parent v) rfl)
  exact ⟨fun a b => (hr (rank a) a rfl).trans (hr (rank b) b rfl).symm⟩
/-- Boolean certificate traversal avoids constructing gigantic finite-quantifier decision trees. -/
theorem fin_all2 {n m : ℕ} (P : Fin n → Fin m → Prop) [DecidableRel P]
    (h : (List.finRange n).all (fun a => (List.finRange m).all (fun b => decide (P a b))) = true) :
    ∀ a b, P a b := by
  intro a b
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h a (List.mem_finRange a)) b (List.mem_finRange b))
end F160
