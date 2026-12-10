import Submission.QueueDefs

/-! ## Reindexing the skipped lists by the non-root vertices of the tree -/
noncomputable section
open scoped BigOperators Classical

namespace Queue548
open SimpleGraph
universe u v
variable {A : Type u} {V : Type v} {T : SimpleGraph A} {G : SimpleGraph V}

/-- All the slots of a tree, plus the first reserve (`none`) at the root. -/
abbrev RootPort (T : SimpleGraph A) := Option (Σ p : A, Fin (slots T p))

/-- The vertex at which the list of a port was skipped. -/
def portOwner (r : A) : RootPort T → A
  | none => r
  | some s => s.1

private theorem card_port_fiber [Fintype A] (r p : A) :
    Fintype.card {s : RootPort T // portOwner r s = p} = slots T p + if p = r then 1 else 0 := by
  classical
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_option]
  simp [portOwner, Fintype.sum_sigma, eq_comm (a := r), add_comm]
  calc
    _ = ∑ x : A, (if x = p then slots T x else 0) := Finset.sum_congr rfl (by
      intro x _
      split_ifs with h <;> simp [h])
    _ = _ := by simp

variable {r : A}
private def Rooting.portFiberEquiv [Fintype A] (R : Rooting T r) (p : A) :
    {z : {z : A // z ≠ r} // R.dad z.val = p} ≃ {b : RootPort T // portOwner r b = p} := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [card_port_fiber, ← R.card_children p, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ≠ r) (R.dad · = p))

/-- One port for each non-root task, with its list of non-neighbors of the parent. -/
def Rooting.childPort [Fintype A] (R : Rooting T r) : {z : A // z ≠ r} ≃ RootPort T :=
  Equiv.ofFiberEquiv R.portFiberEquiv

theorem Rooting.port_owner [Fintype A] (R : Rooting T r) (z : {z : A // z ≠ r}) :
    portOwner r (R.childPort z) = R.dad z.val := Equiv.ofFiberEquiv_map _ _

variable [Fintype A] [Fintype V]
/-- The label list assigned to an augmented slot of an arrangement. -/
def Arr.portList (s : Arr T G) : RootPort T → List V
  | none => s.U
  | some ⟨p,i⟩ => s.skip p i

theorem Arr.portList_notAdj (s : Arr T G) (h : Bad r s) (b : RootPort T) :
    ∀ w ∈ s.portList b, ¬ G.Adj (s.f (portOwner r b)) w := by
  rcases b with _ | ⟨p,i⟩
  · exact h
  · exact s.notAdj p i

theorem Arr.sum_portList (s : Arr T G) :
    ∑ b : RootPort T, (s.portList b : Multiset V) =
    (∑ p, ∑ i, (s.skip p i : Multiset V)) + (s.U : Multiset V) := by
  rw [Fintype.sum_option]
  simp only [Arr.portList, Fintype.sum_sigma]
  ac_rfl

end Queue548
