import Submission.Lovasz
import Submission.Rotation

/-! # Integral cycle and edge partition budgets -/

namespace EG184

abbrev Edge := Sym2 ℕ
abbrev Edges := Finset Edge
abbrev Word := List ℕ
abbrev wordEdges := Lovasz.edges
abbrev edgeSet (w : Word) : Edges := (wordEdges w).toFinset
abbrev Supported := Lovasz.Supported
abbrev Loopless := Lovasz.Loopless
abbrev degree := Lovasz.degree

def Covers (S : Finset ℕ) (E : Edges) : Prop := ∀ e ∈ E, ∃ v ∈ S, v ∈ e

def Closed (w : Word) : Prop := ∃ (a : ℕ) (t : Word), w = (a::t) ++ [a] ∧ 3 ≤ (a::t).length ∧ (a::t).Nodup

def Atom (P : Edges) : Prop := P.card = 1 ∨ ∃ w : Word, Closed w ∧ P = edgeSet w

/-- Exact budget calculus for edge partitions. -/
inductive Budget : Edges → ℕ → Prop where
| empty : Budget ∅ 0
| atom {P} : Atom P → Budget P 1
| union {P Q k l} : Disjoint P Q → Budget P k → Budget Q l → Budget (P ∪ Q) (k+l)

private theorem all_single (E : Edges) : Budget E E.card := by
  induction E using Finset.induction_on with
  | empty => exact .empty
  | insert e E he ih =>
    simpa [he, Nat.add_comm] using Budget.union (Finset.disjoint_singleton_left.mpr he)
      (Budget.atom (P := {e}) (Or.inl (by simp))) ih

open scoped Classical in
noncomputable def cost (E : Edges) : ℕ := Nat.find (show ∃ k, Budget E k from ⟨_,all_single E⟩)

theorem budget_cost (E : Edges) : Budget E (cost E) := by
  classical exact Nat.find_spec _
theorem cost_min {E : Edges} {k : ℕ} (h : Budget E k) : cost E ≤ k := by
  classical exact Nat.find_min' _ h
theorem cost_le_card (E : Edges) : cost E ≤ E.card := cost_min (all_single E)
@[simp] theorem cost_empty : cost ∅ = 0 := Nat.le_zero.mp (cost_le_card ∅)
theorem cost_union {P Q : Edges} (hd : Disjoint P Q) : cost (P ∪ Q) ≤ cost P + cost Q :=
  cost_min (Budget.union hd (budget_cost P) (budget_cost Q))
theorem cost_cycle {w : Word} (hw : Closed w) : cost (edgeSet w) ≤ 1 := cost_min (Budget.atom (.inr ⟨w,hw,rfl⟩))
theorem cost_split {P E : Edges} (h : P ⊆ E) : cost E ≤ cost P + cost (E \ P) := by
  simpa [Finset.union_sdiff_of_subset h] using cost_union (P := P) (Q := E \ P) Finset.disjoint_sdiff

theorem Supported.mono {A B : Finset ℕ} {E F : Edges} (h : Supported A E) (hAB : A ⊆ B)
    (hFE : F ⊆ E) : Supported B F := fun _ he _ hv => hAB (h _ (hFE he) _ hv)
theorem Loopless.mono {E F : Edges} (h : Loopless E) (hs : F ⊆ E) : Loopless F := fun v hv => h v (hs hv)

theorem cost_fold {α : Type*} (L : List α) (E : α → Edges)
    (hd : (L.map E).Pairwise Disjoint) : cost ((L.map E).foldr (· ∪ ·) ∅) ≤ (L.map (cost ∘ E)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.pairwise_cons] at hd
    have aux (X : Edges) (M : List Edges) (hm : ∀ y ∈ M, Disjoint X y) : Disjoint X (M.foldr (· ∪ ·) ∅) := by
      induction M with
      | nil => simp
      | cons _ _ ih => simp only [List.foldr_cons, Finset.disjoint_union_right]; exact ⟨hm _ (by simp),ih (fun y hy => hm y (by simp [hy]))⟩
    exact (cost_union (aux _ _ hd.1)).trans (Nat.add_le_add_left (ih hd.2) _)

end EG184
