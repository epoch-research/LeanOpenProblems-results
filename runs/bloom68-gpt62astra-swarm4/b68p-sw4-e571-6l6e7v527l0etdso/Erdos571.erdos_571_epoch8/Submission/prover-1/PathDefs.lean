import FormalConjecturesUtil

/-! Common coordinate model of oriented paths, with length measured in edges. -/
namespace Erdos571.PathCount

open Function Fintype SimpleGraph

abbrev Tuple (V : Type*) (j : ℕ) := Fin (j + 1) → V

def IsWalk {V : Type*} (G : SimpleGraph V) {j : ℕ} (p : Tuple V j) : Prop :=
  ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

def segment {V : Type*} {j : ℕ} (p : Tuple V j) (s l : ℕ) (h : s+l ≤ j) : Tuple V l :=
  fun i ↦ p ⟨s + i.val, by omega⟩

noncomputable def paths {V : Type*} [Fintype V] (G : SimpleGraph V) (j : ℕ) : Finset (Tuple V j) :=
  open Classical in Finset.univ.filter (fun p ↦ IsWalk G p ∧ Injective p)

@[simp] theorem mem_paths {V : Type*} [Fintype V] {G : SimpleGraph V} {j : ℕ} {p : Tuple V j} :
    p ∈ paths G j ↔ IsWalk G p ∧ Injective p := by classical simp [paths]

def endpoints {V : Type*} {j : ℕ} (p : Tuple V j) : V × V := (p 0, p (Fin.last j))

end Erdos571.PathCount
