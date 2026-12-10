import Submission.Objects

/-! Finite indexed paths, including both endpoints. -/
namespace E571

abbrev Route (W : Type) (l : ℕ) := Fin (l+1) → W

namespace Route
variable {W : Type} {l : ℕ}
abbrev start (r : Route W l) := r 0
abbrev finish (r : Route W l) := r (Fin.last l)

def Walk (G : SimpleGraph W) (r : Route W l) : Prop :=
  ∀ i : Fin l, G.Adj (r i.castSucc) (r i.succ)

def Path (G : SimpleGraph W) (r : Route W l) : Prop := Walk G r ∧ Function.Injective r

def seg (r : Route W l) (a j : ℕ) (ha : a+j ≤ l) : Route W j :=
  fun i => r ⟨a+i, by omega⟩

noncomputable def paths {W : Type} [Fintype W] (G : SimpleGraph W) (l : ℕ) : Finset (Route W l) :=
  open Classical in Finset.univ.filter (Path G)

@[simp] theorem mem_paths {W : Type} [Fintype W] {G : SimpleGraph W} {r : Route W l} :
    r ∈ paths G l ↔ Path G r := by classical simp [paths]

theorem path_seg {G : SimpleGraph W} {r : Route W l} (hr : Path G r) (a j : ℕ) (h : a+j≤l) :
    Path G (seg r a j h) := by
  constructor
  · intro i
    exact hr.1 ⟨a+i, by omega⟩
  · intro i k h'
    have he := hr.2 h'
    apply Fin.ext
    have := congrArg Fin.val he
    dsimp at this
    omega
end Route

end E571
