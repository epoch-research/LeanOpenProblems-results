import Submission.Reflection

/-! Word states for a dart, and the two kinds of rooted copies counted on its interval. -/
namespace ES548
open SimpleGraph
open ES548IntervalReflection

variable {V W : Type*}

/-- The list of vertices other than the dart endpoints, in an arbitrary reference order. -/
noncomputable def rest [Fintype V] (a b : V) : List V := by
  classical exact ((Finset.univ.erase a).erase b).toList

/-- An order at the dart `ab` is described by the interior and exterior words. -/
noncomputable def states [Fintype V] (a b : V) : Finset (List V × List V) := by
  classical exact wordStates (rest a b)

/-- Number of failed tests on the open interiors of all orders at this dart. -/
noncomputable def badAt [Fintype V] (F : V → V → List V → Prop) (a b : V) : ℕ := by
  classical exact ((states a b).filter fun z => ¬ F a b z.1).card

/-- Sum of failures over the two orientations of each host edge. -/
noncomputable def bad [Fintype V] (G : SimpleGraph V) (F : V → V → List V → Prop) : ℕ := by
  classical exact ∑ a : V, ∑ b : V, if G.Adj a b then badAt F a b else 0

def budget (V : Type*) [Fintype V] : ℕ := Fintype.card V * (Fintype.card V - 1).factorial

/-- The root is mapped to `a`, and the other available places are the entries of `i`. -/
def RootOK (G : SimpleGraph V) (T : SimpleGraph W) (u : W) (a : V) (i : List V) : Prop :=
  ∃ f : T.Copy G, f u = a ∧ ∀ x : W, f x = a ∨ f x ∈ i

/-- A copy with both ends of the distinguished edge prescribed. -/
def EdgeOK (G : SimpleGraph V) (T : SimpleGraph W) (u v : W) (a b : V) (i : List V) : Prop :=
  ∃ f : T.Copy G, f u = a ∧ f v = b ∧ ∀ x : W, f x = a ∨ f x = b ∨ f x ∈ i

end ES548
