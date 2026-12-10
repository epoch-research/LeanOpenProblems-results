import FormalConjecturesUtil

/-! Finite configurations used in the chart reduction for Erdős 713. -/
namespace Erdos713.Chart28
open SimpleGraph Finset Function

abbrev Quad (V : Type*) := Fin 4 → V

def BaseLinear {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y z w : V⦄, x ≠ y → G.Adj x z → G.Adj y z → G.Adj x w → G.Adj y w → z = w

def Selects {V : Type*} (G : SimpleGraph V) (J : V → V → V) : Prop :=
  ∀ ⦃x y z : V⦄, x ≠ y → G.Adj x z → G.Adj y z → J x y = z

def HasJoin {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

theorem exists_selects {V : Type*} [Nonempty V] {G : SimpleGraph V} (h : BaseLinear G) :
    ∃ J : V → V → V, Selects G J := by
  classical
  refine ⟨fun x y ↦ Classical.epsilon (fun z ↦ G.Adj x z ∧ G.Adj y z), ?_⟩
  intro x y z hxy hxz hyz
  obtain ⟨hx,hy⟩ := Classical.epsilon_spec (p := fun w ↦ G.Adj x w ∧ G.Adj y w) ⟨z,hxz,hyz⟩
  exact h hxy hx hy hxz hyz

theorem Selects.adj {V : Type*} {G : SimpleGraph V} {J} (h : Selects G J)
    {x y} (hj : HasJoin G x y) : G.Adj x (J x y) ∧ G.Adj y (J x y) := by
  obtain ⟨hne,z,hxz,hyz⟩ := hj
  simpa only [h hne hxz hyz] using And.intro hxz hyz

variable {V : Type*}

def side (J : V → V → V) (a : Quad V) : Fin 6 → V :=
  ![J (a 0) (a 1), J (a 0) (a 2), J (a 0) (a 3), J (a 1) (a 2), J (a 1) (a 3), J (a 2) (a 3)]

def diag (J : V → V → V) (a : Quad V) : Fin 3 → V :=
  ![J (side J a 0) (side J a 5), J (side J a 1) (side J a 4), J (side J a 2) (side J a 3)]

def pt (J : V → V → V) (a : Quad V) : Fin 7 → V :=
  ![a 0, a 1, a 2, a 3, diag J a 0, diag J a 1, diag J a 2]

def ln (J : V → V → V) (a : Quad V) : Fin 9 → V :=
  ![side J a 0, side J a 1, side J a 2, side J a 3, side J a 4, side J a 5,
    J (diag J a 0) (diag J a 1), J (diag J a 0) (diag J a 2), J (diag J a 1) (diag J a 2)]

def Rows : Fin 9 → Finset (Fin 7) :=
  ![{0,1,4},{0,2,5},{0,3,6},{1,2,6},{1,3,5},{2,3,4},{4,5},{4,6},{5,6}]

def Good (G : SimpleGraph V) (J : V → V → V) (a : Quad V) : Prop :=
  Injective (side J a) ∧ Injective (pt J a) ∧ ∀ i j, i ∈ Rows j → G.Adj (pt J a i) (ln J a j)

def AvoidNF (G : SimpleGraph V) : Prop :=
  ∀ (p : Fin 7 → V) (l : Fin 9 → V), Injective p → Injective l →
    (∀ i j, p i ≠ l j) → ¬ ∀ i j, i ∈ Rows j → G.Adj (p i) (l j)

def PartialLatin {X : Type*} (E : X → X → X → Prop) : Prop :=
  (∀ i j k k', E i j k → E i j k' → k = k') ∧
  (∀ i j j' k, E i j k → E i j' k → j = j') ∧
  ∀ i i' j k, E i j k → E i' j k → i = i'

def Success {X : Type*} (E : X → X → X → Prop) (i j x : X) : Prop :=
  ∃ y t z, E i x t ∧ E j y t ∧ E i y z ∧ E j x z
end Erdos713.Chart28