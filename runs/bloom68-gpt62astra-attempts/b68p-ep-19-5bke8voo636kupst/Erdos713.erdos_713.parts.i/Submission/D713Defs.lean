import FormalConjecturesUtil

/-! Common finite graph interfaces for a square-book construction. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace D713
open SimpleGraph
open scoped Classical

/-- The blow-up by `k` independent clones of each base vertex. -/
def blow {V : Type*} (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V × Fin k) :=
  G.comap Prod.fst

@[simp] theorem blow_adj {V : Type*} {G : SimpleGraph V} {k : ℕ} {x y : V × Fin k} :
    (blow G k).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- No two distinct vertices have two distinct common neighbors. -/
def SquareFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y u v : V⦄, x ≠ y → G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v

/-- The graph on two groups of `t+1` names, with a spine between the first
names and a disjoint three-edge detour per remaining index. -/
def Book (t : ℕ) : SimpleGraph (Fin (t+1) ⊕ Fin (t+1)) :=
  fromRel fun a b ↦ match a,b with
    | .inl i, .inr j => i = 0 ∨ j = 0 ∨ i = j
    | _, _ => False

@[simp] theorem book_flag {t : ℕ} {i j : Fin (t+1)} :
    (Book t).Adj (.inl i) (.inr j) ↔ i = 0 ∨ j = 0 ∨ i = j := by simp [Book,fromRel]

abbrev bookCount (k : ℕ) := Book (2*k-1)

/-- Corner diagram. Corners are 0,1,2,3; the three diagonals are 4,5,6. -/
def side : Fin 8 → Finset (Fin 7)
  | 0 => {0,1,4}
  | 1 => {2,3,4}
  | 2 => {0,2,5}
  | 3 => {1,3,5}
  | 4 => {0,3,6}
  | 5 => {1,2,6}
  | 6 => {4,5}
  | 7 => {5,6}

def Split : SimpleGraph (Fin 7 ⊕ Fin 8) :=
  fromRel fun a b ↦ match a,b with
    | .inl i,.inr j => i ∈ side j
    | _, _ => False

@[simp] theorem split_flag {i : Fin 7} {j : Fin 8} : Split.Adj (.inl i) (.inr j) ↔ i ∈ side j := by
  simp [Split,fromRel]

noncomputable def score {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)^(3/2:ℝ)

noncomputable def bkCoeff (k : ℕ) : ℝ := Real.sqrt k / 2

/-- Useful sequential formulation of the order rigidity. -/
def BinaryOrder (n : ℕ → ℕ) : Prop :=
  ∃ j : ℕ → ℕ, Filter.Tendsto (fun i ↦ (n i : ℝ) / (4:ℝ)^(j i)) Filter.atTop (nhds 1)

end D713
