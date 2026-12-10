import FormalConjecturesUtil

open Filter SimpleGraph

namespace Erdos571Proof

/-- A global polynomial upper bound for the ordinary extremal number. -/
def UpperBound {V : Type*} (H : SimpleGraph V) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ a

/-- An eventual positive polynomial lower bound for the ordinary extremal number. -/
def LowerBound {V : Type*} (H : SimpleGraph V) (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    c * (n : ℝ) ^ a ≤ (extremalNumber n H : ℝ)

/-- The unoriented edges incident with a prescribed vertex set. -/
noncomputable def incidentEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s : Finset V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ v ∈ s, v ∈ e

/-- Rooted density balance, in a division-free form. -/
def RootBalanced {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Finset V) : Prop :=
  ∀ s : Finset V, Disjoint s R →
    (Fintype.card V - R.card) * (incidentEdges G s).card ≥ G.edgeSet.ncard * s.card

/-- The vertices of a rooted power: roots are shared and other vertices are separate. -/
def PowerVertex {V : Type*} (R : Finset V) (p : ℕ) :=
  {v : V // v ∈ R} ⊕ (Fin p × {v : V // v ∉ R})

noncomputable instance {V : Type*} [Fintype V] (R : Finset V) (p : ℕ) :
    Fintype (PowerVertex R p) := by
  classical
  unfold PowerVertex
  infer_instance

noncomputable def powerCopy {V : Type*} (R : Finset V) {p : ℕ} (i : Fin p)
    (v : V) : PowerVertex R p := by
  classical
  exact if h : v ∈ R then Sum.inl ⟨v,h⟩ else Sum.inr (i,⟨v,h⟩)

def powerProjection {V : Type*} (R : Finset V) {p : ℕ} : PowerVertex R p → V
  | Sum.inl v => v.1
  | Sum.inr (_,v) => v.1

@[simp] theorem powerProjection_powerCopy {V : Type*} (R : Finset V) {p : ℕ}
    (i : Fin p) (v : V) : powerProjection R (powerCopy R i v) = v := by
  classical
  by_cases h : v ∈ R <;> simp [powerCopy, h, powerProjection]

theorem powerCopy_injective {V : Type*} (R : Finset V) {p : ℕ} (i : Fin p) :
    Function.Injective (powerCopy R i) := by
  intro x y h
  simpa using congrArg (powerProjection R) h

/-- An ordinary rooted power, not the family allowing additional identifications. -/
noncomputable def rootedPower {V : Type*} (G : SimpleGraph V) (R : Finset V)
    (p : ℕ) : SimpleGraph (PowerVertex R p) where
  Adj u v := ∃ i : Fin p, ∃ x y : V,
    powerCopy R i x = u ∧ powerCopy R i y = v ∧ G.Adj x y
  symm := by
    constructor
    rintro u v ⟨i,x,y,hx,hy,h⟩
    exact ⟨i,y,x,hy,hx,h.symm⟩
  loopless := by
    constructor
    rintro u ⟨i,x,y,hx,hy,h⟩
    exact h.ne (powerCopy_injective R i (hx.trans hy.symm))

end Erdos571Proof
