import FormalConjecturesUtil

/-! Auxiliary graph language for the edge-bipartization argument. -/
namespace E74
open SimpleGraph
universe u
variable {V : Type u}

/-- The graph induced on a set, retaining isolated vertices outside the set. -/
def on (G : SimpleGraph V) (A : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ A ∧ y ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

@[simp] theorem on_adj {G : SimpleGraph V} {A : Set V} {x y : V} :
    (on G A).Adj x y ↔ G.Adj x y ∧ x ∈ A ∧ y ∈ A := Iff.rfl

/-- A bipartition, with a color also assigned to isolated vertices. -/
def Bip (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

/-- A finite set of edges whose removal allows a bipartition. -/
def BipOff (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  Bip (G.deleteEdges (F : Set (Sym2 V)))

def HasCut (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), F.card ≤ k ∧ BipOff G F

noncomputable def ends (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

/-- Closed graph neighborhood, defined using bounded walks. -/
def near (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {v | ∃ s ∈ S, ∃ p : G.Walk s v, p.length ≤ r}

def Indep (G : SimpleGraph V) (J : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ J → y ∈ J → ¬ G.Adj x y

/-- An independent odd-cycle transversal with prescribed support. -/
def Supported (G : SimpleGraph V) (S : Set V) (r : ℕ) : Prop :=
  ∃ J : Set V, J ⊆ near G S r ∧ Indep G J ∧ Bip (on G Jᶜ)

/-- Size bound for a depth-k branching certificate with walks of length at most L. -/
def certSize (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => L + 1 + L * certSize L k

end E74
