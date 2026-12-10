import FormalConjecturesUtil

/-! A finite model of graphs, with natural vertex labels. -/
namespace EG184

abbrev Edges := Finset (Sym2 ℕ)

/-- All edges have distinct ends in the ambient vertex set. -/
def On (V : Finset ℕ) (E : Edges) : Prop :=
  ∀ ⦃a b : ℕ⦄, s(a,b) ∈ E → a ∈ V ∧ b ∈ V ∧ a ≠ b

def nbr (V : Finset ℕ) (E : Edges) (x : ℕ) : Finset ℕ :=
  V.filter (fun y => s(x,y) ∈ E)

def ind (V : Finset ℕ) (E : Edges) : Edges :=
  E.filter fun e => e.toFinset ⊆ V

def pe (p : List ℕ) : Edges := (List.zipWith (fun a b => s(a,b)) p p.tail).toFinset

def ce (p : List ℕ) : Edges := pe (p ++ p.take 1)

/-- An upper bound on the number of pieces, compositional under disjoint union. -/
inductive Cost : Edges → ℕ → Prop
  | empty : Cost ∅ 0
  | edge (e : Sym2 ℕ) : Cost {e} 1
  | cycle (p : List ℕ) (hn : p.Nodup) (hl : 3 ≤ p.length) : Cost (ce p) 1
  | union {A B : Edges} {j k : ℕ} : Disjoint A B → Cost A j → Cost B k → Cost (A ∪ B) (j+k)
  | mono {A : Edges} {j k : ℕ} : Cost A j → j ≤ k → Cost A k

def Ends (x : ℕ) (p : List ℕ) : Prop := p.head? = some x ∨ p.getLast? = some x

instance (x : ℕ) (p : List ℕ) : Decidable (Ends x p) := by unfold Ends; infer_instance

/-- A partition into short-budget paths and singleton exceptional edges. -/
structure PathPack (V : Finset ℕ) (E : Edges) (P : Finset (List ℕ)) : Prop where
  paths : ∀ p ∈ P, p.Nodup ∧ 2 ≤ p.length ∧ p.toFinset ⊆ V
  edges : P.biUnion pe ⊆ E
  disjoint : (P : Set (List ℕ)).PairwiseDisjoint pe
  count : P.card ≤ 2 * V.card
  ends : ∀ x, (P.filter (Ends x)).card ≤ 4
  extra : (E \ P.biUnion pe).card ≤ V.card

lemma cost_edges (E : Edges) : Cost E E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simpa using Cost.empty
  | @insert e s h ih =>
    simpa [Finset.card_insert_of_notMem h, Nat.add_comm] using
      Cost.union (A := {e}) (B := s) (by simpa using h) (.edge e) ih

@[simp] lemma mem_ind {a b : ℕ} {V : Finset ℕ} {E : Edges} : s(a,b) ∈ ind V E ↔ s(a,b) ∈ E ∧ a ∈ V ∧ b ∈ V := by
  simp [ind, Sym2.toFinset_mk_eq, Finset.insert_subset_iff]

@[simp] lemma mem_nbr {V : Finset ℕ} {E : Edges} {a b : ℕ} : b ∈ nbr V E a ↔ b ∈ V ∧ s(a,b) ∈ E := Finset.mem_filter

lemma On.mono {V : Finset ℕ} {E F : Edges} (h : On V E) (hF : F ⊆ E) : On V F := fun _ _ hxy => h (hF hxy)

lemma on_ind {V W : Finset ℕ} {E : Edges} (h : On W E) : On V (ind V E) := by
  rintro a b he
  obtain ⟨he,ha,hb⟩ := mem_ind.mp he
  exact ⟨ha,hb,(h he).2.2⟩

end EG184
