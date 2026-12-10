import Submission.LargeScale

/-! Interfaces for the local packing construction. -/

open SimpleGraph
open scoped Classical
namespace Weighted184
universe u
variable {V : Type u}
noncomputable def cut (G : SimpleGraph V) (a b : Finset V) : ℕ := ∑ x ∈ a, (b.filter (G.Adj x)).card

def Expands (G : SimpleGraph V) (s : ℕ) (C : Finset V) : Prop :=
  ∀ A ⊆ C, 2*A.card ≤ C.card → s*A.card ≤ cut G A (C\A)

structure Fan (V : Type u) where
  a : V
  m : V
  b : V
noncomputable def Fan.verts (f : Fan V) : Finset V := {f.a, f.m, f.b}
noncomputable def Fan.edges (f : Fan V) : Finset (Sym2 V) := {s(f.a,f.m), s(f.m,f.b)}

structure Scheme (V : Type u) where
  n : ℕ
  len : Fin n → ℕ
  pos : ∀ j, 0 < len j
  fan : (j : Fin n) → Fin (len j) → Fan V
abbrev Scheme.Idx (A : Scheme V) := (j : Fin A.n) × Fin (A.len j)
@[reducible] def Scheme.body (A : Scheme V) (i : A.Idx) := A.fan i.1 i.2
@[reducible] def Scheme.nxt (A : Scheme V) (i : A.Idx) : A.Idx := ⟨i.1, ⟨(i.2.val+1) % A.len i.1, Nat.mod_lt _ (A.pos i.1)⟩⟩

structure FanPacking [Fintype V] (F : SimpleGraph V) (T : Finset V) (parts : Finset (Finset V))
    (A : Scheme V) (E : Finset (Sym2 V)) (D : ℕ) : Prop where
  adj : ∀ i, F.Adj (A.body i).a (A.body i).m ∧ F.Adj (A.body i).m (A.body i).b ∧ (A.body i).a ≠ (A.body i).b
  separate : ∀ i j : A.Idx, i.1 = j.1 → i ≠ j → Disjoint (A.body i).verts (A.body j).verts
  fresh : ∀ i j : A.Idx, i ≠ j → Disjoint (A.body i).edges (A.body j).edges
  singles : E ⊆ F.edgeFinset
  freshE : ∀ i, Disjoint E (A.body i).edges
  coverage : ∀ x ∈ T, ∀ y, F.Adj x y → s(x,y) ∈ E ∨ ∃ i, s(x,y) ∈ (A.body i).edges
  joins : ∀ i, ∃ C ∈ parts, (A.body i).b ∈ C ∧ (A.body (A.nxt i)).a ∈ C
  load : ∀ v : V, (Finset.univ.filter (fun i : A.Idx ↦ (A.body i).b = v)).card +
    (Finset.univ.filter (fun i : A.Idx ↦ (A.body (A.nxt i)).a = v)).card ≤ D

structure Routes (R : SimpleGraph V) (A : Scheme V) where
  path : (i : A.Idx) → R.Walk (A.body i).b (A.body (A.nxt i)).a
  simple : ∀ i, (path i).IsPath
  fresh : ∀ i j : A.Idx, i ≠ j → Disjoint (path i).toSubgraph.edgeSet (path j).toSubgraph.edgeSet
  avoid : ∀ i j : A.Idx, i.1 = j.1 → ∀ x ∈ (path i).support, x ≠ (A.body i).b → x ≠ (A.body (A.nxt i)).a → x ∉ (A.body j).verts
  interiors : ∀ i j : A.Idx, i.1 = j.1 → i ≠ j → ∀ x ∈ (path i).support,
    x ≠ (A.body i).b → x ≠ (A.body (A.nxt i)).a → x ∉ (path j).support

/-- No `t` by `t` complete bipartite subgraph, in set form. -/
def BicFree (G : SimpleGraph V) (t : ℕ) : Prop := ∀ A B : Finset V, A.card = t → B.card = t → ¬ ∀ x ∈ A, ∀ y ∈ B, G.Adj x y

/-- Near-quadratic stripping and fixed-number-of-rounds thinning specifications. -/
def RoughStrip : Prop := ∃ c K : ℕ, 0 < c ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), ∃ P : Blocks V,
  Packing G P ∧ P.card ≤ K * Fintype.card V ∧ ((rest G P).edgeFinset.card:ℝ) ≤ K*(Fintype.card V:ℝ)^(2-1/(c:ℝ))
def Thin : Prop := ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), ∃ P : Blocks V,
  Packing G P ∧ P.card ≤ K * Fintype.card V ∧ ((rest G P).edgeFinset.card:ℝ) ≤ K*(Fintype.card V:ℝ)^((1:ℝ)+1/20)
end Weighted184
