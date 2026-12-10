import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

namespace AlgebraicLower571
noncomputable abbrev edgeCount {V : Type*} (E : V → V → Prop) :=
  Nat.card {p : V × V // E p.1 p.2}
end AlgebraicLower571

namespace BicliqueLower571
open Function SimpleGraph
open scoped Sym2
variable {L R : Type*}

/-- The bipartite simple graph on the tagged copies of the label types. -/
def host (E : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl x, .inr y | .inr y, .inl x => E x y
    | _, _ => False
  symm.symm a b := by cases a <;> cases b <;> exact id
  loopless.irrefl a := by cases a <;> exact id

theorem host_isBipartiteWith (E : L → R → Prop) :
    (host E).IsBipartiteWith {v | v.isLeft} {w | w.isRight} where
  disjoint := by simp [Set.disjoint_iff_forall_ne]
  mem_of_adj := by rintro (x | y) (x' | y') h <;> simp_all [host]

open scoped Classical in
/-- Ordered left-right incidences count the undirected edges exactly once. -/
theorem card_edgeFinset_host [Fintype L] [Fintype R] (E : L → R → Prop) :
    (host E).edgeFinset.card = Nat.card {p : L × R // E p.1 p.2} := by
  classical
  symm
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2))
  · intro p hp
    exact mem_edgeFinset.mpr ((Finset.mem_filter.mp hp).2)
  · intro p hp q hq he
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · exact Prod.ext (Sum.inl.inj h₁) (Sum.inr.inj h₂)
    · cases h₁
  · intro e he
    induction e with | _ u v
    rw [mem_edgeFinset, mem_edgeSet] at he
    cases u with
    | inl x =>
      cases v with
      | inl _ => exact he.elim
      | inr y => exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    | inr y =>
      cases v with
      | inl x => exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, Sym2.eq_swap⟩
      | inr _ => exact he.elim
/-- The balanced field host has `2 * Q^s` vertices. -/
theorem card_field_vertices (s : ℕ) (K : Type*) [Fintype K] :
    Fintype.card ((Fin s → K) ⊕ (Fin s → K)) = 2 * (Fintype.card K) ^ s := by
  simp [two_mul]
end BicliqueLower571
