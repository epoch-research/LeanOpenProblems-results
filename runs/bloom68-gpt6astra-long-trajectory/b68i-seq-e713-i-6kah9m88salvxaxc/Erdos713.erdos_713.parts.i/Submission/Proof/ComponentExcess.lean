import Submission.Proof.ContextBudget

/-! Independent R139 component-excess interface for the actual R131 contexts.
No density, source-freeness, light-count, or model assumption is used here. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
open Finset ActualContext
open scoped BigOperators Classical
namespace ModelAudit
noncomputable section
variable {V : Type*} [Fintype V]

def X (J B : SimpleGraph V) : ℕ :=
  ∑ u : V, ∑ v : V, if u ≠ v then k J B u v - 1 else 0

omit [Fintype V] in
theorem clustered_subgraph {J G B : SimpleGraph V} (hJG : J ≤ G)
    (hG : LocallyClustered G B) : LocallyClustered J B := by
  intro x a b c ha hb hc hab hbc
  exact hG x a b c (hJG ha) (hJG hb) (hJG hc) hab hbc

/-- Pieces of a smaller common pool inject into those of the larger pool.
The same frozen B is essential. All original isolates remain in V. -/
theorem k_mono {J G B : SimpleGraph V} (hJG : J ≤ G)
    (hG : LocallyClustered G B) (u v : V) : k J B u v ≤ k G B u v := by
  have hJ := clustered_subgraph hJG hG
  let rep (p : {p // p ∈ pairParts J B u v}) : V :=
    (pairPart_nonempty J B p.property).choose
  have hrep (p : {p // p ∈ pairParts J B u v}) : rep p ∈ piece p.val :=
    (pairPart_nonempty J B p.property).choose_spec
  have hrJ (p : {p // p ∈ pairParts J B u v}) :
      J.Adj u (rep p) ∧ J.Adj v (rep p) :=
    (mem_commonNeighbors J u v _).mp (pairPart_subset J B p.property (hrep p))
  let f (p : {p // p ∈ pairParts J B u v}) : {p // p ∈ pairParts G B u v} :=
    ⟨(cell G B u (rep p), cell G B v (rep p)),
      (mem_pairParts G B u v _).mpr
        ⟨(mem_parts G B u _).mpr ⟨rep p,hJG (hrJ p).1,rfl⟩,
         (mem_parts G B v _).mpr ⟨rep p,hJG (hrJ p).2,rfl⟩,
         card_pos.mpr ⟨rep p,mem_inter.mpr
           ⟨cell_self (hJG (hrJ p).1),cell_self (hJG (hrJ p).2)⟩⟩⟩⟩
  have hi : Function.Injective f := by
    intro p q he
    have hcell : cell G B u (rep p) = cell G B u (rep q) :=
      congrArg (fun z : {p // p ∈ pairParts G B u v} => z.val.1) he
    have hqG : rep q ∈ cell G B u (rep p) := by
      rw [hcell]
      exact cell_self (hJG (hrJ q).1)
    have hr : Related B (rep p) (rep q) := (mem_cell G B _ _ _).mp hqG |>.2
    have hqP : rep q ∈ piece p.val := by
      rw [piece_eq_common_cell J B hJ p.property (hrep p)]
      exact mem_filter.mpr ⟨(mem_commonNeighbors J u v _).mpr (hrJ q),hr⟩
    exact Subtype.ext (pairParts_eq_of_shared J B hJ p.property q.property hqP (hrep q))
  simpa only [k,Fintype.card_coe] using Fintype.card_le_of_injective f hi

theorem X_mono {J G B : SimpleGraph V} (hJG : J ≤ G)
    (hG : LocallyClustered G B) : X J B ≤ X G B := by
  unfold X
  apply sum_le_sum; intro u _
  apply sum_le_sum; intro v _
  split_ifs
  · exact Nat.sub_le_sub_right (k_mono hJG hG u v) 1
  · exact le_rfl

/-- One Q, with all context multiplicities and all diagonal pairs. -/
theorem Q_budget_X (J B : SimpleGraph V) (h : LocallyClustered J B) :
    Q J B ≤ Fintype.card V * (Fintype.card V - 1) + X J B + 2*J.edgeFinset.card := by
  have hp (u v : V) : k J B u v ≤
      (if u ≠ v then 1 else 0) + (if u ≠ v then k J B u v - 1 else 0) +
      (if u = v then J.degree u else 0) := by
    by_cases huv : u = v
    · subst v
      simpa using k_diag_le_degree J B h u
    · simp only [ne_eq,huv,not_false_eq_true,if_true,if_false,add_zero]
      omega
  have hd : (∑ u : V, ∑ v : V, if u = v then J.degree u else 0) = 2*J.edgeFinset.card := by
    simp only [sum_ite_eq,mem_univ,if_true]
    exact J.sum_degrees_eq_twice_card_edges
  rw [Q_eq_sum_k]
  calc
    _ ≤ ∑ u : V, ∑ v : V, ((if u ≠ v then 1 else 0) +
        (if u ≠ v then k J B u v - 1 else 0) + (if u = v then J.degree u else 0)) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => hp u v
    _ = _ := by simp only [sum_add_distrib,sum_off_diagonal,hd,X]

theorem Q_budget_X_real (J B : SimpleGraph V) (h : LocallyClustered J B) :
    (Q J B : ℝ) ≤ (Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1) +
      (X J B : ℝ) + 2*(J.edgeFinset.card : ℝ) := by
  have hn : (↑(Fintype.card V * (Fintype.card V - 1)) : ℝ) =
      (Fintype.card V : ℝ)*((Fintype.card V : ℝ)-1) := by
    by_cases hz : Fintype.card V = 0
    · simp [hz]
    · rw [Nat.cast_mul,Nat.cast_sub (by omega)]
      norm_num
  have hc : (Q J B : ℝ) ≤ ↑(Fintype.card V*(Fintype.card V-1)) +
      (X J B : ℝ) + 2*(J.edgeFinset.card : ℝ) := by exact_mod_cast Q_budget_X J B h
  simpa only [hn] using hc

end
end ModelAudit
