import FormalConjecturesUtil

/-!
# Union of local label graphs over a preconnected set

Think of `L` as a segment. The labels at `x` are those `i` with `x ∈ K i`.
Only preconnectedness of `L` and closedness of the finite cover are used;
the individual sets `K i` need not be preconnected.
-/

namespace Carrier25

open Set SimpleGraph

variable {X V : Type*} {L : Set X} {K : V → Set X} {Γ : X → SimpleGraph V}

/-- An edge belongs to the union graph if it occurs at some point of `L`. -/
def unionGraph (L : Set X) (Γ : X → SimpleGraph V) : SimpleGraph V :=
  ⨆ x ∈ L, Γ x

@[simp] theorem unionGraph_adj {i j : V} :
    (unionGraph L Γ).Adj i j ↔ ∃ x ∈ L, (Γ x).Adj i j := by
  simp only [unionGraph, iSup_adj, exists_prop]

theorem le_unionGraph {x : X} (hx : x ∈ L) : Γ x ≤ unionGraph L Γ :=
  le_iSup₂ (f := fun z (_ : z ∈ L) ↦ Γ z) x hx

/-- If the local graph connects all labels present at each point of `L`, then
any two labels occurring anywhere on `L` are reachable in the union graph.
No restriction on the other vertices of local walks is needed here. -/
theorem unionGraph_reachable [TopologicalSpace X] [Finite V]
    (hK : ∀ v, IsClosed (K v)) (hL : IsPreconnected L) (hcover : L ⊆ ⋃ v, K v)
    (hlocal : ∀ z ∈ L, ∀ a b, z ∈ K a → z ∈ K b → (Γ z).Reachable a b)
    {x y : X} {i j : V} (hx : x ∈ L) (hy : y ∈ L) (hi : x ∈ K i) (hj : y ∈ K j) :
    (unionGraph L Γ).Reachable i j := by
  by_contra hij
  -- Split the labels into the component of `i` and its complement.
  let C : Set V := {v | (unionGraph L Γ).Reachable i v}
  let region (S : Set V) : Set X := ⋃ v ∈ S, K v
  have hclosed (S : Set V) : IsClosed (region S) :=
    S.toFinite.isClosed_biUnion (fun v _ ↦ hK v)
  have hsplit : (⋃ v, K v) = region C ∪ region Cᶜ := iSup_split K (· ∈ C)
  have hiC : i ∈ C := Reachable.rfl
  have hjC : j ∈ Cᶜ := hij
  -- Both closed regions meet `L`, so they meet each other at a point of `L`.
  obtain ⟨z, hz, hzC, hzC'⟩ := isPreconnected_closed_iff.mp hL _ _
    (hclosed C) (hclosed Cᶜ) (hcover.trans hsplit.le)
    ⟨x, hx, mem_iUnion₂_of_mem hiC hi⟩ ⟨y, hy, mem_iUnion₂_of_mem hjC hj⟩
  obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp hzC
  obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hzC'
  have hab := (hlocal z hz a b hza hzb).mono (le_unionGraph hz)
  exact hb ((show (unionGraph L Γ).Reachable i a from ha).trans hab)

/-- Pointwise internality gives a common point of `L` for the two labels of
any union edge. -/
theorem unionGraph_edge_witness
    (hinternal : ∀ z ∈ L, ∀ ⦃a b⦄, (Γ z).Adj a b → z ∈ K a ∩ K b)
    ⦃i j : V⦄ (hij : (unionGraph L Γ).Adj i j) : ∃ z ∈ L, z ∈ K i ∩ K j := by
  obtain ⟨z, hz, hab⟩ := unionGraph_adj.mp hij
  exact ⟨z, hz, hinternal z hz hab⟩

/-- If every edge has a common witness on `L` for its two labels, a walk
starting at a witnessed label visits only witnessed labels. The starting
witness takes care of the length-zero walk. No topology is needed. -/
theorem walk_support_covered {G : SimpleGraph V}
    (hedge : ∀ ⦃a b⦄, G.Adj a b → ∃ z ∈ L, z ∈ K a ∩ K b)
    {i j : V} (p : G.Walk i j) (hi : ∃ x ∈ L, x ∈ K i) :
    ∀ v ∈ p.support, ∃ z ∈ L, z ∈ K v := by
  induction p with
  | nil => simpa using hi
  | cons h p ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hi
    · obtain ⟨z, hz, _, hzb⟩ := hedge h
      exact ih ⟨z, hz, hzb⟩ v hv

/-- A walk between the endpoint labels whose entire support occurs on `L`.
For pointwise internal graphs, use `unionGraph_edge_witness hinternal` for `hedge`. -/
theorem exists_unionGraph_walk [TopologicalSpace X] [Finite V]
    (hK : ∀ v, IsClosed (K v)) (hL : IsPreconnected L) (hcover : L ⊆ ⋃ v, K v)
    (hlocal : ∀ z ∈ L, ∀ a b, z ∈ K a → z ∈ K b → (Γ z).Reachable a b)
    (hedge : ∀ ⦃a b⦄, (unionGraph L Γ).Adj a b → ∃ z ∈ L, z ∈ K a ∩ K b)
    {x y : X} {i j : V} (hx : x ∈ L) (hy : y ∈ L) (hi : x ∈ K i) (hj : y ∈ K j) :
    ∃ p : (unionGraph L Γ).Walk i j, ∀ v ∈ p.support, ∃ z ∈ L, z ∈ K v := by
  obtain ⟨p⟩ := unionGraph_reachable hK hL hcover hlocal hx hy hi hj
  exact ⟨p, walk_support_covered hedge p ⟨x, hx, hi⟩⟩

end Carrier25
