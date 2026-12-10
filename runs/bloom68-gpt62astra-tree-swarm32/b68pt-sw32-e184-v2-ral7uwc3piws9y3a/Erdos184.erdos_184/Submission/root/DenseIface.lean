import FormalConjecturesUtil

/-! # Interfaces for routing through a cluster partition -/

namespace EG184
open SimpleGraph
open scoped Classical

/-- The bounded-endpoint path partition used on the part of the graph to be routed. -/
structure PathPack {V : Type*} [Fintype V] (H : SimpleGraph V) (n : ℕ) where
  src : Fin n → V
  dst : Fin n → V
  walk : (j : Fin n) → H.Walk (src j) (dst j)
  simple : ∀ j, (walk j).IsPath
  nondeg : ∀ j, src j ≠ dst j
  missing : (H.edgeFinset \ (Finset.univ.biUnion fun j : Fin n ↦ (walk j).edges.toFinset)).card ≤
    2 * Fintype.card V
  disj : Pairwise fun i j ↦ Disjoint (walk i).edgeSet (walk j).edgeSet
  load : ∀ v, ((Finset.univ : Finset (Fin n)).filter (fun j ↦ src j = v ∨ dst j = v)).card ≤ 12

/-- Ordinary vertices have five main colors. All edges of this graph must be packed. -/
def mainGraph {V : Type*} (G : SimpleGraph V) (bad : Finset V) (col : V → Fin 5) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ bad ∧ y ∉ bad ∧ col x = col y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

theorem main_le {V : Type*} (G : SimpleGraph V) (bad : Finset V) (col : V → Fin 5) :
    mainGraph G bad col ≤ G := fun _ _ h ↦ h.1

/-- A portal type records main color and the smaller/larger cluster indices in that order. -/
abbrev PortalKey (k : ℕ) := Fin 5 × Fin k × Fin k

noncomputable def monoPairs {V : Type*} [Fintype V] {k : ℕ} (G : SimpleGraph V) (bad : Finset V)
    (col : V → Fin 5) (cl : V → Fin k) (a : PortalKey k) : Finset (V × V) :=
  Finset.univ.filter fun (z : V × V) ↦ a.2.1 < a.2.2 ∧ cl z.1 = a.2.1 ∧ cl z.2 = a.2.2 ∧
    G.Adj z.1 z.2 ∧ z.1 ∉ bad ∧ z.2 ∉ bad ∧ col z.1 = a.1 ∧ col z.2 = a.1

abbrev PortalRef {V : Type*} {k : ℕ} (P : PortalKey k → Finset (V × V)) :=
  (a : PortalKey k) × {z : V × V // z ∈ P a}

/-- Conditions on the preselected portal pool, including a degree bound aggregated over keys. -/
structure PortalSpace {V : Type*} [Fintype V] {k : ℕ} (G : SimpleGraph V)
    (bad : Finset V) (col : V → Fin 5) (cl : V → Fin k) (R : ℕ) where
  pool : PortalKey k → Finset (V × V)
  oriented : ∀ a z, z ∈ pool a → a.2.1 < a.2.2 ∧ cl z.1 = a.2.1 ∧ cl z.2 = a.2.2
  edge : ∀ a z, z ∈ pool a → G.Adj z.1 z.2 ∧ z.1 ∉ bad ∧ z.2 ∉ bad
  colors : ∀ a z, z ∈ pool a →
    (col z.1 = a.1 + 1 ∧ col z.2 = a.1 + 2) ∨ (col z.1 = a.1 + 2 ∧ col z.2 = a.1 + 1)
  enough : ∀ a, min (12 * Fintype.card V) (monoPairs G bad col cl a).card ≤ (pool a).card
  incidence : ∀ x : V, Fintype.card {z : PortalRef pool // z.2.1.1 = x ∨ z.2.1.2 = x} ≤ R

/-- Local `U`-router. The final requirement excludes a direct edge between ordinary terminals.
It also makes the resulting local edges private to their cluster. -/
def LocalSupply {V : Type*} (G : SimpleGraph V) (bad : Finset V) {k : ℕ}
    (cl : V → Fin k) (U : Fin k → Finset V) (wCap eCap lCap : Fin k → ℕ) : Prop :=
  ∀ i x y, x ≠ y → cl x = i → cl y = i → x ∉ bad → y ∉ bad →
    ∀ (W : Finset V) (F : Finset (Sym2 V)), W ⊆ U i → W.card ≤ wCap i →
      (∀ e ∈ F, ∀ z ∈ e, z ∈ U i) → F.card ≤ eCap i →
      ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ lCap i ∧
        (∀ z ∈ p.support, z = x ∨ z = y ∨ (z ∈ U i ∧ z ∉ W)) ∧
        Disjoint p.edgeSet (F : Set (Sym2 V)) ∧
        (∀ e ∈ p.edgeSet, ∃ z ∈ U i, z ∈ e)

/-- Output needed for the cheap residual decomposition. -/
structure MainCycles {V : Type*} [Fintype V] (G : SimpleGraph V) (bad : Finset V) (col : V → Fin 5)
    (n : ℕ) where
  root : Fin n → V
  cyc : (j : Fin n) → G.Walk (root j) (root j)
  simple : ∀ j, (cyc j).IsCycle
  disj : Pairwise fun i j ↦ Disjoint (cyc i).edgeSet (cyc j).edgeSet
  missing : ((mainGraph G bad col).edgeFinset \ (Finset.univ.biUnion fun j : Fin n ↦ (cyc j).edges.toFinset)).card ≤
    2 * Fintype.card V

end EG184
