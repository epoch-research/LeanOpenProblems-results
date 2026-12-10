import FormalConjecturesUtil

open SimpleGraph Finset
open scoped Classical

namespace EGDense

variable {V : Type*}

noncomputable def cross (G : SimpleGraph V) (a b : Finset V) : ℕ :=
  ((a ×ˢ b).filter fun e ↦ G.Adj e.1 e.2).card

noncomputable def nb (G : SimpleGraph V) (s : Finset V) (x : V) : Finset V :=
  s.filter (G.Adj x)

noncomputable def fiber [Fintype V] {I : Type*} (π : V → I) (i : I) : Finset V :=
  univ.filter fun x ↦ π x = i

@[simp] theorem mem_fiber [Fintype V] {I : Type*} (π : V → I) (x : V) (i : I) :
    x ∈ fiber π i ↔ π x = i := by classical simp [fiber]

@[simp] theorem mem_nb (G : SimpleGraph V) (s : Finset V) (x y : V) :
    y ∈ nb G s x ↔ y ∈ s ∧ G.Adj x y := by classical simp [nb]

/-- Dense cells at scale `b`; empty labels are harmless. -/
structure CellData [Fintype V] (G : SimpleGraph V) (b : ℕ) where
  lab : V → Fin (b^4)
  deg : ∀ x : V, b^93 ≤ (nb G (fiber lab (lab x)) x).card
  expand : ∀ (i) (a : Finset V), a ⊆ fiber lab i →
    a.card * ((fiber lab i) \ a).card ≤ b^3 * cross G a ((fiber lab i) \ a)

/-- Predetermined fans for routing to a target within a cell. At level zero one may go
straight to the target. Other vertices have many strictly descending options. -/
structure FanData [Fintype V] (G : SimpleGraph V) (b : ℕ) (C : CellData G b) where
  level : V → V → ℕ -- target, current vertex
  bound : ∀ y x, C.lab x = C.lab y → level y x ≤ b^6
  zero : ∀ y x, C.lab x = C.lab y → level y x = 0 → G.Adj x y
  down : V → V → Finset V
  large : ∀ y x, C.lab x = C.lab y → level y x ≠ 0 → b^88 ≤ (down y x).card
  mem : ∀ y x u, u ∈ down y x → G.Adj x u ∧ C.lab u = C.lab x ∧ level y u < level y x

noncomputable def between [Fintype V] {I : Type*} (G : SimpleGraph V) (π : V → I) (i j : I) : Finset (V × V) :=
  ((fiber π i) ×ˢ (fiber π j)).filter fun e ↦ G.Adj e.1 e.2

@[simp] theorem mem_between [Fintype V] {I : Type*} {G : SimpleGraph V} {π : V → I} {i j : I}
    {e : V × V} : e ∈ between G π i j ↔ π e.1 = i ∧ π e.2 = j ∧ G.Adj e.1 e.2 := by
  classical simp [between, and_assoc]

noncomputable def inside [Fintype V] (G : SimpleGraph V) (s : Finset V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (G.edgeSet ∩ {e | ∀ v ∈ e, v ∈ s})

/-- Data after sampling the client set S. Bridge supplies represented by oriented pairs with
increasing cluster labels. Budget eight times the graph order suffices for all client paths. -/
structure Sample [Fintype V] (G : SimpleGraph V) (b : ℕ) (C : CellData G b)
    (F : FanData G b C) (T : Finset V) where
  S : Finset V
  marked : T.card ≤ 200 * (T ∩ S).card
  client : SimpleGraph V
  le_inside : client ≤ inside G S
  omitted : ((inside G S).edgeFinset \ client.edgeFinset).card ≤ Fintype.card V
  start_options : ∀ x : V, b^87 ≤ ((nb G (fiber C.lab (C.lab x)) x) \ S).card
  down_options : ∀ y x, C.lab x = C.lab y → F.level y x ≠ 0 → b^87 ≤ (F.down y x \ S).card
  bridge : Fin (b^4) → Fin (b^4) → Finset (V × V)
  bridge_sub : ∀ {i j e}, e ∈ bridge i j → e ∈ between G C.lab i j ∧ e.1 ∉ S ∧ e.2 ∉ S
  bridge_cap : ∀ i j v, ((bridge i j).filter fun e ↦ e.1 = v ∨ e.2 = v).card ≤ b^40
  supply : ∀ i j, i < j → min ((between client C.lab i j).card) (8 * Fintype.card V) ≤ (bridge i j).card

/-- One path to close. The vertices are in the ambient graph, the edges are client edges. -/
structure PathItem (J : SimpleGraph V) where
  src : V
  dst : V
  walk : J.Walk src dst
  path : walk.IsPath
  different : src ≠ dst

/-- Port pairs between consecutive intercell steps. -/
def sections (x y : V) : List (V × V) → List (V × V)
  | [] => [(x,y)]
  | (a,b) :: l => (x,a) :: sections b y l

@[simp] theorem length_sections (x y : V) (l : List (V × V)) :
    (sections x y l).length = l.length + 1 := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => simp [sections, ih]

/-- Abstract data passed from the cell itinerary algorithm to the within-cell router and
concatenation. The jth local request for a client is a member of its `sections` list. -/
structure Trips [Fintype V] {G : SimpleGraph V} {b : ℕ} {C : CellData G b} {F : FanData G b C}
    {T : Finset V} (S : Sample G b C F T) {ι : Type*} [Fintype ι] (p : ι → PathItem S.client) where
  steps : ι → List (V × V)
  bridge_ok : ∀ i e, e ∈ steps i → G.Adj e.1 e.2 ∧ e.1 ∉ S.S ∧ e.2 ∉ S.S ∧ C.lab e.1 ≠ C.lab e.2
  disjoint : ∀ i i' : ι, i ≠ i' → ∀ e ∈ steps i, ∀ e' ∈ steps i', s(e.1,e.2) ≠ s(e'.1,e'.2)
  same : ∀ i e, e ∈ sections (p i).src (p i).dst (steps i) → C.lab e.1 = C.lab e.2
  nodup : ∀ i, ((sections (p i).src (p i).dst (steps i)).map fun e ↦ C.lab e.1).Nodup
  term_load : ∀ v, (∑ i, ((sections (p i).src (p i).dst (steps i)).filter
        (fun e ↦ decide (e.1 = v ∨ e.2 = v))).length) ≤ b^62

end EGDense
