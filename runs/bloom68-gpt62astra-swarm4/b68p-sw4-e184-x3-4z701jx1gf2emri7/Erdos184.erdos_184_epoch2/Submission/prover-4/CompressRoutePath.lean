import Submission.CompressRouteCut

/-! Short paths in a supported expanding edge set. A radius `r` ball strictly
exceeds half the support as soon as `r * expansion ≥ size`. -/

namespace Erdos184.Local
open Finset SimpleGraph
open scoped Classical
variable {V I : Type*}

/-- Interpreting a finite edge set on a specified support as a simple graph. Loops
are discarded: they play no role in cuts or in paths. -/
def routeGraph (E : Edges V) (K : Finset V) : SimpleGraph V where
  Adj x y := x ∈ K ∧ y ∈ K ∧ s(x,y) ∈ E ∧ x ≠ y
  symm := ⟨fun x y ⟨hx, hy, he, hn⟩ => ⟨hy, hx, Sym2.eq_swap (a := x) (b := y) ▸ he, hn.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.2 rfl⟩

private noncomputable def routeBall (E : Edges V) (K : Finset V) (x : V) (n : ℕ) : Finset V :=
  K.filter (fun z => ∃ p : (routeGraph E K).Walk x z, p.length ≤ n)

private theorem routeBall_sub {E : Edges V} {K : Finset V} {x : V} {n : ℕ} :
    routeBall E K x n ⊆ K := filter_subset _ _

private theorem routeBall_mono {E : Edges V} {K : Finset V} {x : V} {i j : ℕ} (h : i ≤ j) :
    routeBall E K x i ⊆ routeBall E K x j := by
  intro z hz
  obtain ⟨hk, p, hp⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hk, p, hp.trans h⟩

private theorem routeBall_center {E : Edges V} {K : Finset V} {x : V} (hx : x ∈ K) (n : ℕ) :
    x ∈ routeBall E K x n := mem_filter.mpr ⟨hx, Walk.nil, Nat.zero_le _⟩

private theorem routeBall_grow {E : Edges V} {K : Finset V} {a : ℕ} (h : Expands E K a)
    {x : V} (hx : x ∈ K) (n : ℕ) (small : 2*(routeBall E K x n).card ≤ K.card) :
    (routeBall E K x n).card + a ≤ (routeBall E K x (n+1)).card := by
  classical
  let A := routeBall E K x n
  let B := routeBall E K x (n+1)
  have sub : A ⊆ B := routeBall_mono (Nat.le_succ _)
  have hk : A ⊆ K := routeBall_sub
  have hc := Finset.card_sdiff_add_card_eq_card hk
  have hs : A.card ≤ (K \ A).card := by change 2*A.card ≤ K.card at small; omega
  have lo : a*A.card ≤ cut E A (K \ A) := by simpa only [min_eq_left hs] using h A hk
  have row (v : V) (hv : v ∈ A) : neighbors E (K \ A) v ⊆ B \ A := by
    intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    obtain ⟨hkz, hza⟩ := mem_sdiff.mp hz
    obtain ⟨hkv, p, hp⟩ := mem_filter.mp hv
    have hadj : (routeGraph E K).Adj v z := ⟨hkv, hkz, he, fun eq => hza (eq ▸ hv)⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hkz, p.concat hadj, by simpa using hp⟩, hza⟩
  have hu : cut E A (K \ A) ≤ (B \ A).card*A.card := calc
    _ ≤ ∑ _v ∈ A, (B \ A).card := sum_le_sum fun v hv => card_le_card (row v hv)
    _ = _ := by simp [mul_comm]
  have pos : 0 < A.card := card_pos.mpr ⟨x, routeBall_center hx n⟩
  have hg := Nat.le_of_mul_le_mul_right (lo.trans hu) pos
  have hc' := Finset.card_sdiff_add_card_eq_card sub
  change A.card + a ≤ B.card
  omega

private theorem routeBall_large {E : Edges V} {K : Finset V} {a r : ℕ} (h : Expands E K a)
    (hr : K.card ≤ r*a) {x : V} (hx : x ∈ K) : K.card < 2*(routeBall E K x r).card := by
  by_contra! hc
  have grow (n : ℕ) (hn : n ≤ r) : 1+n*a ≤ (routeBall E K x n).card := by
    induction n with
    | zero => simpa using (card_pos.mpr ⟨x, routeBall_center (E := E) hx 0⟩)
    | succ n ih =>
      have hm : n ≤ r := by omega
      have hle := card_le_card (routeBall_mono (E := E) (K := K) (x := x) hm)
      have step := routeBall_grow h hx n (by omega)
      have prev := ih hm
      rw [Nat.succ_mul]
      omega
  have := grow r le_rfl
  omega

/-- Two large balls meet. Concatenate their walks and erase cycles; the resulting
simple path remains just as short and uses only edges of the given core. -/
theorem route_short_path {E : Edges V} {K : Finset V} {a r : ℕ} (h : Expands E K a)
    (hr : K.card ≤ r*a) {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ p : (routeGraph E K).Walk x y, p.IsPath ∧ p.length ≤ r+r := by
  classical
  have X := routeBall_large h hr hx
  have Y := routeBall_large h hr hy
  have meet : ¬ Disjoint (routeBall E K x r) (routeBall E K y r) := by
    intro hd
    have hu := card_le_card (union_subset (routeBall_sub (E := E) (K := K) (x := x) (n := r))
      (routeBall_sub (E := E) (K := K) (x := y) (n := r)))
    rw [card_union_of_disjoint hd] at hu
    omega
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp meet
  obtain ⟨_, p, hp⟩ := mem_filter.mp hz
  obtain ⟨_, q, hq⟩ := mem_filter.mp hz'
  let w := p.append q.reverse
  refine ⟨w.bypass, w.bypass_isPath, w.length_bypass_le_length.trans ?_⟩
  simpa only [w, Walk.length_append, Walk.length_reverse] using Nat.add_le_add hp hq

/- Passing from Mathlib walks to the scheduler's oriented tokens. -/

/-- All tokens produced here are actual (unmarked) arcs. -/
def walkArcs {G : SimpleGraph V} {x y : V} : G.Walk x y → List (Arc V I)
  | .nil => []
  | .cons' u v _ _ p => ⟨u,v,none⟩ :: walkArcs p

theorem walkArcs_chain {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    Chain x (walkArcs (I := I) p) y := by
  induction p with
  | nil => exact Chain.nil _
  | cons h p ih => exact Chain.cons ⟨_,_,none⟩ rfl ih

theorem walkArcs_points {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    points (walkArcs (I := I) p) y = p.support := by
  induction p with
  | nil => rfl
  | cons h p ih => exact congrArg (List.cons _) ih

theorem walkArcs_edges {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    (walkArcs (I := I) p).map Arc.edge = p.edges := by
  induction p with
  | nil => rfl
  | cons h p ih => exact congrArg (List.cons _) ih

theorem walkArcs_length {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    (walkArcs (I := I) p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => exact congrArg Nat.succ ih

theorem walkArcs_real {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    ∀ a ∈ walkArcs (I := I) p, a.mark = none := by
  induction p with
  | nil => simp [walkArcs]
  | cons h p ih => simp only [walkArcs, List.mem_cons, forall_eq_or_imp]; exact ⟨trivial, ih⟩

theorem routeGraph_support {E : Edges V} {K : Finset V} {x y : V}
    (p : (routeGraph E K).Walk x y) (hx : x ∈ K) : ∀ v ∈ p.support, v ∈ K := by
  induction p with
  | nil => simpa using hx
  | cons h p ih => simp only [Walk.support_cons, List.mem_cons, forall_eq_or_imp]; exact ⟨hx, ih h.2.1⟩

noncomputable def routeEdges (P : List (Arc V I)) : Edges V := (P.map Arc.edge).toFinset

theorem routeEdges_subset {P : List (Arc V I)} {E : Edges V} (h : ∀ a ∈ P, a.edge ∈ E) :
    routeEdges P ⊆ E := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  exact h a ha

theorem route_neighbors_union_card {E F : Edges V} (hd : Disjoint E F) (A : Finset V) (v : V) :
    (neighbors (E ∪ F) A v).card = (neighbors E A v).card + (neighbors F A v).card := by
  classical
  have eqn : neighbors (E ∪ F) A v = neighbors E A v ∪ neighbors F A v := by
    ext z
    simp only [neighbors, mem_filter, mem_union]
    tauto
  rw [eqn, card_union_of_disjoint]
  exact disjoint_left.mpr fun _ h₁ h₂ => disjoint_left.mp hd (mem_filter.mp h₁).2 (mem_filter.mp h₂).2

theorem route_neighbors_supported {E : Edges V} {S A : Finset V} (hs : Supported E S) (hA : S ⊆ A)
    (v : V) : neighbors E A v = neighbors E S v := by
  apply Subset.antisymm _ (route_neighbors_mono Subset.rfl hA v)
  intro z hz
  have he := (mem_filter.mp hz).2
  exact mem_filter.mpr ⟨(hs v z he).2, he⟩

/-- Exact degree of a nonempty simple path on any finite set containing its vertices. -/
theorem route_walk_degree {G : SimpleGraph V} {x y : V} {p : G.Walk x y} (hp : p.IsPath)
    (hne : x ≠ y) {A : Finset V} (hin : ∀ z ∈ p.support, z ∈ A) (v : V) :
    (neighbors p.edges.toFinset A v).card =
      (if v = x ∨ v = y then 1 else if v ∈ p.support then 2 else 0) := by
  classical
  have eqn : (neighbors p.edges.toFinset A v : Set V) = p.toSubgraph.neighborSet v := by
    ext z
    change z ∈ neighbors p.edges.toFinset A v ↔ p.toSubgraph.Adj v z
    rw [Walk.adj_toSubgraph_iff_mem_edges]
    exact ⟨fun hz => List.mem_toFinset.mp (mem_filter.mp hz).2,
      fun he => mem_filter.mpr ⟨hin z (p.snd_mem_support_of_mem_edges he), List.mem_toFinset.mpr he⟩⟩
  rw [← Set.ncard_coe_finset, eqn]
  have hnp : ¬p.Nil := Walk.not_nil_of_ne hne
  by_cases hstart : v = x
  · subst v; simp [hp.neighborSet_toSubgraph_startpoint hnp]
  by_cases hend : v = y
  · subst v; simp [hp.neighborSet_toSubgraph_endpoint hnp]
  simp only [hstart, hend, or_self, if_false]
  by_cases hm : v ∈ p.support
  · rw [if_pos hm]
    obtain ⟨i,hi,hil⟩ := p.mem_support_iff_exists_getVert.mp hm
    have hi₀ : i ≠ 0 := fun he => hstart (by simpa only [he, Walk.getVert_zero] using hi.symm)
    have hi₁ : i < p.length := lt_of_le_of_ne hil fun he =>
      hend (by simpa only [he, Walk.getVert_length] using hi.symm)
    rw [← hi]
    exact hp.ncard_neighborSet_toSubgraph_internal_eq_two hi₀ hi₁
  · have empty : p.toSubgraph.neighborSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun _ he => hm (Walk.mem_support_of_adj_toSubgraph he)
    simp [empty, hm]

end Erdos184.Local
