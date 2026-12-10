import Submission.OnlinePairing.Alternating
import Submission.OnlinePairing.Graphs
import Submission.OnlinePairing.Ledger

/-!
# Cyclic orderings, their exact incidence lifts, and freed alternating pairs

The cyclic-map bridge is deliberately local: it does not depend on the
rainbow-forest cleanup theorem. All lifted cycles have injective left vertices
and injective right vertices, and their edge identities are exact.
-/

namespace OnlinePairing

open SimpleGraph ColoredLift
open scoped Classical

variable {A W V : Type*} {n : ℕ}

namespace Cyclic

lemma cycleGraph_adj_rotate (hn : 2 ≤ n) {i j : Fin n} :
    (cycleGraph n).Adj i j ↔ i = finRotate n j ∨ j = finRotate n i := by
  match n with
  | 0 | 1 => omega
  | k + 2 =>
    rw [cycleGraph_adj, finRotate_apply, finRotate_apply]
    simp only [sub_eq_iff_eq_add, add_comm]

lemma cycleGraph_edgeSet_eq_range (hn : 2 ≤ n) :
    (cycleGraph n).edgeSet = Set.range (fun i : Fin n => s(i, finRotate n i)) := by
  ext z
  induction z using Sym2.ind with
  | _ i j =>
    constructor
    · intro hij
      rcases (cycleGraph_adj_rotate hn).mp hij with hi | hj
      · change i = finRotate n j at hi
        exact ⟨j, by dsimp; rw [hi, Sym2.eq_swap]⟩
      · change j = finRotate n i at hj
        exact ⟨i, by dsimp; rw [hj]⟩
    · rintro ⟨a, ha⟩
      dsimp at ha
      have hmem : s(a, finRotate n a) ∈ (cycleGraph n).edgeSet :=
        (cycleGraph_adj_rotate hn).mpr (Or.inr rfl)
      rwa [ha] at hmem

variable {G : SimpleGraph V}

def hom (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) : cycleGraph n →g G where
  toFun := q
  map_rel' := by
    intro i j hij
    rcases (cycleGraph_adj_rotate (by omega)).mp hij with h | h
    · rw [h]
      exact (ha j).symm
    · rw [h]
      exact ha i

/-- The exact image of a cyclic ordering. -/
def subgraph (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) : G.Subgraph :=
  (⊤ : (cycleGraph n).Subgraph).map (hom hn q ha)

@[simp] lemma subgraph_edgeSet (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    (subgraph hn q ha).edgeSet = Set.range (fun i => s(q i, q (finRotate n i))) := by
  rw [subgraph, Subgraph.edgeSet_map, Subgraph.edgeSet_top,
    cycleGraph_edgeSet_eq_range (by omega), ← Set.range_comp]
  rfl

@[simp] lemma subgraph_verts (hn : 3 ≤ n) (q : Fin n → V)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    (subgraph hn q ha).verts = Set.range q := by
  simp [subgraph, hom]

noncomputable def iso (hn : 3 ≤ n) (q : Fin n → V) (hq : Function.Injective q)
    (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    cycleGraph n ≃g (subgraph hn q ha).coe where
  toEquiv := Equiv.ofBijective (fun i => ⟨q i, by simp⟩) (by
    constructor
    · intro i j h
      exact hq (congrArg Subtype.val h)
    · intro v
      have hv : v.val ∈ Set.range q := by simpa using v.property
      obtain ⟨i, hi⟩ := hv
      exact ⟨i, Subtype.ext hi⟩)
  map_rel_iff' := by
    intro i j
    change (∃ a b, (cycleGraph n).Adj a b ∧ q a = q i ∧ q b = q j) ↔ _
    constructor
    · rintro ⟨a, b, hab, hai, hbj⟩
      simpa only [hq hai, hq hbj] using hab
    · intro hij
      exact ⟨i, j, hij, rfl, rfl⟩

lemma connected_regular [Fintype V] (hn : 3 ≤ n) (q : Fin n → V)
    (hq : Function.Injective q) (ha : ∀ i, G.Adj (q i) (q (finRotate n i))) :
    (subgraph hn q ha).coe.Connected ∧ (subgraph hn q ha).coe.IsRegularOfDegree 2 := by
  classical
  let e := iso hn q hq ha
  have hc : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 3 + m = (m + 2) + 1 by omega]
    exact cycleGraph_connected
  have hr : (cycleGraph n).IsRegularOfDegree 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 3 m]
    intro i
    exact cycleGraph_degree_three_le
  refine ⟨e.connected_iff.mp hc, ?_⟩
  intro v
  obtain ⟨i, rfl⟩ := e.surjective v
  rw [e.degree_eq]
  exact hr i

/-- The same cycle, viewed in its own spanning graph. -/
def core (C : G.Subgraph) : C.spanningCoe.Subgraph where
  verts := C.verts
  Adj := C.Adj
  adj_sub := id
  edge_vert := C.edge_vert
  symm := C.symm

lemma core_good [Fintype V] {C : G.Subgraph} (hC : GoodPiece C) : GoodPiece (core C) := by
  rcases hC with hc | he
  · left
    refine ⟨hc.1, ?_⟩
    intro u
    have hu := hc.2 ⟨u.val, u.property⟩
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard] at hu ⊢
    exact hu
  · right
    rw [SimpleGraph.coe_edgeFinset_card_eq_ncard] at he ⊢
    exact he

lemma paid_spanning [Fintype V] (C : G.Subgraph)
    (hC : C.coe.Connected ∧ C.coe.IsRegularOfDegree 2) : Paid C.spanningCoe 1 := by
  have hc : (core C).coe.Connected ∧ (core C).coe.IsRegularOfDegree 2 := by
    refine ⟨hC.1, ?_⟩
    intro u
    have hu := hC.2 ⟨u.val, u.property⟩
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard] at hu ⊢
    exact hu
  exact Paid.of_cycle (core C) hc rfl

end Cyclic

namespace AlternatingLift

def evenIndex (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by have := i.isLt; omega⟩
def oddIndex (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩
def halfIndex (i : Fin (2 * n)) : Fin n := ⟨i.val / 2, by have := i.isLt; omega⟩

@[simp] lemma halfIndex_even (i : Fin n) : halfIndex (evenIndex i) = i := by
  apply Fin.ext
  simp [halfIndex, evenIndex]

@[simp] lemma halfIndex_odd (i : Fin n) : halfIndex (oddIndex i) = i := by
  apply Fin.ext
  simp [halfIndex, oddIndex, Nat.add_div]

lemma index_cases (i : Fin (2 * n)) :
    ∃ j : Fin n, i = evenIndex j ∨ i = oddIndex j := by
  refine ⟨halfIndex i, ?_⟩
  by_cases h : i.val % 2 = 0
  · left
    apply Fin.ext
    dsimp [evenIndex, halfIndex]
    omega
  · right
    apply Fin.ext
    dsimp [oddIndex, halfIndex]
    omega

@[simp] lemma rotate_even (i : Fin n) :
    finRotate (2 * n) (evenIndex i) = oddIndex i := by
  apply Fin.ext
  rw [finRotate_val]
  dsimp [evenIndex, oddIndex]
  apply Nat.mod_eq_of_lt
  have := i.isLt
  omega

@[simp] lemma rotate_odd (i : Fin n) :
    finRotate (2 * n) (oddIndex i) = evenIndex (finRotate n i) := by
  apply Fin.ext
  rw [finRotate_val]
  dsimp [oddIndex, evenIndex]
  rw [finRotate_val]
  have hi := i.isLt
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have heq : i.val + 1 = n := by omega
    have heq' : 2 * i.val + 1 + 1 = 2 * n := by omega
    rw [heq, heq']
    simp

def vertex (q : Fin n → A) (r : Fin n → W) (i : Fin (2 * n)) : A ⊕ W :=
  if i.val % 2 = 0 then Sum.inl (q (halfIndex i)) else Sum.inr (r (halfIndex i))

@[simp] lemma vertex_even (q : Fin n → A) (r : Fin n → W) (i : Fin n) :
    vertex q r (evenIndex i) = Sum.inl (q i) := by
  have h : (evenIndex i).val % 2 = 0 := by dsimp [evenIndex]; omega
  simp only [vertex, h, if_pos, halfIndex_even]

@[simp] lemma vertex_odd (q : Fin n → A) (r : Fin n → W) (i : Fin n) :
    vertex q r (oddIndex i) = Sum.inr (r i) := by
  have h : (oddIndex i).val % 2 ≠ 0 := by dsimp [oddIndex]; omega
  rw [vertex, if_neg h, halfIndex_odd]

lemma injective {q : Fin n → A} {r : Fin n → W}
    (hq : Function.Injective q) (hr : Function.Injective r) :
    Function.Injective (vertex q r) := by
  intro i j hij
  obtain ⟨i, rfl | rfl⟩ := index_cases i <;> obtain ⟨j, rfl | rfl⟩ := index_cases j
  · simp only [vertex_even, Sum.inl.injEq] at hij
    exact congrArg evenIndex (hq hij)
  · simp only [vertex_even, vertex_odd, Sum.inl_ne_inr] at hij
  · simp only [vertex_even, vertex_odd, Sum.inr_ne_inl] at hij
  · simp only [vertex_odd, Sum.inr.injEq] at hij
    exact congrArg oddIndex (hr hij)

lemma adjacent {H : SimpleGraph A} (c : Sym2 A → W) (q : Fin n → A)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) (i : Fin (2 * n)) :
    let r := fun j => c s(q j, q (finRotate n j))
    (graph H c).Adj (vertex q r i) (vertex q r (finRotate (2 * n) i)) := by
  obtain ⟨i, rfl | rfl⟩ := index_cases i
  · simp only [rotate_even, vertex_even, vertex_odd]
    exact incidence_of_mem (ha i) (Sym2.mem_mk_left _ _)
  · simp only [rotate_odd, vertex_even, vertex_odd]
    exact (incidence_of_mem (ha i) (Sym2.mem_mk_right _ _)).symm

lemma edgeSet {G : SimpleGraph (A ⊕ W)} (hn : 2 ≤ n)
    (q : Fin n → A) (r : Fin n → W)
    (ha : ∀ i, G.Adj (vertex q r i) (vertex q r (finRotate (2 * n) i))) :
    (Cyclic.subgraph (by omega : 3 ≤ 2 * n) (vertex q r) ha).edgeSet =
      Set.range (fun i => s(Sum.inl (q i), Sum.inr (r i))) ∪
        Set.range (fun i => s(Sum.inr (r i), Sum.inl (q (finRotate n i)))) := by
  rw [Cyclic.subgraph_edgeSet]
  ext e
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨i, rfl | rfl⟩ := index_cases i
    · exact Or.inl ⟨i, by simp only [rotate_even, vertex_even, vertex_odd]⟩
    · exact Or.inr ⟨i, by simp only [rotate_odd, vertex_even, vertex_odd]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨evenIndex i, by simp only [rotate_even, vertex_even, vertex_odd]⟩
    · exact ⟨oddIndex i, by simp only [rotate_odd, vertex_even, vertex_odd]⟩

lemma incidence_cyclic_iff {H : SimpleGraph A} (c : Sym2 A → W) (hn : 3 ≤ n)
    (q : Fin n → A) (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) (a : A) (w : W) :
    Incidence (Cyclic.subgraph hn q ha).spanningCoe c a w ↔
      (∃ i, a = q i ∧ c s(q i, q (finRotate n i)) = w) ∨
        (∃ i, a = q (finRotate n i) ∧ c s(q i, q (finRotate n i)) = w) := by
  simp only [Incidence, Subgraph.edgeSet_spanningCoe, Cyclic.subgraph_edgeSet, Set.mem_range]
  constructor
  · rintro ⟨e, ⟨i, rfl⟩, ha, hc⟩
    rcases Sym2.mem_iff.mp ha with h | h
    · exact Or.inl ⟨i, h, hc⟩
    · exact Or.inr ⟨i, h, hc⟩
  · rintro (⟨i, hi, hc⟩ | ⟨i, hi, hc⟩)
    · exact ⟨_, ⟨i, rfl⟩, Sym2.mem_iff.mpr (Or.inl hi), hc⟩
    · exact ⟨_, ⟨i, rfl⟩, Sym2.mem_iff.mpr (Or.inr hi), hc⟩

lemma graph_cyclic_edgeSet {H : SimpleGraph A} (c : Sym2 A → W) (hn : 3 ≤ n)
    (q : Fin n → A) (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (graph (Cyclic.subgraph hn q ha).spanningCoe c).edgeSet =
      Set.range (fun i => s(Sum.inl (q i), Sum.inr (c s(q i, q (finRotate n i))))) ∪
        Set.range (fun i => s(Sum.inr (c s(q i, q (finRotate n i))),
          Sum.inl (q (finRotate n i)))) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    cases x <;> cases y <;>
      simp [graph, incidence_cyclic_iff, Set.mem_range, eq_comm, and_comm]

end AlternatingLift

/-- An even rainbow cycle can be paid as one simple lifted cycle, freeing a
matching on all of its left vertices. Both the support and the consumed
auxiliary edges are recorded exactly. -/
theorem rainbow_cycle_frees_matching [Fintype A] [Fintype W]
    (H : SimpleGraph A) (c : Sym2 A → W) (q : Fin n ↪ A)
    (hn : 3 ≤ n) (he : Even n) (ha : ∀ i, H.Adj (q i) (q (finRotate n i)))
    (hr : Function.Injective (fun i => c s(q i, q (finRotate n i)))) :
    ∃ K P : SimpleGraph A, K ≤ H ∧ P ≤ K ∧
      MatchingOn P (Finset.univ.map q) ∧
      (∀ ⦃a b⦄, K.Adj a b → a ∈ Finset.univ.map q) ∧ Paid (graph K c) 1 := by
  classical
  let K := (Cyclic.subgraph hn q ha).spanningCoe
  have hKadj (i : Fin n) : K.Adj (q i) (q (finRotate n i)) := by
    change s(q i, q (finRotate n i)) ∈ K.edgeSet
    rw [Subgraph.edgeSet_spanningCoe, Cyclic.subgraph_edgeSet]
    exact ⟨i, rfl⟩
  obtain ⟨P, hPK, hPM⟩ := exists_alternate_matching K q he hKadj
  refine ⟨K, P, Subgraph.spanningCoe_le _, hPK, hPM, ?_, ?_⟩
  · intro a b hab
    have hv := (Cyclic.subgraph hn q ha).edge_vert hab
    rw [Cyclic.subgraph_verts] at hv
    obtain ⟨i, rfl⟩ := hv
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  · let r := fun i => c s(q i, q (finRotate n i))
    let C := Cyclic.subgraph (by omega : 3 ≤ 2 * n) (AlternatingLift.vertex q r)
      (AlternatingLift.adjacent c q ha)
    have hc : C.coe.Connected ∧ C.coe.IsRegularOfDegree 2 :=
      Cyclic.connected_regular _ _ (AlternatingLift.injective q.injective hr) _
    have hspan : C.spanningCoe = graph K c := by
      apply SimpleGraph.edgeSet_injective
      rw [Subgraph.edgeSet_spanningCoe, AlternatingLift.edgeSet (by omega),
        AlternatingLift.graph_cyclic_edgeSet]
    rw [← hspan]
    exact Cyclic.paid_spanning C hc

end OnlinePairing
