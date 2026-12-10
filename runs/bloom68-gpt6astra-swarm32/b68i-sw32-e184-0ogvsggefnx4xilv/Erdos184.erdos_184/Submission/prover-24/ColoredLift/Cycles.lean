import Submission.ColoredLift.Basic
import Submission.ColoredLift.RainbowCycleBridge

/-!
# Rainbow cycles lift to simple cycles

Explicitly double the cyclic index set, alternating original vertices and
edge colors. Injectivity uses only the rainbow hypothesis, not properness
away from the cycle. The edge-set identity records exactly which original
edges are consumed by the lifted cycle.
-/

namespace ColoredLift

open SimpleGraph LongRainbow

variable {A B : Type*} {n : ℕ}

/-- The even position corresponding to an original vertex. -/
def evenIndex (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by have := i.isLt; omega⟩

/-- The odd position corresponding to the following edge color. -/
def oddIndex (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- Forget which of the two positions is being used. -/
def halfIndex (i : Fin (2 * n)) : Fin n := ⟨i.val / 2, by have := i.isLt; omega⟩

@[simp] lemma halfIndex_even (i : Fin n) : halfIndex (evenIndex i) = i := by
  apply Fin.ext
  simp [halfIndex, evenIndex]

@[simp] lemma halfIndex_odd (i : Fin n) : halfIndex (oddIndex i) = i := by
  apply Fin.ext
  simp [halfIndex, oddIndex, Nat.add_div]

lemma doubled_index_cases (i : Fin (2 * n)) :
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

lemma rotate_val (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases hi : i = Fin.last n
    · subst i
      simp
    · rw [coe_finRotate_of_ne_last hi, Nat.mod_eq_of_lt]
      have := Fin.val_lt_last hi
      omega

@[simp] lemma rotate_even (i : Fin n) :
    finRotate (2 * n) (evenIndex i) = oddIndex i := by
  apply Fin.ext
  rw [rotate_val]
  dsimp [evenIndex, oddIndex]
  apply Nat.mod_eq_of_lt
  have := i.isLt
  omega

@[simp] lemma rotate_odd (i : Fin n) :
    finRotate (2 * n) (oddIndex i) = evenIndex (finRotate n i) := by
  apply Fin.ext
  rw [rotate_val]
  dsimp [oddIndex, evenIndex]
  rw [rotate_val]
  have hi := i.isLt
  by_cases h : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have heq : i.val + 1 = n := by omega
    have heq' : 2 * i.val + 1 + 1 = 2 * n := by omega
    rw [heq, heq']
    simp

/-- Alternating cyclic vertices and edge colors. -/
def alternating (q : Fin n → A) (r : Fin n → B) (i : Fin (2 * n)) : A ⊕ B :=
  if i.val % 2 = 0 then Sum.inl (q (halfIndex i)) else Sum.inr (r (halfIndex i))

@[simp] lemma alternating_even (q : Fin n → A) (r : Fin n → B) (i : Fin n) :
    alternating q r (evenIndex i) = Sum.inl (q i) := by
  have h : (evenIndex i).val % 2 = 0 := by dsimp [evenIndex]; omega
  simp only [alternating, h, if_pos, halfIndex_even]

@[simp] lemma alternating_odd (q : Fin n → A) (r : Fin n → B) (i : Fin n) :
    alternating q r (oddIndex i) = Sum.inr (r i) := by
  have h : (oddIndex i).val % 2 ≠ 0 := by dsimp [oddIndex]; omega
  rw [alternating, if_neg h, halfIndex_odd]

lemma alternating_injective {q : Fin n → A} {r : Fin n → B}
    (hq : Function.Injective q) (hr : Function.Injective r) :
    Function.Injective (alternating q r) := by
  intro i j hij
  obtain ⟨i, rfl | rfl⟩ := doubled_index_cases i <;>
    obtain ⟨j, rfl | rfl⟩ := doubled_index_cases j
  · simp only [alternating_even, Sum.inl.injEq] at hij
    exact congrArg evenIndex (hq hij)
  · simp only [alternating_even, alternating_odd, Sum.inl_ne_inr] at hij
  · simp only [alternating_even, alternating_odd, Sum.inr_ne_inl] at hij
  · simp only [alternating_odd, Sum.inr.injEq] at hij
    exact congrArg oddIndex (hr hij)

lemma alternating_adj {H : SimpleGraph A} (c : Sym2 A → B) (q : Fin n → A)
    (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) (i : Fin (2 * n)) :
    let r := fun j => c s(q j, q (finRotate n j))
    (graph H c).Adj (alternating q r i) (alternating q r (finRotate (2 * n) i)) := by
  obtain ⟨i, rfl | rfl⟩ := doubled_index_cases i
  · simp only [rotate_even, alternating_even, alternating_odd]
    exact incidence_of_mem (ha i) (Sym2.mem_mk_left _ _)
  · simp only [rotate_odd, alternating_even, alternating_odd]
    exact (incidence_of_mem (ha i) (Sym2.mem_mk_right _ _)).symm

lemma alternating_edgeSet {G : SimpleGraph (A ⊕ B)} (hn : 3 ≤ n)
    (q : Fin n → A) (r : Fin n → B)
    (ha : ∀ i, G.Adj (alternating q r i) (alternating q r (finRotate (2 * n) i))) :
    (cyclicSubgraph (by omega : 3 ≤ 2 * n) (alternating q r) ha).edgeSet =
      Set.range (fun i => s(Sum.inl (q i), Sum.inr (r i))) ∪
        Set.range (fun i => s(Sum.inr (r i), Sum.inl (q (finRotate n i)))) := by
  rw [cyclicSubgraph_edgeSet]
  ext e
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨i, rfl | rfl⟩ := doubled_index_cases i
    · exact Or.inl ⟨i, by simp only [rotate_even, alternating_even, alternating_odd]⟩
    · exact Or.inr ⟨i, by simp only [rotate_odd, alternating_even, alternating_odd]⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨evenIndex i, by simp only [rotate_even, alternating_even, alternating_odd]⟩
    · exact ⟨oddIndex i, by simp only [rotate_odd, alternating_even, alternating_odd]⟩

lemma incidence_cyclic_iff {H : SimpleGraph A} (c : Sym2 A → B) (hn : 3 ≤ n)
    (q : Fin n → A) (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) (a : A) (b : B) :
    Incidence (cyclicSubgraph hn q ha).spanningCoe c a b ↔
      (∃ i, a = q i ∧ c s(q i, q (finRotate n i)) = b) ∨
        (∃ i, a = q (finRotate n i) ∧ c s(q i, q (finRotate n i)) = b) := by
  simp only [Incidence, Subgraph.edgeSet_spanningCoe, cyclicSubgraph_edgeSet,
    Set.mem_range]
  constructor
  · rintro ⟨e, ⟨i, rfl⟩, ha, hc⟩
    rcases Sym2.mem_iff.mp ha with h | h
    · exact Or.inl ⟨i, h, hc⟩
    · exact Or.inr ⟨i, h, hc⟩
  · rintro (⟨i, hi, hc⟩ | ⟨i, hi, hc⟩)
    · exact ⟨_, ⟨i, rfl⟩, Sym2.mem_iff.mpr (Or.inl hi), hc⟩
    · exact ⟨_, ⟨i, rfl⟩, Sym2.mem_iff.mpr (Or.inr hi), hc⟩

lemma graph_cyclic_edgeSet {H : SimpleGraph A} (c : Sym2 A → B) (hn : 3 ≤ n)
    (q : Fin n → A) (ha : ∀ i, H.Adj (q i) (q (finRotate n i))) :
    (graph (cyclicSubgraph hn q ha).spanningCoe c).edgeSet =
      Set.range (fun i => s(Sum.inl (q i), Sum.inr (c s(q i, q (finRotate n i))))) ∪
        Set.range (fun i => s(Sum.inr (c s(q i, q (finRotate n i))),
          Sum.inl (q (finRotate n i)))) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    cases x <;> cases y <;>
      simp [graph, incidence_cyclic_iff, Set.mem_range, eq_comm, and_comm]

open scoped Classical in
/-- A rainbow original cycle lifts to a simple connected 2-regular subgraph.
The spanning edge set of that subgraph is exactly the lift of the consumed
original graph, which has `n` edges. -/
theorem rainbowCycle_lifts [Fintype A] [Fintype B] {H : SimpleGraph A}
    {c : Sym2 A → B} (h : RainbowCycle H c n) :
    ∃ K : SimpleGraph A, K ≤ H ∧ K.edgeFinset.card = n ∧
      ∃ C : (graph H c).Subgraph,
        (C.coe.Connected ∧ C.coe.IsRegularOfDegree 2) ∧
          C.spanningCoe = graph K c := by
  classical
  obtain ⟨hn, q, hq, ha, hc⟩ := h
  let K := (cyclicSubgraph hn q ha).spanningCoe
  let r := fun i => c s(q i, q (finRotate n i))
  let C := cyclicSubgraph (by omega : 3 ≤ 2 * n) (alternating q r) (alternating_adj c q ha)
  have he : Function.Injective (fun i => s(q i, q (finRotate n i))) := by
    intro i j hij
    exact hc (congrArg c hij)
  refine ⟨K, Subgraph.spanningCoe_le _, ?_, C,
    cyclicSubgraph_connected_regular _ _ (alternating_injective hq hc) _, ?_⟩
  · rw [← Set.ncard_coe_finset, coe_edgeFinset, Subgraph.edgeSet_spanningCoe,
      cyclicSubgraph_edgeSet, Set.ncard_range_of_injective he]
    simp
  · apply edgeSet_injective
    rw [Subgraph.edgeSet_spanningCoe, alternating_edgeSet hn,
      graph_cyclic_edgeSet]

end ColoredLift
