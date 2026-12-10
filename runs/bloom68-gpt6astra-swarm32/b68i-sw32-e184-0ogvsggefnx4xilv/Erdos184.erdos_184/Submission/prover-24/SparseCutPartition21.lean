import Mathlib

/-!
# Sparse-cut expander partitions

Every finite vertex set has a partition into induced edge-expanders after
removing at most `k * n * floor(log₂ n)` edges. The proof charges each sparse
cut to its smaller side and telescopes the binary-logarithmic vertex potential.
-/

open scoped BigOperators

namespace SparseCutPartition21

variable {V : Type*} [DecidableEq V]

/-- The actual unordered graph edges with both endpoints in a finite set. -/
def insideEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Finset (Sym2 V) :=
  (G.interedges S S).image (fun uv ↦ s(uv.1, uv.2))

/-- The actual unordered graph edges between two finite sets. -/
def cutEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    Finset (Sym2 V) :=
  (G.interedges S T).image (fun uv ↦ s(uv.1, uv.2))

@[simp]
theorem mem_insideEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (u v : V) :
    s(u, v) ∈ insideEdges G S ↔ u ∈ S ∧ v ∈ S ∧ G.Adj u v := by
  simp only [insideEdges, Finset.mem_image, SimpleGraph.mem_interedges_iff,
    Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx, hy, hxy⟩
    · exact ⟨hy, hx, hxy.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩

@[simp]
theorem mem_cutEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (u v : V) :
    s(u, v) ∈ cutEdges G S T ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∈ T) ∨ (v ∈ S ∧ u ∈ T)) := by
  simp only [cutEdges, Finset.mem_image, SimpleGraph.mem_interedges_iff,
    Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hxy⟩, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hxy, Or.inl ⟨hx, hy⟩⟩
    · exact ⟨hxy.symm, Or.inr ⟨hx, hy⟩⟩
  · rintro ⟨huv, h⟩
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨v, u, ⟨hv, hu, huv.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

@[simp]
theorem insideEdges_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    insideEdges G ∅ = ∅ := by
  simp [insideEdges]

theorem insideEdges_mono (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hST : S ⊆ T) : insideEdges G S ⊆ insideEdges G T := by
  rintro e he
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hu, hv, huv⟩ := (mem_insideEdges G S u v).mp he
    exact (mem_insideEdges G T u v).mpr ⟨hST hu, hST hv, huv⟩

theorem card_cutEdges_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : (cutEdges G S T).card ≤ (G.interedges S T).card :=
  Finset.card_image_le

/-- A split accounts for every edge by the two interiors and the crossing cut. -/
theorem insideEdges_union (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    insideEdges G (S ∪ T) = insideEdges G S ∪ insideEdges G T ∪ cutEdges G S T := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp only [Finset.mem_union, mem_insideEdges, mem_cutEdges]; tauto

/-- Binary union of partitions of disjoint finite vertex sets. -/
def unionPartition {S T : Finset V} (P : Finpartition S) (Q : Finpartition T)
    (hST : Disjoint S T) : Finpartition (S ∪ T) where
  parts := P.parts ∪ Q.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    simp only [Finset.mem_coe, Finset.mem_union] at hA hB
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact P.disjoint hA hB hAB
    · exact hST.mono (P.le hA) (Q.le hB)
    · exact hST.symm.mono (Q.le hA) (P.le hB)
    · exact Q.disjoint hA hB hAB
  sup_parts := by rw [Finset.sup_union, P.sup_parts, Q.sup_parts]; rfl
  bot_notMem := by simp only [Finset.mem_union, not_or]; exact ⟨P.bot_notMem, Q.bot_notMem⟩

@[simp]
theorem unionPartition_parts {S T : Finset V} (P : Finpartition S) (Q : Finpartition T)
    (hST : Disjoint S T) : (unionPartition P Q hST).parts = P.parts ∪ Q.parts := rfl

/-- Induced edge-expansion on a finite vertex block, including the empty subset. -/
def Expands (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℝ) (S : Finset V) : Prop :=
  ∀ X ⊆ S, 2 * X.card ≤ S.card →
    k * (X.card : ℝ) ≤ ((G.interedges X (S \ X)).card : ℝ)

/-- Edges removed when retaining exactly the induced graphs on the partition blocks. -/
def removedEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) : Finset (Sym2 V) :=
  insideEdges G S \ P.parts.biUnion (insideEdges G)

/-- The potential drop pays the smaller side of a binary split. -/
theorem log_potential_split {a b : ℕ} (hab : a ≤ b) :
    a * Nat.log 2 a + b * Nat.log 2 b + a ≤ (a + b) * Nat.log 2 (a + b) := by
  by_cases ha : a = 0
  · simp [ha]
  have hloga : Nat.log 2 a + 1 ≤ Nat.log 2 (a + b) := by
    rw [← Nat.log_mul_base (by decide : 1 < 2) ha]
    exact Nat.log_mono_right (by omega)
  have hlogb : Nat.log 2 b ≤ Nat.log 2 (a + b) := Nat.log_mono_right (by omega)
  calc
    _ = a * (Nat.log 2 a + 1) + b * Nat.log 2 b := by ring
    _ ≤ a * Nat.log 2 (a + b) + b * Nat.log 2 (a + b) :=
      Nat.add_le_add (Nat.mul_le_mul_left a hloga) (Nat.mul_le_mul_left b hlogb)
    _ = _ := by ring

/-- The removed set for a union is covered by the two recursive removed sets and
one crossing cut. -/
theorem removedEdges_union_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (P : Finpartition S) (Q : Finpartition T)
    (hST : Disjoint S T) :
    removedEdges G (unionPartition P Q hST) ⊆
      removedEdges G P ∪ removedEdges G Q ∪ cutEdges G S T := by
  intro e he
  simp only [removedEdges, unionPartition_parts, Finset.union_biUnion,
    insideEdges_union, Finset.mem_sdiff, Finset.mem_union] at he ⊢
  tauto

theorem card_removedEdges_union_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (P : Finpartition S) (Q : Finpartition T)
    (hST : Disjoint S T) :
    (removedEdges G (unionPartition P Q hST)).card ≤
      (removedEdges G P).card + (removedEdges G Q).card + (G.interedges S T).card := by
  calc
    _ ≤ (removedEdges G P ∪ removedEdges G Q ∪ cutEdges G S T).card :=
      Finset.card_le_card (removedEdges_union_subset G P Q hST)
    _ ≤ (removedEdges G P ∪ removedEdges G Q).card + (cutEdges G S T).card :=
      Finset.card_union_le _ _
    _ ≤ ((removedEdges G P).card + (removedEdges G Q).card) +
        (G.interedges S T).card :=
      Nat.add_le_add (Finset.card_union_le _ _) (card_cutEdges_le G S T)

/-- Every finite induced graph splits into edge-expanders with an explicit
logarithmic sparse-cut budget. The expansion parameter is an arbitrary
nonnegative real number. -/
theorem exists_expanding_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℝ) (hk : 0 ≤ k) (S : Finset V) :
    ∃ P : Finpartition S,
      (∀ B ∈ P.parts, Expands G k B) ∧
      ((removedEdges G P).card : ℝ) ≤ k * (S.card * Nat.log 2 S.card : ℕ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S = ∅
    · subst S
      refine ⟨Finpartition.empty _, ?_, ?_⟩
      · simp
      · simp [removedEdges]
    by_cases hgood : Expands G k S
    · refine ⟨Finpartition.indiscrete hS, ?_, ?_⟩
      · simpa only [Finpartition.indiscrete_parts, Finset.mem_singleton, forall_eq] using hgood
      · simp only [removedEdges, Finpartition.indiscrete_parts, Finset.singleton_biUnion,
          Finset.sdiff_self, Finset.card_empty, Nat.cast_zero]
        positivity
    unfold Expands at hgood
    push Not at hgood
    obtain ⟨X, hXS, hsmall, hcut⟩ := hgood
    have hXne : X ≠ ∅ := by
      intro hX
      simp [hX] at hcut
    have hXpos : 0 < X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hXne)
    have hXlt : X.card < S.card := by omega
    have hXss : X ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hXS, by
      intro heq
      simp [heq] at hXlt⟩
    let Y := S \ X
    have hsum : X.card + Y.card = S.card := by
      dsimp [Y]
      simpa only [Nat.add_comm] using Finset.card_sdiff_add_card_eq_card hXS
    have hYlt : Y.card < S.card := by omega
    have hYss : Y ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, by
      intro heq
      simp [heq] at hYlt⟩
    obtain ⟨PX, hPX, hcostX⟩ := ih X hXss
    obtain ⟨PY, hPY, hcostY⟩ := ih Y hYss
    have hdisj : Disjoint X Y := Finset.disjoint_sdiff
    have hunion : X ∪ Y = S := Finset.union_sdiff_of_subset hXS
    let P : Finpartition S := (unionPartition PX PY hdisj).copy hunion
    have hparts : P.parts = PX.parts ∪ PY.parts := rfl
    have hrem : removedEdges G P = removedEdges G (unionPartition PX PY hdisj) := by
      simp only [P, removedEdges, Finpartition.copy_parts, unionPartition_parts, hunion]
    refine ⟨P, ?_, ?_⟩
    · intro B hB
      rw [hparts] at hB
      exact (Finset.mem_union.mp hB).elim (hPX B) (hPY B)
    · have hcard := card_removedEdges_union_le G PX PY hdisj
      rw [← hrem] at hcard
      have hcard' : ((removedEdges G P).card : ℝ) ≤
          ((removedEdges G PX).card : ℝ) + ((removedEdges G PY).card : ℝ) +
            ((G.interedges X Y).card : ℝ) := by exact_mod_cast hcard
      have hpot := log_potential_split (a := X.card) (b := Y.card) (by omega)
      rw [hsum] at hpot
      have hpot' : (X.card * Nat.log 2 X.card : ℕ) +
          (Y.card * Nat.log 2 Y.card : ℕ) + (X.card : ℝ) ≤
            (S.card * Nat.log 2 S.card : ℕ) := by exact_mod_cast hpot
      have hcut' : ((G.interedges X Y).card : ℝ) ≤ k * X.card := hcut.le
      calc
        _ ≤ ((removedEdges G PX).card : ℝ) + ((removedEdges G PY).card : ℝ) +
            ((G.interedges X Y).card : ℝ) := hcard'
        _ ≤ k * (X.card * Nat.log 2 X.card : ℕ) +
            k * (Y.card * Nat.log 2 Y.card : ℕ) + k * (X.card : ℝ) :=
          add_le_add (add_le_add hcostX hcostY) hcut'
        _ = k * ((X.card * Nat.log 2 X.card : ℕ) +
            (Y.card * Nat.log 2 Y.card : ℕ) + (X.card : ℝ)) := by ring
        _ ≤ k * (S.card * Nat.log 2 S.card : ℕ) := mul_le_mul_of_nonneg_left hpot' hk

/-- Internal block edges are all internal to the ambient finite vertex set. -/
theorem biUnion_insideEdges_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) :
    P.parts.biUnion (insideEdges G) ⊆ insideEdges G S := by
  intro e he
  obtain ⟨B, hB, heB⟩ := Finset.mem_biUnion.mp he
  exact insideEdges_mono G (P.le hB) heB

/-- Different blocks give edge-disjoint actual induced graphs. -/
theorem pairwiseDisjoint_insideEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) :
    (P.parts : Set (Finset V)).PairwiseDisjoint (insideEdges G) := by
  intro A hA B hB hAB
  apply Finset.disjoint_left.mpr
  intro e heA heB
  induction e using Sym2.ind with
  | _ u v =>
    have huA := ((mem_insideEdges G A u v).mp heA).1
    have huB := ((mem_insideEdges G B u v).mp heB).1
    exact Finset.disjoint_left.mp (P.disjoint hA hB hAB) huA huB

/-- The removed edges and all block interiors are disjoint. -/
theorem disjoint_removedEdges_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) :
    Disjoint (removedEdges G P) (P.parts.biUnion (insideEdges G)) :=
  Finset.sdiff_disjoint

/-- Exact edge coverage, without adding or duplicating any original edge. -/
theorem removedEdges_union_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) :
    removedEdges G P ∪ P.parts.biUnion (insideEdges G) = insideEdges G S :=
  Finset.sdiff_union_of_subset (biUnion_insideEdges_subset G P)

/-- The original edge count is exactly the cut count plus all block edge counts. -/
theorem card_removedEdges_add_sum_blocks (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) :
    (removedEdges G P).card + (∑ B ∈ P.parts, (insideEdges G B).card) =
      (insideEdges G S).card := by
  rw [← Finset.card_biUnion (pairwiseDisjoint_insideEdges G P)]
  exact Finset.card_sdiff_add_card_eq_card (biUnion_insideEdges_subset G P)

@[simp]
theorem mem_removedEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) (u v : V) :
    s(u, v) ∈ removedEdges G P ↔
      u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ ¬ ∃ B ∈ P.parts, u ∈ B ∧ v ∈ B := by
  simp only [removedEdges, Finset.mem_sdiff, mem_insideEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨hu, hv, huv⟩, hn⟩
    refine ⟨hu, hv, huv, ?_⟩
    rintro ⟨B, hB, huB, hvB⟩
    exact hn ⟨B, hB, huB, hvB, huv⟩
  · rintro ⟨hu, hv, huv, hn⟩
    refine ⟨⟨hu, hv, huv⟩, ?_⟩
    rintro ⟨B, hB, huB, hvB, _⟩
    exact hn ⟨B, hB, huB, hvB⟩

/-- The deletion graph has exactly the original edges within the partition
blocks, on vertices of the specified ambient set. -/
theorem deleteEdges_adj_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (G.deleteEdges (removedEdges G P)).Adj u v ↔
      G.Adj u v ∧ ∃ B ∈ P.parts, u ∈ B ∧ v ∈ B := by
  classical
  simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe, mem_removedEdges, hu, hv]
  by_cases hc : ∃ B ∈ P.parts, u ∈ B ∧ v ∈ B <;> simp [hc]

/-- No edge internal to a block is changed by the deletion. -/
theorem induce_deleteEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (P : Finpartition S) {B : Finset V} (hB : B ∈ P.parts) :
    (G.deleteEdges (removedEdges G P)).induce (B : Set V) = G.induce (B : Set V) := by
  ext u v
  rw [SimpleGraph.induce_adj, SimpleGraph.induce_adj,
    deleteEdges_adj_iff G P (P.le hB u.property) (P.le hB v.property)]
  exact and_iff_left ⟨B, hB, u.property, v.property⟩

section Finite

/-- Interedge counts commute with the inclusion of an induced vertex subtype. -/
theorem card_interedges_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (X Y : Finset S) :
    ((G.induce (S : Set V)).interedges X Y).card =
      (G.interedges (X.image Subtype.val) (Y.image Subtype.val)).card := by
  apply Finset.card_bij (fun e _ ↦ ((e.1 : V), (e.2 : V)))
  · intro e he
    obtain ⟨hx, hy, hxy⟩ := ((G.induce (S : Set V)).mem_interedges_iff).mp he
    exact G.mem_interedges_iff.mpr
      ⟨Finset.mem_image.mpr ⟨e.1, hx, rfl⟩,
        Finset.mem_image.mpr ⟨e.2, hy, rfl⟩, hxy⟩
  · intro e _ f _ hef
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hef))
      (Subtype.ext (congrArg Prod.snd hef))
  · rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, huv⟩ := G.mem_interedges_iff.mp he
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    exact ⟨(u', v'), (G.induce (S : Set V)).mem_interedges_iff.mpr ⟨hu', hv', huv⟩, rfl⟩

/-- A complement in the induced subtype maps to the corresponding block
complement in the ambient vertex type. -/
theorem image_subtype_sdiff (S : Finset V) (X : Finset S) :
    ((Finset.univ : Finset S) \ X).image Subtype.val = S \ X.image Subtype.val := by
  ext v
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u.property, ?_⟩
    rintro ⟨w, hw, hwu⟩
    have heq : w = u := Subtype.ext hwu
    exact hu (heq ▸ hw)
  · rintro ⟨hv, hn⟩
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    intro hX
    exact hn ⟨⟨v, hv⟩, hX, rfl⟩

/-- The expansion assertion holds literally on the actual induced graph, not
just as an ambient-set notation. -/
theorem Expands.induce {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℝ} {S : Finset V} (h : Expands G k S) :
    Expands (G.induce (S : Set V)) k Finset.univ := by
  intro X _ hsmall
  have hXS : X.image Subtype.val ⊆ S := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    exact u.property
  have hcard : (X.image Subtype.val).card = X.card :=
    Finset.card_image_of_injective X Subtype.val_injective
  have hU : (Finset.univ : Finset (S : Set V)).card = S.card := by
    rw [Finset.card_univ]
    exact Fintype.card_coe S
  have hsmall' : 2 * (X.image Subtype.val).card ≤ S.card := by
    simpa only [hcard, hU] using hsmall
  have hcut := h (X.image Subtype.val) hXS hsmall'
  rw [hcard] at hcut
  rw [card_interedges_induce, image_subtype_sdiff]
  convert hcut using 1
  congr 2


variable [Fintype V]

/-- Standard edge-finset interface for the finite induced edge set. -/
theorem insideEdges_eq_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    insideEdges G S = G.edgeFinset.filter (fun e ↦ e.toFinset ⊆ S) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_filter, mem_insideEdges, SimpleGraph.mem_edgeFinset,
      Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    tauto

@[simp]
theorem insideEdges_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    insideEdges G Finset.univ = G.edgeFinset := by
  simp [insideEdges_eq_filter]

/-- The inside-edge count is the edge count on the actual induced subtype. -/
theorem card_insideEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    (insideEdges G S).card = (G.induce (S : Set V)).edgeFinset.card := by
  rw [insideEdges_eq_filter, SimpleGraph.card_filter_edgeFinset_toFinset_subset]

/-- Whole finite graph version with exact edge-partition identities. -/
theorem exists_expanding_partition_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      (∀ B ∈ P.parts, Expands G k B) ∧
      ((removedEdges G P).card : ℝ) ≤
        k * (Fintype.card V * Nat.log 2 (Fintype.card V) : ℕ) ∧
      removedEdges G P ∪ P.parts.biUnion (insideEdges G) = G.edgeFinset ∧
      Disjoint (removedEdges G P) (P.parts.biUnion (insideEdges G)) ∧
      (P.parts : Set (Finset V)).PairwiseDisjoint (insideEdges G) := by
  obtain ⟨P, hP, hcost⟩ := exists_expanding_partition G k hk Finset.univ
  refine ⟨P, hP, ?_, ?_, disjoint_removedEdges_blocks G P, pairwiseDisjoint_insideEdges G P⟩
  · simpa only [Finset.card_univ] using hcost
  · simpa only [insideEdges_univ] using removedEdges_union_blocks G P

end Finite


end SparseCutPartition21
