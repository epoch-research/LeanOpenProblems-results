import FormalConjecturesUtil

/-!
# Partition into clusters with strong internal edge-cut expansion

`exists_clusterPartition_on` works on any finite vertex set `U` in a finite graph;
`exists_clusterPartition` specializes it to the whole graph. The partition is a
mathlib `Finpartition`, so its parts are nonempty, pairwise disjoint, and cover `U`.
The exceptional edges form an actual finset of *unordered* edges of the ambient graph.
-/

namespace Erdos184Aux

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each small shore of `C` sends at least `K` edges per vertex to the rest of `C`.
`interedges` orients the pairs from `S` to `C \ S`; these shores are disjoint, so
it counts each crossing edge exactly once. -/
def HasCutExpansion (K : ℕ) (C : Finset V) : Prop :=
  ∀ S ⊆ C, S.card ≤ C.card / 2 → K * S.card ≤ (G.interedges S (C \ S)).card

/-- Unordered edges between two shores, in the ambient labeling. -/
def cutEdgeFinset (S T : Finset V) : Finset (Sym2 V) :=
  (G.interedges S T).image Sym2.mk.uncurry

/-- On disjoint shores the usual ordered cut count equals the unordered edge count. -/
theorem card_cutEdgeFinset {S T : Finset V} (h : Disjoint S T) :
    (cutEdgeFinset G S T).card = (G.interedges S T).card := by
  apply Finset.card_image_of_injOn
  rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (Finset.disjoint_left.mp h (G.mk_mem_interedges_iff.mp hxy).1
      (G.mk_mem_interedges_iff.mp huv).2.1)

variable [Fintype V]

/-- Graph edges in `U` which are not internal to any part of `P`. -/
def clusterCrossEdges {U : Finset V} (P : Finpartition U) : Finset (Sym2 V) :=
  (G.edgeFinset ∩ U.sym2) \ P.parts.biUnion Finset.sym2

theorem mk_mem_clusterCrossEdges {U : Finset V} {P : Finpartition U} {x y : V} :
    s(x, y) ∈ clusterCrossEdges G P ↔
      G.Adj x y ∧ x ∈ U ∧ y ∈ U ∧ ¬ ∃ C ∈ P.parts, x ∈ C ∧ y ∈ C := by
  simp only [clusterCrossEdges, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, Finset.mem_biUnion, Finset.mk_mem_sym2_iff, and_assoc]

/-- In terms of the canonical part of each vertex, an edge is exceptional exactly
when its endpoints lie in `U` and have different parts. -/
theorem mk_mem_clusterCrossEdges_iff_part_ne {U : Finset V} {P : Finpartition U} {x y : V} :
    s(x, y) ∈ clusterCrossEdges G P ↔
      G.Adj x y ∧ x ∈ U ∧ y ∈ U ∧ P.part x ≠ P.part y := by
  rw [mk_mem_clusterCrossEdges]
  refine and_congr_right fun _ ↦ and_congr_right fun hx ↦ and_congr_right fun hy ↦ not_congr ?_
  constructor
  · rintro ⟨C, hC, hxC, hyC⟩
    rw [P.part_eq_of_mem hC hxC, P.part_eq_of_mem hC hyC]
  · intro heq
    exact ⟨P.part x, P.part_mem.mpr hx, P.mem_part_self.mpr hx, heq ▸ P.mem_part_self.mpr hy⟩

/-- Join the two partitions below a vertex split without changing their parts. -/
private def joinPartitions {S T U : Finset V} (P : Finpartition S) (Q : Finpartition T)
    (hd : Disjoint S T) (hu : S ∪ T = U) : Finpartition U where
  parts := P.parts ∪ Q.parts
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨P.disjoint, Q.disjoint, fun _ hp _ hq _ ↦ hd.mono (P.le hp) (Q.le hq)⟩
  sup_parts := by rw [Finset.sup_union, P.sup_parts, Q.sup_parts]; exact hu
  bot_notMem := by simpa only [Finset.mem_union, not_or] using And.intro P.bot_notMem Q.bot_notMem

/-- Every crossing edge after joining is either an old crossing edge on one shore,
or one edge of the cut. -/
private theorem crossEdges_join_le {S T U : Finset V} (P : Finpartition S) (Q : Finpartition T)
    (hd : Disjoint S T) (hu : S ∪ T = U) :
    (clusterCrossEdges G (joinPartitions P Q hd hu)).card ≤
      (clusterCrossEdges G P).card + (clusterCrossEdges G Q).card + (G.interedges S T).card := by
  have hsub : clusterCrossEdges G (joinPartitions P Q hd hu) ⊆
      (clusterCrossEdges G P ∪ clusterCrossEdges G Q) ∪ cutEdgeFinset G S T := by
    intro e
    induction e using Sym2.ind with | h x y =>
      intro he
      obtain ⟨hxy, hx, hy, hn⟩ := (mk_mem_clusterCrossEdges G).mp he
      have hnP : ¬ ∃ C ∈ P.parts, x ∈ C ∧ y ∈ C :=
        fun ⟨C, hC, h⟩ ↦ hn ⟨C, Finset.mem_union_left _ hC, h⟩
      have hnQ : ¬ ∃ C ∈ Q.parts, x ∈ C ∧ y ∈ C :=
        fun ⟨C, hC, h⟩ ↦ hn ⟨C, Finset.mem_union_right _ hC, h⟩
      rw [← hu, Finset.mem_union] at hx hy
      simp only [Finset.mem_union]
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact Or.inl (Or.inl ((mk_mem_clusterCrossEdges G).mpr ⟨hxy, hx, hy, hnP⟩))
      · exact Or.inr (Finset.mem_image.mpr
          ⟨(x, y), G.mk_mem_interedges_iff.mpr ⟨hx, hy, hxy⟩, rfl⟩)
      · exact Or.inr (Finset.mem_image.mpr
          ⟨(y, x), G.mk_mem_interedges_iff.mpr ⟨hy, hx, hxy.symm⟩, Sym2.eq_swap⟩)
      · exact Or.inl (Or.inr ((mk_mem_clusterCrossEdges G).mpr ⟨hxy, hx, hy, hnQ⟩))
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (card_cutEdgeFinset G hd).le)

/-- Paying `K * a` for a cut with smaller shore of size `a` fits within the
drop in the potential `n ↦ K * n * ⌊log₂ n⌋`. -/
private theorem split_charge_le (K a b n : ℕ) (ha : 0 < a) (hs : a ≤ n / 2) (hn : a + b = n) :
    K * a * Nat.log 2 a + K * b * Nat.log 2 b + K * a ≤ K * n * Nat.log 2 n := by
  have halog : Nat.log 2 a + 1 ≤ Nat.log 2 n := by
    rw [← Nat.log_mul_base Nat.one_lt_two ha.ne']
    exact Nat.log_mono_right (by omega)
  have hblog : Nat.log 2 b ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
  calc
    _ = K * a * (Nat.log 2 a + 1) + K * b * Nat.log 2 b := by ring
    _ ≤ K * a * Nat.log 2 n + K * b * Nat.log 2 n :=
      Nat.add_le_add (Nat.mul_le_mul_left _ halog) (Nat.mul_le_mul_left _ hblog)
    _ = _ := by rw [← hn]; ring

/-- Partition a vertex finset `U` into internally expanding clusters, losing at most
`K * U.card * Nat.log 2 U.card` edges of the graph induced on `U`. No assumption
on the size of `U` or on `K` is needed. -/
theorem exists_clusterPartition_on (K : ℕ) (U : Finset V) :
    ∃ P : Finpartition U,
      (∀ C ∈ P.parts, HasCutExpansion G K C) ∧
      (clusterCrossEdges G P).card ≤ K * U.card * Nat.log 2 U.card := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hU : U = ∅
    · subst U
      exact ⟨Finpartition.empty _, by simp, by simp [clusterCrossEdges]⟩
    by_cases hgood : HasCutExpansion G K U
    · refine ⟨Finpartition.indiscrete hU, ?_, ?_⟩
      · simpa only [Finpartition.indiscrete_parts, Finset.mem_singleton, forall_eq] using hgood
      · have hzero : clusterCrossEdges G (Finpartition.indiscrete hU) = ∅ := by
          simp [clusterCrossEdges, Finset.sdiff_eq_empty_iff_subset]
        simp [hzero]
    · unfold HasCutExpansion at hgood
      push Not at hgood
      obtain ⟨S, hSU, hsmall, hcut⟩ := hgood
      have hS : 0 < S.card := by
        by_contra! h
        have : S.card = 0 := by omega
        simp [this] at hcut
      let T := U \ S
      have hd : Disjoint S T := Finset.disjoint_sdiff
      have hu : S ∪ T = U := Finset.union_sdiff_of_subset hSU
      have hslt : S.card < U.card := by omega
      obtain ⟨P, hP, hp⟩ := ih S (Finset.ssubset_iff_subset_ne.mpr
        ⟨hSU, fun he ↦ hslt.ne (congrArg Finset.card he)⟩)
      obtain ⟨Q, hQ, hq⟩ := ih T (Finset.sdiff_ssubset hSU (Finset.card_pos.mp hS))
      refine ⟨joinPartitions P Q hd hu, ?_, ?_⟩
      · exact fun C hC ↦ (Finset.mem_union.mp hC).elim (hP C) (hQ C)
      · have hn : S.card + T.card = U.card := by
          rw [Nat.add_comm]; exact Finset.card_sdiff_add_card_eq_card hSU
        exact (crossEdges_join_le G P Q hd hu).trans
          ((Nat.add_le_add (Nat.add_le_add hp hq) hcut.le).trans
            (split_charge_le K _ _ _ hS hsmall hn))

/-- Every finite graph has a partition into strongly cut-expanding clusters, with
at most `K * |V| * ⌊log₂ |V|⌋` unordered graph edges between distinct clusters. -/
theorem exists_clusterPartition (K : ℕ) :
    ∃ P : Finpartition (Finset.univ : Finset V),
      (∀ C ∈ P.parts, HasCutExpansion G K C) ∧
      (clusterCrossEdges G P).card ≤ K * Fintype.card V * Nat.log 2 (Fintype.card V) := by
  simpa only [Finset.card_univ] using exists_clusterPartition_on G K (Finset.univ : Finset V)

open Filter in
/-- The logarithmic budget is bounded by `K * m ^ (1 + ε)` eventually in `m`,
with a threshold independent of `K`. -/
theorem eventually_clusterBudget_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℕ,
      ((K * m * Nat.log 2 m : ℕ) : ℝ) ≤ (K : ℝ) * (m : ℝ) ^ (1 + ε) := by
  have h₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((isLittleO_log_rpow_atTop hε).bound h₂)
  filter_upwards [h] with m hm K
  have hpow : 0 ≤ (m : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlog : (Nat.log 2 m : ℝ) ≤ (m : ℝ) ^ ε := by
    refine (Real.natLog_le_logb m 2).trans ?_
    apply (div_le_iff₀ h₂).mpr
    calc
      Real.log (m : ℝ) ≤ ‖Real.log (m : ℝ)‖ := le_abs_self _
      _ ≤ Real.log 2 * (m : ℝ) ^ ε := by simpa only [Real.norm_of_nonneg hpow] using hm
      _ = _ := mul_comm _ _
  rw [Real.rpow_one_add' (Nat.cast_nonneg _) (by linarith), ← mul_assoc, Nat.cast_mul, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

universe u

/-- Power-bound form on an arbitrary vertex finset. For instance `ε = 1/50` gives
exponent `1.02`. The size threshold is uniform over graphs, vertex sets and `K`. -/
theorem exists_clusterPartition_rpow_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (K : ℕ) (U : Finset W), M ≤ U.card →
        ∃ P : Finpartition U, (∀ C ∈ P.parts, HasCutExpansion H K C) ∧
          ((clusterCrossEdges H P).card : ℝ) ≤ (K : ℝ) * (U.card : ℝ) ^ (1 + ε) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (eventually_clusterBudget_le_rpow hε)
  refine ⟨M, ?_⟩
  intro W _ _ H _ K U hU
  obtain ⟨P, hP, h⟩ := exists_clusterPartition_on H K U
  exact ⟨P, hP, (Nat.cast_le.mpr h).trans (hM _ hU K)⟩

end Erdos184Aux
