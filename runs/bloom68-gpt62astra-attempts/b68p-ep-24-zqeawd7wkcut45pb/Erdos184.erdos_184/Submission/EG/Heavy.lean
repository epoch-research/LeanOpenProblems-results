import Submission.EG.HeavyExpansion

/-! # Uniform heavy-block geometry, independent of interblock routing

`uniform_geometry` fixes one absolute cutoff. At every larger order the
blocks `D = blocks E C (threshold S.card)` and the crossing edges
`F = interblock E C (threshold S.card)` are fixed **before** `U` is chosen.
`Geometry.after` takes only the spent subset and the remaining expansion in
each original core. `Remaining.single_expands` is at the block's own order.

`Geometry.combine` is optional accounting glue: given a bound on single
cores and a partition of exactly `F ∪ U`, it adds the block partitions at
cost `c * S.card`. This module neither assumes nor constructs the routing.
-/

namespace EG.Heavy
open Cores

/-- The residual ledger, for the literal graph `E \ (F ∪ U)`. All surviving
edges in a block (including light intrablock pairs) are in its induced part. -/
structure Remaining (n : ℕ) (E F U : Edges) (D : Finset VSet) : Prop where
  disjoint_used : Disjoint F U
  disjoint_parts : (D : Set VSet).PairwiseDisjoint (inside (E \ (F ∪ U)))
  parts : D.val.bind (fun B => (inside (E \ (F ∪ U)) B).val) = (E \ (F ∪ U)).val
  edges : F.val + U.val + D.val.bind (fun B => (inside (E \ (F ∪ U)) B).val) = E.val
  on_block : ∀ B ∈ D, On B (inside (E \ (F ∪ U)) B)
  expands : ∀ B ∈ D, Expands (inside (E \ (F ∪ U)) B) B (blockRate n)
  sufficient : ∀ B ∈ D, (B.card : ℝ)^(94/100 : ℝ) ≤ blockRate n

/-- No paid edge is counted in any block part, whether paid as an interblock
edge or as internal supply. -/
theorem paid_disjoint_part (E F U : Edges) (B : VSet) :
    Disjoint (F ∪ U) (inside (E \ (F ∪ U)) B) := by
  classical exact Finset.disjoint_sdiff.mono_right (Finset.filter_subset ..)

theorem Remaining.single_expands {n E F U D} (r : Remaining n E F U D) {B} (hb : B ∈ D) :
    Expands (inside (E \ (F ∪ U)) B) B ((B.card : ℝ)^(94/100 : ℝ)) :=
  expands_mono (r.expands B hb) (r.sufficient B hb)

/-- Exact ledger in the form used when routing pays for `F ∪ U` as one graph. -/
theorem Remaining.paid_partition {n E F U D} (r : Remaining n E F U D) :
    (F ∪ U).val + D.val.bind (fun B => (inside (E \ (F ∪ U)) B).val) = E.val := by
  have eq : F.val + U.val = (F ∪ U).val := congrArg Finset.val (Finset.disjUnion_eq_union _ _ r.disjoint_used)
  simpa only [eq] using r.edges

/-- Outputs for the preparation step and the post-routing continuation. -/
structure Geometry (S : VSet) (E : Edges) (C D : Finset VSet) (F : Edges) : Prop where
  support_eq : support D = S
  disjoint_blocks : (D : Set VSet).PairwiseDisjoint id
  two_le : ∀ B ∈ D, 2 ≤ B.card
  vertices : D.val.bind Finset.val = S.val
  orders : ∑ B ∈ D, B.card = S.card
  core_count : (C.card : ℝ) ≤ (S.card : ℝ)^(2/1000 : ℝ)
  sub : F ⊆ E
  on_F : On S F
  free : Disjoint F (interiors E C)
  budget : (F.card : ℝ) ≤ (C.card : ℝ)^2 * threshold S.card
  scale : (C.card : ℝ)^2 * threshold S.card ≤ (S.card : ℝ)^(1964/1000 : ℝ)
  after : ∀ U ⊆ interiors E C, (∀ B ∈ C, Expands (inside E B \ U) B (coreRate S.card / 2)) →
    Remaining S.card E F U D

theorem Geometry.card_F {S E C D F} (a : Geometry S E C D F) : (F.card : ℝ) ≤ (S.card : ℝ)^(1964/1000 : ℝ) :=
  a.budget.trans a.scale

theorem Geometry.no_internal {S E C D F} (a : Geometry S E C D F) {B} (hb : B ∈ C)
    {x y : ℕ} (hx : x ∈ B) (hy : y ∈ B) : s(x,y) ∉ F := fun he =>
  Finset.disjoint_left.mp a.free he (mem_interiors.mpr ⟨B, hb, mem_inside_mk.mpr ⟨a.sub he, hx, hy⟩⟩)

/-- The only large-order condition concerns the gap `.958 - .94`. -/
theorem geometry_of_rate {S E C} (hn : 1 ≤ S.card) (hr : (S.card : ℝ)^(94/100 : ℝ) ≤ blockRate S.card)
    (hg : On S E) (hc : Family S E (coreRate S.card) C) (hs : support C = S) :
    Geometry S E C (blocks E C (threshold S.card)) (interblock E C (threshold S.card)) where
  support_eq := support_blocks.trans hs
  disjoint_blocks := blocks_disjoint hc
  two_le _ := two_le_block hc
  vertices := vertex_partition hc hs
  orders := total_orders hc hs
  core_count := count_scale hc
  sub := interblock_subset
  on_F _ _ he := hg (interblock_subset he)
  free := interblock_disjoint
  budget := interblock_bound hg hc hs (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  scale := budget_scale (count_scale hc)
  after U hu he := {
    disjoint_used := interblock_disjoint.mono_right hu
    disjoint_parts := residual_edges_disjoint hc _
    parts := residual_partition hc
    edges := edge_partition hc hu
    on_block := fun B _ => on_residual_block hg B
    expands := fun _ hb => residual_expands hn hc hu he hb
    sufficient := fun _ hb => (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Finset.card_le_card (block_subset hc hb))) (by norm_num)).trans hr
  }

/-- Main theorem in the hypotheses of `UnionBound`, for all sufficiently
large graph orders. The same `F` and the same blocks work for every `U`. -/
theorem uniform_geometry : ∃ N : ℕ, ∀ (S : VSet) (E : Edges) (C : Finset VSet), N ≤ S.card →
    On S E → Family S E ((S.card : ℝ)^(998/1000 : ℝ)) C → support C = S →
    Geometry S E C (blocks E C (threshold S.card)) (interblock E C (threshold S.card)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp eventually_rate
  exact ⟨N, fun S _ _ hn => geometry_of_rate (hN S.card hn).1 (hN S.card hn).2⟩

private theorem gather (J : VSet → Edges) (fee : VSet → ℝ) (D : Finset VSet)
    (cov : ∀ B ∈ D, Cover (J B) (fee B)) :
    ∃ P : Multiset Edges, (∀ A ∈ P, Atom A) ∧ P.bind Finset.val = D.val.bind (fun B => (J B).val) ∧
      (P.card : ℝ) ≤ ∑ B ∈ D, fee B := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | @insert B D hn ih =>
    obtain ⟨P, hP, heP, hcP⟩ := cov B (Finset.mem_insert_self ..)
    obtain ⟨Q, hQ, heQ, hcQ⟩ := ih (fun _ hb => cov _ (Finset.mem_insert_of_mem hb))
    refine ⟨P+Q, fun A ha => (Multiset.mem_add.mp ha).elim (hP A) (hQ A), ?_, ?_⟩
    · simp [Multiset.add_bind, heP, heQ, Finset.insert_val_of_notMem hn]
    · simpa [Finset.sum_insert hn] using add_le_add hcP hcQ

/-- Conditional assembly only. In particular, `paid` must cover *exactly*
`F ∪ U`; no inter-core supply or partition of all of `E` is required. -/
theorem Geometry.combine {S E C D F} (a : Geometry S E C D F) {U : Edges} {b c : ℝ}
    (hU : U ⊆ interiors E C) (he : ∀ B ∈ C, Expands (inside E B \ U) B (coreRate S.card / 2))
    (paid : Cover (F ∪ U) b) (single : SingleBound c) : Cover E (b + c * S.card) := by
  have r := a.after U hU he
  obtain ⟨P, hP, heP, hcP⟩ := gather _ (fun B => c * B.card) D (fun B hb =>
    single B _ (r.on_block B hb) (r.single_expands hb))
  obtain ⟨Q, hQ, heQ, hcQ⟩ := paid
  refine ⟨Q+P, fun A ha => (Multiset.mem_add.mp ha).elim (hQ A) (hP A), ?_, ?_⟩
  · rw [Multiset.add_bind, heQ, heP]; exact r.paid_partition
  · rw [← Finset.mul_sum, ← Nat.cast_sum, a.orders] at hcP
    simpa using add_le_add hcQ hcP

end EG.Heavy
