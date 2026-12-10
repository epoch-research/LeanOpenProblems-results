import Submission.FarConfig18
import Submission.OwnedBankScales
import Submission.TokenStore
import Submission.ComparableAbsorption30.Budget

/-!
# Fresh finite candidate lists for the actual far-insertion driver

All charges in this file use the complete created history `H`, including tokens
already emitted. Source membership and exact internal labels are intrinsic to
`Config`. Only source heads need large initial banks. Physical vertices may play
different terminal/internal roles in different configurations.

The hypotheses in `Bounds` are numerical source/bank certificates, not a final
decomposition or a candidate-existence oracle. `exists_candidates` constructs
exact-size finite lists using the generic Budget and FreshPath APIs. The fixed
double-exponential scales are never unfolded.
-/

namespace FarInsertion18

open SimpleGraph

variable {V I : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Certificates discharged by the source-pairing and owned-bank adapters.
The two counts range over ALL original source IDs. The last field asks for a
large bank only at a head of a relevant source, not at every ambient vertex. -/
structure Bounds (D : SourceData G I) (rank : V → ℕ) : Prop where
  left_far : ∀ i ∈ D.sourceIds, rank (D.center i) + 6 ≤ rank (D.left i)
  right_far : ∀ i ∈ D.sourceIds, rank (D.center i) + 6 ≤ rank (D.right i)
  source_label_count : ∀ (j : ℕ) (v : V),
    (D.sourceIds.filter (fun i => rank (D.center i) ≤ j ∧ v ∈ D.sourceLabels i)).card ≤
      2 * OwnedBankScales.D j ^ 2
  source_head_count : ∀ v : V,
    (D.sourceIds.filter (fun i => v = D.left i ∨ v = D.right i)).card ≤
      if 6 ≤ rank v then 2 * OwnedBankScales.D (rank v - 6) ^ 2 else 0
  prior_bank : ∀ v : V, (D.prior ∩ D.bank v).card ≤ 12 * OwnedBankScales.t (rank v) ^ 2
  head_bank_size : ∀ i ∈ D.sourceIds, ∀ v : V,
    (v = D.left i ∨ v = D.right i) → 8 * OwnedBankScales.R (rank v) ≤ (D.N v).card

/-- The immutable used mask: fixed prior consumption and ALL created resources. -/
noncomputable def used (D : SourceData G I) (H : Finset (Config D)) : Finset (Sym2 V) :=
  D.prior ∪ H.biUnion Config.resources

@[simp] theorem used_empty (D : SourceData G I) : used D ∅ = D.prior := by
  simp only [used, Finset.biUnion_empty, Finset.union_empty]

theorem prior_subset_used (D : SourceData G I) (H : Finset (Config D)) :
    D.prior ⊆ used D H := Finset.subset_union_left

theorem history_subset_used (D : SourceData G I) (H : Finset (Config D)) :
    H.biUnion Config.resources ⊆ used D H := Finset.subset_union_right

/-- Every configuration has an original source, without a separate coverage
hypothesis on the history. No finiteness assumption on the type `I` is needed. -/
theorem history_source_subset [DecidableEq I] (D : SourceData G I)
    (H : Finset (Config D)) : H.image Config.source ⊆ D.sourceIds := by
  intro i hi
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hi
  exact q.source_mem

/-- Generic Budget charges a physical bank exactly by its source-head class.
In particular, a vertex occurring only as a terminal or a center is not charged.
Injection is on all of `H`, and no resource-disjointness assumption is needed. -/
theorem used_bank_card_le_headcount [DecidableEq I] (D : SourceData G I)
    (H : Finset (Config D)) (hinj : Set.InjOn Config.source (H : Set (Config D))) (v : V) :
    (used D H ∩ D.bank v).card ≤ (D.prior ∩ D.bank v).card +
      (D.sourceIds.filter (fun i => v = D.left i ∨ v = D.right i)).card := by
  exact ComparableAbsorption30.used_bank_card_le_source_count H Config.source D.sourceIds
    Config.resources (D.bank v) D.prior (fun i => v = D.left i ∨ v = D.right i)
    hinj (history_source_subset D H) (fun q _ => (q.resources_inter_bank_card v).le)

/-- The actual full-history label count inherits the rank-restricted source
count. Labels need not be proper or disjoint; their exact values are intrinsic. -/
theorem label_count_le_rank_sources [DecidableEq I] (D : SourceData G I)
    (rank : V → ℕ) (H : Finset (Config D))
    (hinj : Set.InjOn Config.source (H : Set (Config D))) {j : ℕ}
    (hrank : ∀ q ∈ H, rank (D.center q.source) ≤ j) (v : V) :
    (H.filter (fun q => v ∈ q.labels)).card ≤
      (D.sourceIds.filter (fun i => rank (D.center i) ≤ j ∧ v ∈ D.sourceLabels i)).card := by
  have hcoverage : H.image Config.source ⊆
      D.sourceIds.filter (fun i => rank (D.center i) ≤ j) := by
    intro i hi
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_filter.mpr ⟨q.source_mem, hrank q hq⟩
  have h := ComparableAbsorption30.label_count_le_source_count H Config.source
    (D.sourceIds.filter (fun i => rank (D.center i) ≤ j)) Config.labels D.sourceLabels
    hinj hcoverage (fun q _ => by rw [q.labels_eq]) v
  simpa only [Finset.filter_filter] using h

namespace Bounds

variable {D : SourceData G I} {rank : V → ℕ} (hD : Bounds D rank)

include hD

/-- Prior use plus the whole head class fits in one reserve scale. Even at low
ranks this holds, because the original head class is empty there. This imposes
no initial bank-size condition on vertices that are not source heads. -/
theorem used_bank_card_le_R [DecidableEq I] (H : Finset (Config D))
    (hinj : Set.InjOn Config.source (H : Set (Config D))) (v : V) :
    (used D H ∩ D.bank v).card ≤ OwnedBankScales.R (rank v) := by
  have hused := used_bank_card_le_headcount D H hinj v
  have hprior := hD.prior_bank v
  have hhead := hD.source_head_count v
  by_cases hv : 6 ≤ rank v
  · rw [if_pos hv] at hhead
    exact hused.trans ((Nat.add_le_add hprior hhead).trans
      (OwnedBankScales.total_bank_use_le_R hv))
  · rw [if_neg hv] at hhead
    have hreserve := OwnedBankScales.comparable_twice_use_le_R (rank v)
    omega

/-- The all-created, possibly nonproper label frequency used by the far driver. -/
theorem created_label_count_le [DecidableEq I] (H : Finset (Config D))
    (hinj : Set.InjOn Config.source (H : Set (Config D))) {j : ℕ}
    (hrank : ∀ q ∈ H, rank (D.center q.source) ≤ j) (v : V) :
    (H.filter (fun q => v ∈ q.labels)).card ≤ 2 * OwnedBankScales.D j ^ 2 :=
  (label_count_le_rank_sources D rank H hinj hrank v).trans (hD.source_label_count j v)

/-- Natural-scale arithmetic provides enough room for the exact requested
list, the complete bank budget, and all three forbidden source labels. -/
theorem head_list_margin {i : I} (hi : i ∈ D.sourceIds) {v : V}
    (hv : v = D.left i ∨ v = D.right i) :
    2048 * OwnedBankScales.D (rank (D.center i)) ^ 2 + OwnedBankScales.R (rank v) + 3 ≤
      (D.N v).card := by
  have hfar : rank (D.center i) + 6 ≤ rank v := by
    rcases hv with rfl | rfl
    · exact hD.left_far i hi
    · exact hD.right_far i hi
  have hmargin := OwnedBankScales.far_list_margin hfar
  have hbank := hD.head_bank_size i hi v hv
  omega

/-- Exact finite fresh selection at either relevant head, using budget `R`.
The forbidden set is the full three-vertex source label set. -/
theorem exists_head_candidates [DecidableEq I] (H : Finset (Config D))
    (hinj : Set.InjOn Config.source (H : Set (Config D))) {i : I} (hi : i ∈ D.sourceIds)
    {v : V} (hv : v = D.left i ∨ v = D.right i) :
    ∃ A ⊆ D.N v, A.card = 2048 * OwnedBankScales.D (rank (D.center i)) ^ 2 ∧
      Disjoint (spokes v A) (used D H) ∧ Disjoint A (D.sourceLabels i) := by
  exact ComparableAbsorption30.exists_freshNeighbor_subset_of_card_le_three
    (budget := OwnedBankScales.R (rank v))
    (hD.used_bank_card_le_R H hinj v) (D.sourceLabels_card hi).le
    (hD.head_list_margin hi hv)

end Bounds

/-- Two exact-size fresh lists of actual vertices. They need not be disjoint
from one another or from any old terminal/internal label sets. -/
structure CandidateLists (D : SourceData G I) (rank : V → ℕ)
    (H : Finset (Config D)) (i : I) where
  A : Finset V
  B : Finset V
  source_mem : i ∈ D.sourceIds
  A_subset : A ⊆ D.N (D.left i)
  B_subset : B ⊆ D.N (D.right i)
  A_card : A.card = 2048 * OwnedBankScales.D (rank (D.center i)) ^ 2
  B_card : B.card = 2048 * OwnedBankScales.D (rank (D.center i)) ^ 2
  A_fresh : Disjoint (spokes (D.left i) A) (used D H)
  B_fresh : Disjoint (spokes (D.right i) B) (used D H)
  A_avoid : Disjoint A (D.sourceLabels i)
  B_avoid : Disjoint B (D.sourceLabels i)

/-- Construct both finite lists from the actual bank counts. Neither source
freshness nor a rank bound on the old history is needed for this selection. -/
theorem exists_candidates [DecidableEq I] {D : SourceData G I} {rank : V → ℕ}
    (hD : Bounds D rank) (H : Finset (Config D))
    (hinj : Set.InjOn Config.source (H : Set (Config D))) {i : I} (hi : i ∈ D.sourceIds) :
    Nonempty (CandidateLists D rank H i) := by
  obtain ⟨A, hA, hcA, hfA, haA⟩ := hD.exists_head_candidates H hinj hi (Or.inl rfl)
  obtain ⟨B, hB, hcB, hfB, haB⟩ := hD.exists_head_candidates H hinj hi (Or.inr rfl)
  exact ⟨⟨A, B, hi, hA, hB, hcA, hcB, hfA, hfB, haA, haB⟩⟩

namespace CandidateLists

variable {D : SourceData G I} {rank : V → ℕ} {H : Finset (Config D)} {i : I}
  (L : CandidateLists D rank H i)

/-- Every pair of distinct candidates gives an intrinsically valid graph-facing
configuration via FarConfig18's constructor; no graph-online oracle is used. -/
noncomputable def toConfig {a b : V} (ha : a ∈ L.A) (hb : b ∈ L.B) (hab : a ≠ b) : Config D :=
  Config.ofFreshLists D L.source_mem L.A_subset L.B_subset (prior_subset_used D H)
    L.A_fresh L.B_fresh L.A_avoid L.B_avoid ha hb hab

@[simp] theorem toConfig_source {a b : V} (ha : a ∈ L.A) (hb : b ∈ L.B) (hab : a ≠ b) :
    (L.toConfig ha hb hab).source = i := rfl

@[simp] theorem toConfig_first {a b : V} (ha : a ∈ L.A) (hb : b ∈ L.B) (hab : a ≠ b) :
    (L.toConfig ha hb hab).first = a := rfl

@[simp] theorem toConfig_last {a b : V} (ha : a ∈ L.A) (hb : b ∈ L.B) (hab : a ≠ b) :
    (L.toConfig ha hb hab).last = b := rfl

@[simp] theorem toConfig_key {a b : V} (ha : a ∈ L.A) (hb : b ∈ L.B) (hab : a ≠ b) :
    (L.toConfig ha hb hab).key = s(a, b) := rfl

@[simp] theorem toConfig_labels {a b : V} (ha : a ∈ L.A) (hb : b ∈ L.B) (hab : a ≠ b) :
    (L.toConfig ha hb hab).labels = D.sourceLabels i := (L.toConfig ha hb hab).labels_eq

/-- A fresh source supplies the new middle edges. Fresh list spokes then make
the entire four-edge footprint avoid both prior and ALL created resources. -/
theorem toConfig_resources_disjoint_used [DecidableEq I]
    (hfresh : i ∉ H.image Config.source) {a b : V}
    (ha : a ∈ L.A) (hb : b ∈ L.B) (hab : a ≠ b) :
    Disjoint (L.toConfig ha hb hab).resources (used D H) :=
  (L.toConfig ha hb hab).resources_disjoint_of_lists ha hb L.A_fresh L.B_fresh
    (D.fresh_source_disjoint_used H L.source_mem hfresh)

/-- Direct immutable-history freshness, in the resource shape of TokenStore. -/
theorem toConfig_resources_disjoint_history [DecidableEq I]
    (hfresh : i ∉ H.image Config.source) {a b : V}
    (ha : a ∈ L.A) (hb : b ∈ L.B) (hab : a ≠ b) :
    Disjoint (L.toConfig ha hb hab).resources (H.biUnion Config.resources) :=
  (L.toConfig_resources_disjoint_used hfresh ha hb hab).mono_right (history_subset_used D H)

/-- Existential interface for arbitrary distinct selections from the two lists. -/
theorem exists_config [DecidableEq I] (hfresh : i ∉ H.image Config.source) {a b : V}
    (ha : a ∈ L.A) (hb : b ∈ L.B) (hab : a ≠ b) :
    ∃ q : Config D, q.source = i ∧ q.first = a ∧ q.last = b ∧ q.key = s(a, b) ∧
      q.labels = D.sourceLabels i ∧ Disjoint q.resources (used D H) ∧
      Disjoint q.resources (H.biUnion Config.resources) :=
  ⟨L.toConfig ha hb hab, rfl, rfl, rfl, rfl, L.toConfig_labels ha hb hab,
    L.toConfig_resources_disjoint_used hfresh ha hb hab,
    L.toConfig_resources_disjoint_history hfresh ha hb hab⟩

/-- The lists contain distinct possible terminals even when they overlap. -/
theorem exists_distinct_terminals : ∃ a ∈ L.A, ∃ b ∈ L.B, a ≠ b := by
  have hpos : 0 < OwnedBankScales.D (rank (D.center i)) ^ 2 :=
    pow_pos (OwnedBankScales.D_pos _) _
  apply ComparableAbsorption30.exists_distinct_terminals
  · apply Finset.card_pos.mp
    rw [L.A_card]
    omega
  · rw [L.B_card]
    omega

end CandidateLists

/-- A new source has an actual valid configuration fresh for the whole history.
Choosing an auxiliary key not currently stored remains the online engine's job. -/
theorem exists_fresh_config [DecidableEq I] {D : SourceData G I} {rank : V → ℕ}
    (hD : Bounds D rank) (H : Finset (Config D))
    (hinj : Set.InjOn Config.source (H : Set (Config D))) {i : I} (hi : i ∈ D.sourceIds)
    (hfresh : i ∉ H.image Config.source) :
    ∃ q : Config D, q.source = i ∧ q.labels = D.sourceLabels i ∧
      Disjoint q.resources (used D H) ∧ Disjoint q.resources (H.biUnion Config.resources) := by
  obtain ⟨L⟩ := exists_candidates hD H hinj hi
  obtain ⟨a, ha, b, hb, hab⟩ := L.exists_distinct_terminals
  exact ⟨L.toConfig ha hb hab, rfl, L.toConfig_labels ha hb hab,
    L.toConfig_resources_disjoint_used hfresh ha hb hab,
    L.toConfig_resources_disjoint_history hfresh ha hb hab⟩

end FarInsertion18
