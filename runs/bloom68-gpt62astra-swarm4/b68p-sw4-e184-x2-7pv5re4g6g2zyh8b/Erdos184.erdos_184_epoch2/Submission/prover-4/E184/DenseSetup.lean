import Submission.ClientBasin
import Submission.RouterParameters

/-!
# Extraction and cleanup for one dense block

The core and attachment samples are chosen at different times: the first lies in the
input dense set and is the input to robust-core extraction; the second is chosen after
stopping the client layers. Marking a hot vertex excludes it as a terminal, **not** as
a relay. No finite ambient vertex type or locally finite ambient graph is required.

`CoreExtractor G` is exactly the type of `Erdos184.Router.exists_robust_core G`.
Passing the theorem explicitly keeps this interface independent of the path library.
-/

namespace Erdos184.EG

open Erdos184.Router Erdos184.Router.Dyadic Erdos184.Router.Client

variable {V : Type*} [DecidableEq V]

/-- The existing robust-core theorem, specialized only to the ambient graph. -/
abbrev CoreExtractor (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {Z : Finset V} {k : ℕ}, 0 < k → Z.Nonempty →
    (∀ v ∈ Z, 32 * k ≤ (Z.filter (G.Adj v)).card) →
    ∃ P ⊆ Z, P.Nonempty ∧ (∀ v ∈ P, 8 * k < (P.filter (G.Adj v)).card) ∧
      ∀ A B : Finset V, Disjoint A B → A ∪ B = P → 2 * k ≤ A.card → 2 * k ≤ B.card →
        8 * k * k < (G.interedges A B).card

/-- Provenance of the first sample: every original seed client, not just the sampled
vertices, has the full quota of neighbors in `Z₀`. -/
structure SeedSample (G : SimpleGraph V) [DecidableRel G.Adj] (Q Z₀ : Finset V) (t : ℕ) : Prop where
  subset_seed : Z₀ ⊆ Q
  nonempty : Z₀.Nonempty
  small : Z₀.card ≤ coreSample t
  hits : ∀ v ∈ Q, d0 t ≤ degIn G Z₀ v

/-- Data at one good stopping round. The equalities retain the actual layer, rank,
fringe, remainder and cleanup; the core's cut is the cut in the original graph. -/
structure DenseSetup (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (t : ℕ) where
  X : Finset V
  B : Finset V
  R : Finset V
  core : Finset V
  relay : Finset V
  marked : Finset V
  rank : V → ℕ
  i : ℕ
  round : Round t i
  attach : Finset V
  block_card : W.card = t
  X_sub : X ⊆ W
  X_eq : X = layer G W core (a t) i
  B_eq : B = fringe G W X (aout t i)
  R_eq : R = W \ (X ∪ B)
  rank_eq : rank = level G W core (a t) i
  relay_eq : relay = core ∪ attach
  marked_eq : marked = relay ∪ X.filter (fun x => sigma t i < degIn G R x)
  first_le : first t ≤ X.card
  fringe_le : B.card ≤ H * X.card
  marked_le : 100 * marked.card ≤ X.card
  core_nonempty : core.Nonempty
  core_small : core.card ≤ coreSample t
  degree : ∀ v ∈ core, 8 * coreK t < (core.filter (G.Adj v)).card
  cut : ∀ A B : Finset V, Disjoint A B → A ∪ B = core → 2 * coreK t ≤ A.card →
    2 * coreK t ≤ B.card → 8 * coreK t * coreK t < (G.interedges A B).card
  attach_sub : attach ⊆ X
  attach_small : attach.card ≤ attSample t
  attach_hits : ∀ x ∈ X, x ∉ core → Dyadic.gate t i ≤ (earlier G attach rank x).card

variable {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V} {t : ℕ}

/-- First sampling step, including nonemptiness (which cannot be inferred just from
`Z₀ ⊆ Q`). Only one vertex of `Q` is needed to witness that the quota is positive. -/
theorem exists_seedSample (ht : Large t) (Q : Finset V) (hQt : Q.card ≤ t) (hQ : Q.Nonempty)
    (hdeg : ∀ v ∈ Q, δ t ≤ degIn G Q v) : ∃ Z₀, SeedSample G Q Z₀ t := by
  have ha := ht.core_hit
  obtain ⟨Z₀, hZQ, hc, hits⟩ := exists_multitransversal_pow Q Q (fun v => Q.filter (G.Adj v))
    ha.pos ha.twice (hQt.trans ha.cover) (hQt.trans_lt ha.count)
    (fun _ _ => Finset.filter_subset ..) hdeg
  have hhit (v : V) (hv : v ∈ Q) : d0 t ≤ degIn G Z₀ v := by
    simpa only [degIn, Finset.filter_inter, Finset.inter_eq_right.mpr hZQ] using hits v hv
  obtain ⟨v, hv⟩ := hQ
  have hpos : 0 < d0 t := Nat.two_pow_pos _
  exact ⟨Z₀, hZQ, Finset.card_pos.mp ((hpos.trans_le (hhit v hv)).trans_le (degIn_le_card G Z₀ v)),
    hc.trans ht.core_cost, hhit⟩

omit [DecidableEq V] in
private theorem floor_of_degree {P : Finset V} (hP : P.Nonempty)
    (hd : ∀ v ∈ P, 8 * coreK t < (P.filter (G.Adj v)).card) : coreFloor t ≤ P.card := by
  obtain ⟨v, hv⟩ := hP
  have hsize := (hd v hv).trans_le (Finset.card_filter_le ..)
  exact (coreFloor_le t).trans (by omega)

/-- Extract the seed from the first sample, then choose the stopping round and the
second sample. This version also returns the first sample and its provenance in `Q`. -/
theorem exists_denseSetup_sampled (extract : CoreExtractor G) (ht : Large t) (W Q : Finset V)
    (hW : W.card = t) (hQW : Q ⊆ W) (hQ : Q.Nonempty) (hdeg : ∀ v ∈ Q, δ t ≤ degIn G Q v) :
    ∃ d : DenseSetup G W t, ∃ Z₀, SeedSample G Q Z₀ t ∧ d.core ⊆ Z₀ := by
  obtain ⟨Z₀, h₀⟩ := exists_seedSample ht Q ((Finset.card_le_card hQW).trans hW.le) hQ hdeg
  obtain ⟨P, hPZ, hP, hd, hcut⟩ := extract (coreK_pos t) h₀.nonempty
    (fun v hv => ht.core_degree.trans (h₀.hits v (h₀.subset_seed hv)))
  have hPQ := hPZ.trans h₀.subset_seed
  have hsmall := (Finset.card_le_card hPZ).trans h₀.small
  have hbudget := ((Nat.mul_le_mul_right (a t 1) hW.le).trans ht.first_budget).trans
    (Nat.mul_le_mul_left _ (floor_of_degree hP hd))
  obtain ⟨i, stop⟩ := exists_basin G W P (a t) Q hP hPQ hQW
    (fun v hv => ht.first_degree.trans (hdeg v (hPQ hv))) hbudget (hW.le.trans_lt ht.growth)
  have r : Round t i := ⟨ht, stop.one_le, stop.le_max⟩
  have hX := (Finset.card_le_card stop.subset_block).trans hW.le
  obtain ⟨Z, hz⟩ := stop.reserve r.att_hit.pos r.att_hit.twice (fun _ _ hij => a_antitone t hij)
    (hX.trans r.att_hit.cover) (hX.trans_lt r.att_hit.count)
  have hR : (late G W P (a t) i).card ≤ t := (Finset.card_le_card Finset.sdiff_subset).trans hW.le
  exact ⟨{
    X := layer G W P (a t) i, B := nextFringe G W P (a t) i, R := late G W P (a t) i,
    core := P, relay := P ∪ Z, marked := Client.marked G W P (a t) i Z (sigma t i),
    rank := level G W P (a t) i, i := i, round := r, attach := Z,
    block_card := hW, X_sub := stop.subset_block, X_eq := rfl,
    B_eq := by simp only [nextFringe, a_succ r.one_le], R_eq := rfl, rank_eq := rfl,
    relay_eq := rfl, marked_eq := rfl, first_le := stop.large, fringe_le := stop.fringe_small,
    marked_le := ((Nat.mul_le_mul_left 100 (hz.marked_card_le (sigma t i))).trans
      (r.marked_cost hsmall hR)).trans stop.large,
    core_nonempty := hP, core_small := hsmall, degree := hd, cut := hcut,
    attach_sub := hz.subset_layer, attach_small := hz.card_le.trans r.att_cost, attach_hits := hz.hits
  }, Z₀, h₀, hPZ⟩

/-- Main interface: pass `Erdos184.Router.exists_robust_core G` for `extract`. -/
theorem exists_denseSetup (extract : CoreExtractor G) (ht : Large t) (W Q : Finset V)
    (hW : W.card = t) (hQW : Q ⊆ W) (hQ : Q.Nonempty) (hdeg : ∀ v ∈ Q, δ t ≤ degIn G Q v) :
    Nonempty (DenseSetup G W t) := by
  obtain ⟨d, _⟩ := exists_denseSetup_sampled extract ht W Q hW hQW hQ hdeg
  exact ⟨d⟩

namespace DenseSetup

variable (d : DenseSetup G W t)

/-- Admissible endpoints. Relays can still be used internally. -/
abbrev clean := d.X \ d.marked

/-- The routing threshold, deliberately larger than the external degree cap. -/
abbrev s := 100 * sigma t d.i

/-- The vertices sent to global exceptional cleanup at this node. -/
abbrev exceptional := d.B ∪ d.marked

theorem core_floor : coreFloor t ≤ d.core.card := floor_of_degree d.core_nonempty d.degree

theorem core_sub : d.core ⊆ d.relay := d.relay_eq ▸ Finset.subset_union_left

theorem attach_sub_relay : d.attach ⊆ d.relay := d.relay_eq ▸ Finset.subset_union_right

theorem core_sub_X : d.core ⊆ d.X := d.X_eq ▸ seed_subset G W d.core (a t) d.i

theorem relay_sub : d.relay ⊆ d.X := d.relay_eq ▸ Finset.union_subset d.core_sub_X d.attach_sub

theorem relay_sub_marked : d.relay ⊆ d.marked := d.marked_eq ▸ Finset.subset_union_left

theorem marked_sub : d.marked ⊆ d.X :=
  d.marked_eq ▸ Finset.union_subset d.relay_sub (Finset.filter_subset ..)

theorem B_sub : d.B ⊆ W := d.B_eq ▸ fringe_subset G W d.X _

theorem R_sub : d.R ⊆ W := d.R_eq ▸ Finset.sdiff_subset

theorem X_card_le : d.X.card ≤ t := (Finset.card_le_card d.X_sub).trans d.block_card.le

theorem core_card_le : d.core.card ≤ t := (Finset.card_le_card d.core_sub_X).trans d.X_card_le

theorem R_card_le : d.R.card ≤ t := (Finset.card_le_card d.R_sub).trans d.block_card.le

theorem partition : (d.X ∪ d.B) ∪ d.R = W := by
  rw [d.R_eq]
  exact Finset.union_sdiff_of_subset (Finset.union_subset d.X_sub d.B_sub)

theorem disjoint_XB : Disjoint d.X d.B := d.B_eq ▸ disjoint_fringe G W d.X _

theorem disjoint_retired_R : Disjoint (d.X ∪ d.B) d.R := by
  rw [d.R_eq]
  exact Finset.disjoint_left.mpr fun _ hx hr => (Finset.mem_sdiff.mp hr).2 hx

theorem disjoint_XR : Disjoint d.X d.R := d.disjoint_retired_R.mono_left Finset.subset_union_left

theorem disjoint_BR : Disjoint d.B d.R := d.disjoint_retired_R.mono_left Finset.subset_union_right

theorem partition_card : d.X.card + d.B.card + d.R.card = t := by
  rw [← Finset.card_union_of_disjoint d.disjoint_XB,
    ← Finset.card_union_of_disjoint d.disjoint_retired_R, d.partition, d.block_card]

theorem R_card_lt : d.R.card < t := by
  have hpos : 0 < first t := Nat.two_pow_pos _
  have := d.first_le
  have := d.partition_card
  omega

theorem rank_le (x : V) (hx : x ∈ d.X) : d.rank x ≤ d.i := by
  rw [d.rank_eq]
  exact level_le G W d.core (a t) (d.X_eq ▸ hx)

theorem rank_le_J (x : V) (hx : x ∈ d.X) : d.rank x ≤ J t := (d.rank_le x hx).trans d.round.le_J

theorem rank_zero_iff (x : V) : d.rank x = 0 ↔ x ∈ d.core := by
  rw [d.rank_eq, level_eq_zero_iff]

theorem quota (x : V) (hx : x ∈ d.X) (hp : x ∉ d.core) :
    Dyadic.gate t d.i ≤ (earlier G d.relay d.rank x).card :=
  (d.attach_hits x hx hp).trans (Finset.card_le_card (earlier_mono G d.attach_sub_relay _ _))

theorem sigma_le_s : sigma t d.i ≤ d.s := by unfold s; omega

theorem s_le : d.s ≤ 256 * sigma t d.i := by unfold s; omega

theorem route_threshold : 0 < d.s ∧ d.s ≤ coreK t ∧ 3 * d.s < Dyadic.gate t d.i :=
  d.round.route_threshold d.sigma_le_s d.s_le

/-- With `core_sub`, `relay_sub`, `degree` and `cut`, exactly the final field of
`GatewayCore G d.X d.relay d.core d.rank (coreK t) d.s`. This includes marked clients. -/
theorem gate (x : V) (hx : x ∈ d.X) (hp : x ∉ d.core) :
    3 * d.s < (d.relay.filter fun w => G.Adj x w ∧ d.rank w < d.rank x).card :=
  d.route_threshold.2.2.trans_le (d.quota x hx hp)

theorem route_length (x y : V) (hx : x ∈ d.X) (hy : y ∈ d.X) :
    d.rank x + d.rank y + 3 * (d.core.card / (2 * coreK t)) ≤ D t :=
  d.round.large.route_length d.core_card_le (d.rank_le_J x hx) (d.rank_le_J y hy)

theorem batch_support : batchSize t d.i * (D t + 1) ≤ d.s :=
  (Dyadic.batch_support ..).trans d.sigma_le_s

theorem route_budgets {F n : ℕ} (huse : F + n * D t ≤ useBudget t d.i) :
    2 * (F + n * D t) ≤ d.s * d.s ∧
    F + n * D t + d.core.card * (2 * d.s) ≤ 8 * coreK t * coreK t :=
  d.round.route_budgets huse d.core_card_le d.sigma_le_s d.s_le

/-- Exact endpoint cleanup: among the nonrelays in X we remove precisely the hot columns. -/
theorem mem_clean {x : V} : x ∈ d.clean ↔ x ∈ d.X ∧ x ∉ d.relay ∧ degIn G d.R x ≤ sigma t d.i := by
  by_cases hx : x ∈ d.X <;> simp [clean, d.marked_eq, hx, not_or]

theorem clean_sub : d.clean ⊆ d.X := Finset.sdiff_subset

theorem clean_sub_nonrelay : d.clean ⊆ d.X \ d.relay := fun _ hx =>
  Finset.mem_sdiff.mpr ⟨(d.mem_clean.mp hx).1, (d.mem_clean.mp hx).2.1⟩

theorem clean_card : d.clean.card + d.marked.card = d.X.card :=
  Finset.card_sdiff_add_card_eq_card d.marked_sub

theorem retained : 99 * d.X.card ≤ 100 * d.clean.card := by
  have := d.clean_card
  have := d.marked_le
  omega

theorem exceptional_card : d.exceptional.card = d.B.card + d.marked.card :=
  Finset.card_union_of_disjoint (d.disjoint_XB.symm.mono_right d.marked_sub)

theorem exceptional_inter_X : d.exceptional ∩ d.X = d.marked := by
  ext x
  have hd : x ∈ d.X → x ∉ d.B := fun h => Finset.disjoint_left.mp d.disjoint_XB h
  have hm : x ∈ d.marked → x ∈ d.X := fun h => d.marked_sub h
  simp only [exceptional, Finset.mem_inter, Finset.mem_union]
  tauto

/-- Thus every edge not incident to an exceptional vertex has both ends in the
disjoint union of the clean terminals and the remainder. No vertices are lost. -/
theorem outside_exceptional : W \ d.exceptional = d.clean ∪ d.R := by
  ext x
  have hx : x ∈ d.X → x ∈ W := fun h => d.X_sub h
  have hm : x ∈ d.marked → x ∈ d.X := fun h => d.marked_sub h
  have hd : x ∈ d.X → x ∉ d.B := fun h => Finset.disjoint_left.mp d.disjoint_XB h
  simp only [exceptional, clean, d.R_eq, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Before cleanup each remaining row was below the next promotion threshold. -/
theorem late_lt (y : V) (hy : y ∈ d.R) : degIn G d.X y < aout t d.i := by
  obtain ⟨hw, hout⟩ := Finset.mem_sdiff.mp (d.R_eq ▸ hy)
  by_contra! h
  have hB : y ∈ d.B := d.B_eq ▸ (mem_fringe G).mpr
    ⟨hw, fun hx => hout (Finset.mem_union_left _ hx), h⟩
  exact hout (Finset.mem_union_right _ hB)

theorem row_lt (y : V) (hy : y ∈ d.R) : degIn G d.clean y < aout t d.i :=
  (degIn_mono G d.clean_sub y).trans_lt (d.late_lt y hy)

theorem col_le (x : V) (hx : x ∈ d.clean) : degIn G d.R x ≤ sigma t d.i := (d.mem_clean.mp hx).2.2

/-- The row family in the form consumed by `RouterBatch`. -/
abbrev row (y : V) : Finset V := d.clean.filter (G.Adj y)

theorem row_card_le (y : V) (hy : y ∈ d.R) : (d.row y).card ≤ sigma t d.i :=
  (d.row_lt y hy).le.trans (aout_le_sigma ..)

/-- Column load on *all* vertices; a nonclean vertex occurs in no clean row. -/
theorem col_card_le (x : V) : (d.R.filter (fun y => x ∈ d.row y)).card ≤ sigma t d.i := by
  by_cases hx : x ∈ d.clean
  · simpa only [row, Finset.mem_filter, hx, true_and, G.adj_comm _ x, degIn] using d.col_le x hx
  · simp [row, hx]

theorem volume_le : (∑ y ∈ d.R, (d.row y).card) ≤ t * aout t d.i := calc
  _ ≤ ∑ _y ∈ d.R, aout t d.i := Finset.sum_le_sum fun y hy => (d.row_lt y hy).le
  _ = d.R.card * aout t d.i := by simp
  _ ≤ _ := Nat.mul_le_mul_right _ d.R_card_le

end DenseSetup
end Erdos184.EG
