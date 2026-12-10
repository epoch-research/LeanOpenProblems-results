import Submission.ShortTokenPaths

/-!
# Graph-facing valid configurations for far insertion

`SourceData` is a certificate for an arbitrary finite family of two-edge sources.
It does not construct a far pairing or impose global terminal/internal roles.
`Config` records only a source and two valid fresh terminals. Its `path`, `key`,
`labels`, and `resources` are plain functions for the generic online engine.
-/

namespace FarInsertion18

open SimpleGraph UniformCycleLift

variable {V I : Type*} [Fintype V] [DecidableEq V]

/-- The physical edges owned by `u` in a terminal list `A`. -/
def spokes (u : V) (A : Finset V) : Finset (Sym2 V) :=
  A.image (fun a => s(u, a))

/-- A generic source certificate. No finiteness of the ambient index type `I`,
no ordering of sources, and no pairing algorithm are assumed. -/
structure SourceData (G : SimpleGraph V) (I : Type*) where
  sourceIds : Finset I
  center : I → V
  left : I → V
  right : I → V
  N : V → Finset V
  prior : Finset (Sym2 V)
  left_adj : ∀ i ∈ sourceIds, G.Adj (left i) (center i)
  right_adj : ∀ i ∈ sourceIds, G.Adj (center i) (right i)
  left_ne_right : ∀ i ∈ sourceIds, left i ≠ right i
  middles_pairwise : (sourceIds : Set I).PairwiseDisjoint
    (fun i => ({s(left i, center i), s(center i, right i)} : Finset (Sym2 V)))
  bank_adj : ∀ u a, a ∈ N u → G.Adj u a
  banks_pairwise : Pairwise (fun u v => Disjoint (spokes u (N u)) (spokes v (N v)))
  middles_banks_disjoint : Disjoint
    (sourceIds.biUnion (fun i => ({s(left i, center i), s(center i, right i)} :
      Finset (Sym2 V))))
    (Finset.univ.biUnion (fun u => spokes u (N u)))
  prior_subset_banks : prior ⊆ Finset.univ.biUnion (fun u => spokes u (N u))

variable {G : SimpleGraph V}

namespace SourceData

variable (D : SourceData G I)

/-- The immutable original bank at a physical vertex. -/
def bank (u : V) : Finset (Sym2 V) := spokes u (D.N u)

/-- The three actual internal vertices of a source. -/
def sourceLabels (i : I) : Finset V := {D.left i, D.center i, D.right i}

/-- The two original edges of a source. -/
def sourceMiddles (i : I) : Finset (Sym2 V) :=
  {s(D.left i, D.center i), s(D.center i, D.right i)}

/-- All original bank edges, including banks at vertices playing other roles. -/
def allBanks : Finset (Sym2 V) := Finset.univ.biUnion D.bank

/-- All original middle edges, independent of the insertion history. -/
def allMiddles : Finset (Sym2 V) := D.sourceIds.biUnion D.sourceMiddles

theorem bank_subset_allBanks (u : V) : D.bank u ⊆ D.allBanks :=
  Finset.subset_biUnion_of_mem D.bank (Finset.mem_univ u)

theorem sourceMiddles_subset_allMiddles {i : I} (hi : i ∈ D.sourceIds) :
    D.sourceMiddles i ⊆ D.allMiddles :=
  Finset.subset_biUnion_of_mem D.sourceMiddles hi

theorem allMiddles_disjoint_allBanks : Disjoint D.allMiddles D.allBanks :=
  D.middles_banks_disjoint

theorem sourceMiddles_disjoint_bank {i : I} (hi : i ∈ D.sourceIds) (u : V) :
    Disjoint (D.sourceMiddles i) (D.bank u) :=
  D.allMiddles_disjoint_allBanks.mono (D.sourceMiddles_subset_allMiddles hi)
    (D.bank_subset_allBanks u)

theorem sourceMiddles_disjoint_prior {i : I} (hi : i ∈ D.sourceIds) :
    Disjoint (D.sourceMiddles i) D.prior :=
  D.allMiddles_disjoint_allBanks.mono (D.sourceMiddles_subset_allMiddles hi)
    D.prior_subset_banks

theorem sourceMiddles_disjoint {i j : I} (hi : i ∈ D.sourceIds)
    (hj : j ∈ D.sourceIds) (hij : i ≠ j) :
    Disjoint (D.sourceMiddles i) (D.sourceMiddles j) :=
  D.middles_pairwise hi hj hij

theorem banks_disjoint {u v : V} (huv : u ≠ v) : Disjoint (D.bank u) (D.bank v) :=
  D.banks_pairwise huv

theorem spoke_mem_bank {u a : V} (ha : a ∈ D.N u) : s(u, a) ∈ D.bank u :=
  Finset.mem_image_of_mem _ ha

/-- A physical edge in an original bank has a unique owner. -/
theorem mem_bank_iff_owner {e : Sym2 V} {u v : V} (he : e ∈ D.bank v) :
    e ∈ D.bank u ↔ u = v := by
  constructor
  · intro hu
    by_contra huv
    exact Finset.disjoint_left.mp (D.banks_disjoint huv) hu he
  · rintro rfl
    exact he

@[simp] theorem sourceLabels_card {i : I} (hi : i ∈ D.sourceIds) :
    (D.sourceLabels i).card = 3 := by
  simp [sourceLabels, (D.left_adj i hi).ne, (D.right_adj i hi).ne,
    D.left_ne_right i hi]

@[simp] theorem sourceMiddles_card {i : I} (hi : i ∈ D.sourceIds) :
    (D.sourceMiddles i).card = 2 := by
  have hne : s(D.left i, D.center i) ≠ s(D.center i, D.right i) := by
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact (D.left_adj i hi).ne h.1
    · exact D.left_ne_right i hi h.1
  simp [sourceMiddles, hne]

end SourceData

/-- A valid configuration is not a new path-token abstraction: it is just the
raw source/terminal triple together with its graph-facing admissibility proofs.
All source membership and prior-freshness conditions are intrinsic to the type. -/
structure Config (D : SourceData G I) where
  source : I
  first : V
  last : V
  source_mem : source ∈ D.sourceIds
  first_mem : first ∈ D.N (D.left source)
  last_mem : last ∈ D.N (D.right source)
  first_ne_last : first ≠ last
  first_avoids : first ∉ D.sourceLabels source
  last_avoids : last ∉ D.sourceLabels source
  first_fresh : s(D.left source, first) ∉ D.prior
  last_fresh : s(D.right source, last) ∉ D.prior

namespace Config

variable {D : SourceData G I} (q : Config D)

noncomputable instance : DecidableEq (Config D) := Classical.decEq _

@[ext] theorem ext {p q : Config D} (hs : p.source = q.source)
    (hf : p.first = q.first) (hl : p.last = q.last) : p = q := by
  cases p
  cases q
  cases hs
  cases hf
  cases hl
  rfl

/-- Plain oriented vertex sequence: terminal, head, center, head, terminal. -/
def path : Fin 5 → V :=
  ShortTokenPaths.four q.first (D.left q.source) (D.center q.source) (D.right q.source) q.last

/-- The unordered auxiliary endpoint key. -/
def key : Sym2 V := s(q.first, q.last)

/-- Exact internal labels, in the shared uniform-path API. -/
noncomputable def labels : Finset V := tokenInteriorFinset q.path

/-- Exact original-edge footprint, in the shared uniform-path API. -/
noncomputable def resources : Finset (Sym2 V) := tokenEdgeFinset q.path

/-- The physical spoke owned by the left head (not by the terminal). -/
def firstSpoke : Sym2 V := s(D.left q.source, q.first)

/-- The physical spoke owned by the right head (not by the terminal). -/
def lastSpoke : Sym2 V := s(D.right q.source, q.last)

@[simp] theorem path_zero : q.path 0 = q.first := rfl
@[simp] theorem path_last : q.path (Fin.last 4) = q.last := rfl
@[simp] theorem path_key : s(q.path 0, q.path (Fin.last 4)) = q.key := rfl

/-- Simplicity uses only local terminal avoidance, never global role separation. -/
theorem path_injective : Function.Injective q.path := by
  apply ShortTokenPaths.four_injective (D.left_adj q.source q.source_mem).ne
    (D.right_adj q.source q.source_mem).ne (D.left_ne_right q.source q.source_mem)
    q.first_ne_last
  · simpa [SourceData.sourceLabels] using q.first_avoids
  · simpa [SourceData.sourceLabels] using q.last_avoids

theorem path_adj (j : Fin 4) : G.Adj (q.path j.castSucc) (q.path j.succ) :=
  ShortTokenPaths.four_adj (D.bank_adj _ _ q.first_mem).symm
    (D.left_adj q.source q.source_mem) (D.right_adj q.source q.source_mem)
    (D.bank_adj _ _ q.last_mem) j

@[simp] theorem labels_eq : q.labels = D.sourceLabels q.source := by
  unfold labels path
  rw [ShortTokenPaths.four_interior]
  ext x
  simp [SourceData.sourceLabels]

/-- The engine resource function is exactly two source edges and two owned spokes. -/
theorem resources_eq : q.resources = D.sourceMiddles q.source ∪ {q.firstSpoke, q.lastSpoke} := by
  unfold resources path
  rw [ShortTokenPaths.four_source_spokes]
  ext e
  simp only [SourceData.sourceMiddles, firstSpoke, lastSpoke, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, Sym2.eq_swap]

@[simp] theorem resources_card : q.resources.card = 4 :=
  tokenEdgeFinset_card q.path_injective

@[simp] theorem labels_card : q.labels.card = 3 :=
  tokenInteriorFinset_card q.path_injective

theorem key_not_isDiag : ¬ q.key.IsDiag := by
  simpa only [key, Sym2.mk_isDiag_iff] using q.first_ne_last

theorem resources_subset_edgeFinset [DecidableRel G.Adj] : q.resources ⊆ G.edgeFinset := by
  intro e he
  simp only [resources, tokenEdgeFinset, Finset.mem_image] at he
  rcases he with ⟨j, _, rfl⟩
  exact G.mem_edgeFinset.mpr (q.path_adj j)

theorem firstSpoke_mem_bank : q.firstSpoke ∈ D.bank (D.left q.source) :=
  D.spoke_mem_bank q.first_mem

theorem lastSpoke_mem_bank : q.lastSpoke ∈ D.bank (D.right q.source) :=
  D.spoke_mem_bank q.last_mem

theorem spokes_subset_allBanks : {q.firstSpoke, q.lastSpoke} ⊆ D.allBanks := by
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact D.bank_subset_allBanks _ q.firstSpoke_mem_bank
  · exact D.bank_subset_allBanks _ q.lastSpoke_mem_bank

/-- Every resource, including both middles, avoids the fixed prior ledger. -/
theorem resources_disjoint_prior : Disjoint q.resources D.prior := by
  rw [q.resources_eq, Finset.disjoint_union_left]
  exact ⟨D.sourceMiddles_disjoint_prior q.source_mem, by
    simpa only [firstSpoke, lastSpoke, Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left] using And.intro q.first_fresh q.last_fresh⟩

/-- The structure contains no hidden combinatorial data beyond its raw triple. -/
def raw : I × V × V := (q.source, q.first, q.last)

theorem raw_injective : Function.Injective (raw : Config D → I × V × V) := by
  intro p q h
  exact ext (congrArg Prod.fst h) (congrArg (fun x => x.2.1) h)
    (congrArg (fun x => x.2.2) h)

/-- Configuration finiteness follows from `sourceIds`, not from finiteness of `I`. -/
noncomputable instance : Fintype (Config D) :=
  Fintype.ofInjective
    (fun q : Config D => ((⟨q.source, q.source_mem⟩ : ↥D.sourceIds), q.first, q.last))
    (by
      intro p q h
      apply ext
      · exact congrArg (fun x => x.1.val) h
      · exact congrArg (fun x => x.2.1) h
      · exact congrArg (fun x => x.2.2) h)

@[simp] theorem first_not_mem_labels : q.first ∉ q.labels := by
  simpa only [q.labels_eq] using q.first_avoids

@[simp] theorem last_not_mem_labels : q.last ∉ q.labels := by
  simpa only [q.labels_eq] using q.last_avoids

theorem path_interior : tokenInterior q.path = (q.labels : Set V) :=
  (coe_tokenInteriorFinset q.path).symm

theorem path_edges : tokenEdges q.path = (q.resources : Set (Sym2 V)) :=
  (coe_tokenEdgeFinset q.path).symm

theorem sourceMiddles_subset_resources : D.sourceMiddles q.source ⊆ q.resources := by
  rw [q.resources_eq]
  exact Finset.subset_union_left

theorem spokes_disjoint_allMiddles :
    Disjoint ({q.firstSpoke, q.lastSpoke} : Finset (Sym2 V)) D.allMiddles :=
  D.allMiddles_disjoint_allBanks.symm.mono q.spokes_subset_allBanks (Finset.Subset.refl _)

/-- No chosen spoke can be an original middle of any other source. -/
theorem resources_inter_allMiddles : q.resources ∩ D.allMiddles = D.sourceMiddles q.source := by
  rw [q.resources_eq, Finset.union_inter_distrib_right,
    Finset.inter_eq_left.mpr (D.sourceMiddles_subset_allMiddles q.source_mem),
    Finset.disjoint_iff_inter_eq_empty.mp q.spokes_disjoint_allMiddles, Finset.union_empty]

/-- A local membership formula exposes the two and only two possible bank owners. -/
theorem mem_resources_inter_bank_iff {u : V} {e : Sym2 V} :
    e ∈ q.resources ∩ D.bank u ↔
      (u = D.left q.source ∧ e = q.firstSpoke) ∨
      (u = D.right q.source ∧ e = q.lastSpoke) := by
  constructor
  · intro h
    rcases Finset.mem_inter.mp h with ⟨he, hu⟩
    rw [q.resources_eq] at he
    rcases Finset.mem_union.mp he with hm | hs
    · exact False.elim (Finset.disjoint_left.mp
        (D.sourceMiddles_disjoint_bank q.source_mem u) hm hu)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Or.inl ⟨(D.mem_bank_iff_owner q.firstSpoke_mem_bank).mp hu, rfl⟩
      · exact Or.inr ⟨(D.mem_bank_iff_owner q.lastSpoke_mem_bank).mp hu, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Finset.mem_inter.mpr ⟨by rw [q.resources_eq]; simp,
        q.firstSpoke_mem_bank⟩
    · exact Finset.mem_inter.mpr ⟨by rw [q.resources_eq]; simp,
        q.lastSpoke_mem_bank⟩

/-- Exact physical-bank intersection, not just a count or a label-based bound. -/
theorem resources_inter_bank (u : V) :
    q.resources ∩ D.bank u =
      if u = D.left q.source then {q.firstSpoke}
      else if u = D.right q.source then {q.lastSpoke} else ∅ := by
  ext e
  rw [q.mem_resources_inter_bank_iff]
  by_cases hl : u = D.left q.source
  · have hr : u ≠ D.right q.source := fun h =>
      D.left_ne_right q.source q.source_mem (hl.symm.trans h)
    rw [if_pos hl]
    simp only [Finset.mem_singleton]
    tauto
  · rw [if_neg hl]
    by_cases hr : u = D.right q.source
    · rw [if_pos hr]
      simp only [Finset.mem_singleton]
      tauto
    · rw [if_neg hr]
      simp only [Finset.notMem_empty]
      tauto

@[simp] theorem resources_inter_bank_left :
    q.resources ∩ D.bank (D.left q.source) = {q.firstSpoke} := by
  simp [q.resources_inter_bank]

@[simp] theorem resources_inter_bank_right :
    q.resources ∩ D.bank (D.right q.source) = {q.lastSpoke} := by
  simp [q.resources_inter_bank, (D.left_ne_right q.source q.source_mem).symm]

theorem resources_inter_bank_card (u : V) :
    (q.resources ∩ D.bank u).card =
      if u = D.left q.source ∨ u = D.right q.source then 1 else 0 := by
  rw [q.resources_inter_bank]
  by_cases hl : u = D.left q.source
  · rw [if_pos hl, if_pos (Or.inl hl)]
    simp
  · rw [if_neg hl]
    by_cases hr : u = D.right q.source
    · rw [if_pos hr, if_pos (Or.inr hr)]
      simp
    · rw [if_neg hr, if_neg (not_or.mpr ⟨hl, hr⟩)]
      simp

theorem resources_inter_bank_card_le (u : V) : (q.resources ∩ D.bank u).card ≤ 1 := by
  rw [q.resources_inter_bank_card]
  split <;> omega

theorem resources_inter_bank_eq_empty {u : V}
    (hl : u ≠ D.left q.source) (hr : u ≠ D.right q.source) :
    q.resources ∩ D.bank u = ∅ := by
  simp [q.resources_inter_bank, hl, hr]

theorem resources_inter_bank_card_eq_zero {u : V}
    (hl : u ≠ D.left q.source) (hr : u ≠ D.right q.source) :
    (q.resources ∩ D.bank u).card = 0 := by
  simp [q.resources_inter_bank_eq_empty hl hr]

/-- The generic source-budget module may charge this token only at its labels. -/
theorem resources_inter_bank_card_le_label (u : V) :
    (q.resources ∩ D.bank u).card ≤ if u ∈ q.labels then 1 else 0 := by
  by_cases hu : u ∈ q.labels
  · simpa only [hu, if_pos] using q.resources_inter_bank_card_le u
  · have hl : u ≠ D.left q.source := by
      rintro rfl
      exact hu (by simp [SourceData.sourceLabels])
    have hr : u ≠ D.right q.source := by
      rintro rfl
      exact hu (by simp [SourceData.sourceLabels])
    simp [q.resources_inter_bank_card_eq_zero hl hr]

/-- The middle edges of a different admissible source are fresh for this token. -/
theorem sourceMiddles_disjoint_resources {i : I} (hi : i ∈ D.sourceIds)
    (hne : i ≠ q.source) : Disjoint (D.sourceMiddles i) q.resources := by
  rw [q.resources_eq, Finset.disjoint_union_right]
  exact ⟨D.sourceMiddles_disjoint hi q.source_mem hne,
    D.allMiddles_disjoint_allBanks.mono (D.sourceMiddles_subset_allMiddles hi)
      q.spokes_subset_allBanks⟩

/-- Exact intersection with an individual original source footprint. -/
theorem resources_inter_sourceMiddles [DecidableEq I] {i : I} (hi : i ∈ D.sourceIds) :
    q.resources ∩ D.sourceMiddles i = if i = q.source then D.sourceMiddles i else ∅ := by
  by_cases h : i = q.source
  · subst i
    rw [if_pos rfl]
    exact Finset.inter_eq_right.mpr q.sourceMiddles_subset_resources
  · simp only [h, if_false]
    exact Finset.disjoint_iff_inter_eq_empty.mp (q.sourceMiddles_disjoint_resources hi h).symm

/-- Local freshness decomposes into the middle and its two owned spokes. -/
theorem resources_disjoint_iff (used : Finset (Sym2 V)) :
    Disjoint q.resources used ↔ Disjoint (D.sourceMiddles q.source) used ∧
      q.firstSpoke ∉ used ∧ q.lastSpoke ∉ used := by
  rw [q.resources_eq, Finset.disjoint_union_left, Finset.disjoint_insert_left,
    Finset.disjoint_singleton_left]

/-- Fresh terminal subbanks make an already valid configuration wholly fresh
as soon as its source middle is fresh. -/
theorem resources_disjoint_of_lists {A B : Finset V} {used : Finset (Sym2 V)}
    (ha : q.first ∈ A) (hb : q.last ∈ B)
    (hA : Disjoint (spokes (D.left q.source) A) used)
    (hB : Disjoint (spokes (D.right q.source) B) used)
    (hm : Disjoint (D.sourceMiddles q.source) used) : Disjoint q.resources used := by
  apply (q.resources_disjoint_iff used).mpr
  exact ⟨hm, Finset.disjoint_left.mp hA (Finset.mem_image_of_mem _ ha),
    Finset.disjoint_left.mp hB (Finset.mem_image_of_mem _ hb)⟩

/-- Public constructor from fresh terminal lists. `used` may be much larger
than `prior`; only the chosen subbanks, not whole original banks, must avoid it. -/
def ofFreshLists (D : SourceData G I) {i : I} (hi : i ∈ D.sourceIds)
    {A B : Finset V} {used : Finset (Sym2 V)}
    (hA : A ⊆ D.N (D.left i)) (hB : B ⊆ D.N (D.right i))
    (hprior : D.prior ⊆ used)
    (hAfresh : Disjoint (spokes (D.left i) A) used)
    (hBfresh : Disjoint (spokes (D.right i) B) used)
    (hAavoid : Disjoint A (D.sourceLabels i)) (hBavoid : Disjoint B (D.sourceLabels i))
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : a ≠ b) : Config D where
  source := i
  first := a
  last := b
  source_mem := hi
  first_mem := hA ha
  last_mem := hB hb
  first_ne_last := hab
  first_avoids := Finset.disjoint_left.mp hAavoid ha
  last_avoids := Finset.disjoint_left.mp hBavoid hb
  first_fresh := fun hp => Finset.disjoint_left.mp hAfresh
    (Finset.mem_image_of_mem _ ha) (hprior hp)
  last_fresh := fun hp => Finset.disjoint_left.mp hBfresh
    (Finset.mem_image_of_mem _ hb) (hprior hp)

end Config

namespace SourceData

variable (D : SourceData G I)

/-- Empty source sets have no valid configurations, even if `I` is infinite. -/
theorem isEmpty_config (h : D.sourceIds = ∅) : IsEmpty (Config D) :=
  ⟨fun q => by simpa only [h, Finset.notMem_empty] using q.source_mem⟩

/-- A source absent from the complete history has a fresh middle footprint.
This is stronger than the valid source-injective-history use case: injectivity
is unnecessary here, and every history source belongs to `sourceIds` by type. -/
theorem fresh_source_disjoint_history [DecidableEq I]
    (history : Finset (Config D)) {i : I} (hi : i ∈ D.sourceIds)
    (hfresh : i ∉ history.image Config.source) :
    Disjoint (D.sourceMiddles i) (history.biUnion Config.resources) := by
  apply Finset.disjoint_left.mpr
  intro e he hh
  rcases Finset.mem_biUnion.mp hh with ⟨q, hq, heq⟩
  have hne : i ≠ q.source := by
    rintro rfl
    exact hfresh (Finset.mem_image_of_mem Config.source hq)
  exact Finset.disjoint_left.mp (q.sourceMiddles_disjoint_resources hi hne) he heq

/-- The same fresh middle avoids the prior ledger and all created resources. -/
theorem fresh_source_disjoint_used [DecidableEq I]
    (history : Finset (Config D)) {i : I} (hi : i ∈ D.sourceIds)
    (hfresh : i ∉ history.image Config.source) :
    Disjoint (D.sourceMiddles i) (D.prior ∪ history.biUnion Config.resources) := by
  exact Finset.disjoint_union_right.mpr ⟨D.sourceMiddles_disjoint_prior hi,
    D.fresh_source_disjoint_history history hi hfresh⟩

end SourceData

end FarInsertion18
