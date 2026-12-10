import Submission.PortDef

/-!
# Packing protected packages and banking their incidences

The index of a package can carry its root, a protected co-witness, and an arbitrary
attached finite object. `block i` must include *all* the vertices to reserve;
`common i` is its set of candidate point labels. No finiteness or uniqueness of
package representations is assumed. Only the ambient vertex type is finite.
-/

namespace E713.Ports

open Finset
open scoped Classical

variable {ι V : Type*}

/-- Vertex-disjointness refers to the full blocks, not just to the roots. -/
abbrev IsPackagePacking (block : ι → Finset V) (p : Finset ι) : Prop :=
  (p : Set ι).PairwiseDisjoint block

/-- A maximum-cardinality packing, in particular an inclusion-maximal packing. -/
structure IsMaximumPackagePacking (block : ι → Finset V) (p : Finset ι) : Prop where
  packing : IsPackagePacking block p
  maximum : ∀ q, IsPackagePacking block q → q.card ≤ p.card

/-- The reserved ordinary vertices of a packing. -/
noncomputable def packageCover (block : ι → Finset V) (p : Finset ι) : Finset V :=
  p.biUnion block

@[simp] theorem mem_packageCover {block : ι → Finset V} {p : Finset ι} {v : V} :
    v ∈ packageCover block p ↔ ∃ i ∈ p, v ∈ block i := mem_biUnion

theorem packageCover_card_le {block : ι → Finset V} {p : Finset ι} {h : ℕ}
    (hsize : ∀ i ∈ p, (block i).card ≤ h) :
    (packageCover block p).card ≤ p.card * h :=
  card_biUnion_le_card_mul _ _ _ hsize

theorem IsPackagePacking.eq_of_shared_vertex {block : ι → Finset V} {p : Finset ι}
    (hp : IsPackagePacking block p) {i j : ι} (hi : i ∈ p) (hj : j ∈ p) {v : V}
    (hvi : v ∈ block i) (hvj : v ∈ block j) : i = j := by
  by_contra h
  exact disjoint_left.mp (hp hi hj h) hvi hvj

theorem IsPackagePacking.root_injOn {block : ι → Finset V} {root : ι → V} {p : Finset ι}
    (hp : IsPackagePacking block p) (hr : ∀ i ∈ p, root i ∈ block i) :
    Set.InjOn root (p : Set ι) := by
  intro i hi j hj hij
  exact hp.eq_of_shared_vertex hi hj (hr i hi) (hij ▸ hr j hj)

/-- Maximum packings exist even if arbitrarily many records represent the same block:
packing cardinalities are bounded by the number of available root labels. -/
theorem exists_maximum_package_packing [Fintype V] (block : ι → Finset V) (root : ι → V)
    (hr : ∀ i, root i ∈ block i) : ∃ p, IsMaximumPackagePacking block p := by
  let P (k : ℕ) := ∃ p : Finset ι, IsPackagePacking block p ∧ p.card = k
  have h0 : P 0 := ⟨∅, by simp [IsPackagePacking], rfl⟩
  obtain ⟨p, hp, hcard⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le (Fintype.card V)) h0
  refine ⟨p, hp, fun q hq => ?_⟩
  have hqcard : q.card ≤ Fintype.card V := calc
    _ = (q.image root).card := (card_image_of_injOn (hq.root_injOn (fun i _ => hr i))).symm
    _ ≤ _ := card_le_univ _
  rw [hcard]
  exact Nat.le_findGreatest hqcard ⟨q, hq, rfl⟩

/-- Maximality alone suffices for the hitting property. -/
theorem packageCover_hits_of_maximal [DecidableEq ι] {block : ι → Finset V} {p : Finset ι}
    (hp : IsPackagePacking block p) (hne : ∀ i, (block i).Nonempty)
    (hmax : ∀ i ∉ p, ¬ IsPackagePacking block (insert i p)) (i : ι) :
    ∃ v ∈ block i, v ∈ packageCover block p := by
  by_cases hi : i ∈ p
  · obtain ⟨v, hv⟩ := hne i
    exact ⟨v, hv, mem_packageCover.mpr ⟨i, hi, hv⟩⟩
  by_contra h
  apply hmax i hi
  rw [IsPackagePacking, coe_insert]
  apply hp.insert_of_notMem hi
  intro j hj
  exact disjoint_left.mpr (fun ⦃v⦄ hv hvj => h ⟨v, hv, mem_packageCover.mpr ⟨j, hj, hvj⟩⟩)

theorem IsMaximumPackagePacking.hits {block : ι → Finset V} {p : Finset ι}
    (hp : IsMaximumPackagePacking block p) (hne : ∀ i, (block i).Nonempty) (i : ι) :
    ∃ v ∈ block i, v ∈ packageCover block p := by
  apply packageCover_hits_of_maximal hp.packing hne _ i
  intro j hj hins
  simpa [card_insert_of_notMem hj] using hp.maximum _ hins

section Isolation

/-- Isolate `Z` while keeping the ambient label type. This graph does not depend on
any choice of decidability or finiteness instances. -/
def packageIsolate (G : SimpleGraph V) (Z : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ∉ Z ∧ w ∉ Z
  symm.symm _ _ h := ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless.irrefl _ h := G.irrefl h.1

instance packageIsolateDecidableRel [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z : Finset V) : DecidableRel (packageIsolate G Z).Adj :=
  inferInstanceAs (DecidableRel (fun v w => G.Adj v w ∧ v ∉ Z ∧ w ∉ Z))

@[simp] theorem packageIsolate_adj {G : SimpleGraph V} {Z : Finset V} {v w : V} :
    (packageIsolate G Z).Adj v w ↔ G.Adj v w ∧ v ∉ Z ∧ w ∉ Z := Iff.rfl

theorem packageIsolate_le (G : SimpleGraph V) (Z : Finset V) : packageIsolate G Z ≤ G :=
  fun _ _ hvw => hvw.1

/-- Every package has an isolated vertex, even after arbitrary further edge deletions.
This kills every residual package for which all vertices of the block must be supported. -/
theorem IsMaximumPackagePacking.lock {block : ι → Finset V} {p : Finset ι}
    (hp : IsMaximumPackagePacking block p) (hne : ∀ i, (block i).Nonempty)
    {G H : SimpleGraph V} (hH : H ≤ packageIsolate G (packageCover block p)) (i : ι) :
    ∃ v ∈ block i, ∀ w, ¬ H.Adj v w := by
  obtain ⟨v, hvi, hvZ⟩ := hp.hits hne i
  exact ⟨v, hvi, fun _ hvw => (packageIsolate_adj.mp (hH hvw)).2.1 hvZ⟩

variable [Fintype V] [DecidableEq V]

/-- All (unordered) host edges touching `Z`. -/
def packageIncidentEdges (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) : Finset (Sym2 V) :=
  Z.biUnion (fun v => G.incidenceFinset v)

theorem packageIncidentEdges_card_le (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) {Δ : ℕ}
    (hΔ : ∀ v ∈ Z, G.degree v ≤ Δ) :
    (packageIncidentEdges G Z).card ≤ Z.card * Δ :=
  card_biUnion_le_card_mul _ _ _ (fun v hv => by simpa using hΔ v hv)

theorem packageIsolate_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) :
    (packageIsolate G Z).edgeFinset = G.edgeFinset \ packageIncidentEdges G Z := by
  ext ⟨⟨v, w⟩⟩
  simp only [packageIncidentEdges, mem_sdiff, mem_biUnion, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff,
    packageIsolate_adj]
  grind

/-- Actual loss in the number of unordered edges, not directed incidences. -/
theorem packageIsolate_edge_loss_le (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) {Δ : ℕ}
    (hΔ : ∀ v ∈ Z, G.degree v ≤ Δ) :
    G.edgeFinset.card - (packageIsolate G Z).edgeFinset.card ≤ Z.card * Δ := by
  have hsub : packageIncidentEdges G Z ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp he
    exact G.incidenceFinset_subset v hv
  rw [packageIsolate_edgeFinset]
  have h := card_sdiff_add_card_eq_card hsub
  exact (show G.edgeFinset.card - (G.edgeFinset \ packageIncidentEdges G Z).card =
    (packageIncidentEdges G Z).card by omega).le.trans (packageIncidentEdges_card_le G Z hΔ)

end Isolation

section Banking

variable [Fintype V]

/-- Exactly the vertices outside *every* retained package, including unpackaged singletons. -/
noncomputable def packagePoints (block : ι → Finset V) (q : Finset ι) : Finset V :=
  (packageCover block q)ᶜ

/-- Lines are ordinary vertex labels, not abstract copies of the records. -/
noncomputable def packageLines (root : ι → V) (q : Finset ι) : Finset V := q.image root

/-- Canonical incidence relation for a chosen bank `q`. The existential retains the
actual package for later use by the skeleton and attachment lemmas. -/
def packageRel (block common : ι → Finset V) (root : ι → V) (q : Finset ι) (x l : V) : Prop :=
  x ∈ packagePoints block q ∧ ∃ i ∈ q, root i = l ∧ x ∈ common i

@[simp] theorem mem_packagePoints {block : ι → Finset V} {q : Finset ι} {x : V} :
    x ∈ packagePoints block q ↔ ∀ i ∈ q, x ∉ block i := by simp [packagePoints]

omit [Fintype V] in
@[simp] theorem mem_packageLines {root : ι → V} {q : Finset ι} {l : V} :
    l ∈ packageLines root q ↔ ∃ i ∈ q, root i = l := mem_image

theorem packagePoints_disjoint_cover (block : ι → Finset V) (q : Finset ι) :
    Disjoint (packagePoints block q) (packageCover block q) := disjoint_compl_left

omit [Fintype V] in
theorem packageLines_subset_cover {block : ι → Finset V} {root : ι → V} {q : Finset ι}
    (hr : ∀ i ∈ q, root i ∈ block i) : packageLines root q ⊆ packageCover block q := by
  rintro l hl
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hl
  exact mem_packageCover.mpr ⟨i, hi, hr i hi⟩

theorem packageRel_parts {block common : ι → Finset V} {root : ι → V} {q : Finset ι} {x l : V}
    (h : packageRel block common root q x l) : x ∈ packagePoints block q ∧ l ∈ packageLines root q :=
  ⟨h.1, let ⟨i, hi, he, _⟩ := h.2; mem_image.mpr ⟨i, hi, he⟩⟩

theorem IsPackagePacking.rel_root_iff {block common : ι → Finset V} {root : ι → V} {q : Finset ι}
    (hq : IsPackagePacking block q) (hr : ∀ i ∈ q, root i ∈ block i) {i : ι} (hi : i ∈ q) (x : V) :
    packageRel block common root q x (root i) ↔ x ∈ packagePoints block q ∧ x ∈ common i := by
  constructor
  · rintro ⟨hx, j, hj, he, hxj⟩
    exact ⟨hx, hq.root_injOn hr hj hi he ▸ hxj⟩
  · rintro ⟨hx, hxi⟩
    exact ⟨hx, i, hi, rfl, hxi⟩

theorem packageRel_adj {G : SimpleGraph V} {block common : ι → Finset V} {root : ι → V}
    {q : Finset ι} (hadj : ∀ i ∈ q, ∀ x ∈ common i, G.Adj x (root i)) {x l : V}
    (h : packageRel block common root q x l) : G.Adj x l := by
  obtain ⟨i, hi, rfl, hxi⟩ := h.2
  exact hadj i hi x hxi

/-- Both degrees are bounded by the degree of the *same* ordinary host vertex. -/
theorem packageRel_degree_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    {block common : ι → Finset V} {root : ι → V} {q : Finset ι}
    (hadj : ∀ i ∈ q, ∀ x ∈ common i, G.Adj x (root i)) (v : V) :
    (lineNbr (packageRel block common root q) v).card ≤ G.degree v ∧
    (pointNbr (packageRel block common root q) v).card ≤ G.degree v := by
  constructor
  · apply card_le_card (t := G.neighborFinset v)
    exact fun _ hl => (G.mem_neighborFinset v _).mpr (packageRel_adj hadj (mem_lineNbr.mp hl))
  · apply card_le_card (t := G.neighborFinset v)
    exact fun _ hx => (G.mem_neighborFinset v _).mpr (packageRel_adj hadj (mem_pointNbr.mp hx)).symm

/-- Incidences counted on their line side. -/
noncomputable def incidenceCount (R : V → V → Prop) : ℕ := ∑ l, (pointNbr R l).card

/-- Among all subsets of the label set, exactly one quarter contain `a` but not `b`. -/
private theorem four_mul_cut_count [DecidableEq V] {a b : V} (hab : a ≠ b) :
    4 * (univ.filter (fun S : Finset V => a ∈ S ∧ b ∉ S)).card = Fintype.card (Finset V) := by
  have h : univ.filter (fun S : Finset V => a ∈ S ∧ b ∉ S) = Icc {a} (univ.erase b) := by
    ext S
    simp [subset_erase]
  have hs : {a} ⊆ univ.erase b := by simp [hab]
  have hn : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  rw [h, card_Icc_finset hs, card_erase_of_mem (mem_univ b), card_univ, card_singleton,
    Fintype.card_finset, show 4 = 2 ^ 2 by rfl, ← pow_add]
  congr 1
  omega

/-- An elementary finite directed cut bound with multiplicity: every item whose two
labels are different contributes to exactly one quarter of the banks. -/
theorem exists_package_quarter_cut [DecidableEq V] {E : Type*} (items : Finset E) (a b : E → V)
    (hne : ∀ e ∈ items, a e ≠ b e) :
    ∃ S : Finset V, items.card ≤ 4 * (items.filter (fun e => a e ∈ S ∧ b e ∉ S)).card := by
  let T (e : E) (S : Finset V) := a e ∈ S ∧ b e ∉ S
  have total : (∑ S : Finset V, 4 * (items.filter (fun e => T e S)).card) =
      ∑ _ : Finset V, items.card := calc
    _ = 4 * ∑ e ∈ items, (univ.filter (T e)).card := by
      rw [← mul_sum]
      exact congrArg (4 * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := items) (t := univ) T).symm
    _ = ∑ _e ∈ items, Fintype.card (Finset V) := by
      rw [mul_sum]
      exact sum_congr rfl (fun e he => four_mul_cut_count (hne e he))
    _ = _ := by simp [Nat.mul_comm]
  by_contra h
  exact (sum_lt_sum_of_nonempty univ_nonempty (fun S _ =>
    lt_of_not_ge (fun hS => h ⟨S, hS⟩))).ne total

/-- Banking, in its lossless input form. Use a single coin per *whole package*, and
one per vertex outside the packing. The two labels of each off-package incidence
are distinct, so one quarter of the incidences can be retained simultaneously. -/
theorem exists_package_bank [DecidableEq V] {block common : ι → Finset V} {root : ι → V} {p : Finset ι}
    (hp : IsPackagePacking block p) (hr : ∀ i ∈ p, root i ∈ block i) :
    ∃ q ⊆ p, (∑ i ∈ p, (common i \ block i).card) ≤
      4 * incidenceCount (packageRel block common root q) := by
  -- Identify the group of a packed vertex by its package root; outside vertices label themselves.
  let group (x : V) := if hx : ∃ i ∈ p, x ∈ block i then root hx.choose else x
  have group_mem {i : ι} (hi : i ∈ p) {x : V} (hx : x ∈ block i) : group x = root i := by
    have hex : ∃ j ∈ p, x ∈ block j := ⟨i, hi, hx⟩
    simp only [group, dif_pos hex]
    exact congrArg root (hp.eq_of_shared_vertex hex.choose_spec.1 hi hex.choose_spec.2 hx)
  have group_ne {i : ι} (hi : i ∈ p) {x : V} (hx : x ∉ block i) : root i ≠ group x := by
    intro he
    by_cases hex : ∃ j ∈ p, x ∈ block j
    · obtain ⟨j, hj, hxj⟩ := hex
      rw [group_mem hj hxj] at he
      exact hx ((hp.root_injOn hr hi hj he).symm ▸ hxj)
    · have hix : root i = x := by simpa [group, hex] using he
      exact hx (hix ▸ hr i hi)
  let items : Finset (Σ _ : ι, V) := p.sigma (fun i => common i \ block i)
  let a (e : Σ _ : ι, V) := root e.1
  let b (e : Σ _ : ι, V) := group e.2
  obtain ⟨S, hS⟩ := exists_package_quarter_cut items a b (fun e he =>
    group_ne (mem_sigma.mp he).1 (mem_sdiff.mp (mem_sigma.mp he).2).2)
  let q := p.filter (fun i => root i ∈ S)
  let R := packageRel block common root q
  let good := items.filter (fun e => a e ∈ S ∧ b e ∉ S)
  let inc : Finset (Σ _ : V, V) := univ.sigma (pointNbr R)
  let f (e : Σ _ : ι, V) : Σ _ : V, V := ⟨root e.1, e.2⟩
  have hcount : good.card ≤ inc.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨i,x⟩ he
      obtain ⟨hit, hiS, hxS⟩ := mem_filter.mp he
      obtain ⟨hi, hxi⟩ := mem_sigma.mp hit
      apply mem_sigma.mpr ⟨mem_univ _, mem_pointNbr.mpr ?_⟩
      refine ⟨mem_packagePoints.mpr ?_, i, mem_filter.mpr ⟨hi, hiS⟩, rfl, (mem_sdiff.mp hxi).1⟩
      intro j hj hxj
      obtain ⟨hjp, hjS⟩ := mem_filter.mp hj
      apply hxS
      change group x ∈ S
      rwa [group_mem hjp hxj]
    · rintro ⟨i,x⟩ hi ⟨j,y⟩ hj hij
      have he : root i = root j := congrArg Sigma.fst hij
      have hxy : x = y := congrArg (fun z : Σ _ : V, V => z.2) hij
      have hij' := hp.root_injOn hr (mem_sigma.mp (mem_filter.mp hi).1).1
        (mem_sigma.mp (mem_filter.mp hj).1).1 he
      change i = j at hij'
      cases hij'; cases hxy; rfl
  refine ⟨q, filter_subset _ _, ?_⟩
  have h := hS.trans (Nat.mul_le_mul_left 4 hcount)
  simpa only [items, inc, card_sigma, incidenceCount, R] using h

/-- If there are `p.card` disjoint packages with at least `d` candidate points and
at most `h` reserved vertices each, at least `p.card * (d-h) / 4` incidences remain. -/
theorem exists_package_bank_of_sizes {block common : ι → Finset V} {root : ι → V} {p : Finset ι}
    {h d : ℕ} (hp : IsPackagePacking block p) (hr : ∀ i ∈ p, root i ∈ block i)
    (hsize : ∀ i ∈ p, (block i).card ≤ h) (hd : ∀ i ∈ p, d ≤ (common i).card) :
    ∃ q ⊆ p, p.card * (d - h) ≤ 4 * incidenceCount (packageRel block common root q) := by
  obtain ⟨q, hq, hbank⟩ := exists_package_bank hp hr (common := common)
  refine ⟨q, hq, le_trans (p.card_nsmul_le_sum _ _ ?_) hbank⟩
  intro i hi
  exact (tsub_le_tsub (hd i hi) (hsize i hi)).trans (le_card_sdiff _ _)

/-- The real-density specialization: `|p| ≥ ε n`, candidate sets of size at least
`δ √n`, and `2 h ≤ δ √n` give at least `(ε δ / 8) n √n` usable incidences. -/
theorem exists_package_bank_dense {block common : ι → Finset V} {root : ι → V} {p : Finset ι}
    {h : ℕ} {ε δ : ℝ} (hp : IsPackagePacking block p) (hr : ∀ i ∈ p, root i ∈ block i)
    (hsize : ∀ i ∈ p, (block i).card ≤ h)
    (hpack : ε * Fintype.card V ≤ (p.card : ℝ))
    (hd : ∀ i ∈ p, δ * Real.sqrt (Fintype.card V) ≤ ((common i).card : ℝ))
    (hscale : 2 * (h : ℝ) ≤ δ * Real.sqrt (Fintype.card V)) :
    ∃ q ⊆ p, ε * δ / 8 * Fintype.card V * Real.sqrt (Fintype.card V) ≤
      (incidenceCount (packageRel block common root q) : ℝ) := by
  obtain ⟨q, hq, hbank⟩ := exists_package_bank hp hr (common := common)
  let t := δ * Real.sqrt (Fintype.card V) / 2
  have ht : 0 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hsum : (p.card : ℝ) * t ≤ ∑ i ∈ p, ((common i \ block i).card : ℝ) := by
    rw [← nsmul_eq_mul]
    apply p.card_nsmul_le_sum
    intro i hi
    have hc : ((common i).card : ℝ) ≤ (common i \ block i).card + ((block i).card : ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := common i) (t := block i))
    have hb : ((block i).card : ℝ) ≤ h := by exact_mod_cast hsize i hi
    dsimp [t]
    linarith [hd i hi]
  have hb : (∑ i ∈ p, ((common i \ block i).card : ℝ)) ≤
      4 * (incidenceCount (packageRel block common root q) : ℝ) := by exact_mod_cast hbank
  refine ⟨q, hq, ?_⟩
  have hz := (mul_le_mul_of_nonneg_right hpack ht).trans (hsum.trans hb)
  dsimp [t] at hz
  linarith only [hz]

/-- Convert the one-witness port statistic to ordinary ordered nondegenerate wedges. -/
theorem wedgeMass_one_eq (R : V → V → Prop) :
    wedgeMass R 1 = ∑ l : V, ((pointNbr R l).card ^ 2 - (pointNbr R l).card) := by
  let T (xy : V × V) (l : V) := R xy.1 l ∧ R xy.2 l ∧ xy.1 ≠ xy.2
  have row (x y : V) : (if x ≠ y ∧ 1 ≤ cdeg R x y then cdeg R x y else 0) =
      (univ.filter (T (x,y))).card := by
    by_cases h : x = y
    · simp [T, h]
    have he : univ.filter (T (x,y)) = joint R x y := by ext; simp [T, h]
    rw [he, ← cdeg]
    by_cases hp : 1 ≤ cdeg R x y
    · exact if_pos ⟨h, hp⟩
    · have hz : cdeg R x y = 0 := by omega
      simp [hz]
  have col (l : V) : univ.filter (fun xy => T xy l) = (pointNbr R l).offDiag := by
    ext xy
    simp [T, mem_offDiag]
  calc
    _ = ∑ xy : V × V, (univ.filter (T xy)).card := by
      rw [wedgeMass, Fintype.sum_prod_type]
      exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => row x y))
    _ = ∑ l : V, (univ.filter (fun xy => T xy l)).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow T
    _ = _ := sum_congr rfl (fun l _ => by rw [col, offDiag_card, pow_two])

/-- Cauchy on the line degrees, including the exact diagonal correction. -/
theorem incidenceCount_sq_le (R : V → V → Prop) :
    incidenceCount R ^ 2 ≤ Fintype.card V * (wedgeMass R 1 + incidenceCount R) := by
  rw [wedgeMass_one_eq, incidenceCount, ← sum_add_distrib]
  have he (k : ℕ) : k ^ 2 - k + k = k ^ 2 := by
    cases k with
    | zero => decide
    | succ k => exact Nat.sub_add_cancel (by rw [pow_two]; nlinarith)
  simp_rw [he]
  simpa using (sq_sum_le_card_mul_sum_sq (s := (univ : Finset V))
    (f := fun l => (pointNbr R l).card))

/-- At average line degree at least two the diagonal costs at most half.
In particular `I ≥ c n √n` gives quadratic wedge mass for large `n`. -/
theorem incidenceCount_sq_le_two_mul_wedge (R : V → V → Prop)
    (h : 2 * Fintype.card V ≤ incidenceCount R) :
    incidenceCount R ^ 2 ≤ 2 * Fintype.card V * wedgeMass R 1 := by
  have hdiag := Nat.mul_le_mul_right (incidenceCount R) h
  nlinarith only [incidenceCount_sq_le R, hdiag]

/-- A convenient real-valued version for a wedge-based one-witness skeleton theorem.
There is no loss from reindexing the two sides: `n` here is `Fintype.card V`. -/
theorem wedgeMass_one_of_incidence_density (R : V → V → Prop) {c : ℝ}
    (hlarge : 2 ≤ c * Real.sqrt (Fintype.card V))
    (hdense : c * Fintype.card V * Real.sqrt (Fintype.card V) ≤ (incidenceCount R : ℝ)) :
    c ^ 2 / 2 * (Fintype.card V : ℝ) ^ 2 ≤ (wedgeMass R 1 : ℝ) := by
  let n : ℝ := Fintype.card V
  change 2 ≤ c * Real.sqrt n at hlarge
  change c * n * Real.sqrt n ≤ _ at hdense
  have hn : 0 < n := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) ?_
    intro hz
    norm_num [← hz] at hlarge
  have hav : 2 * n ≤ c * n * Real.sqrt n := by
    simpa only [mul_right_comm c (Real.sqrt n) n] using mul_le_mul_of_nonneg_right hlarge hn.le
  have hN : 2 * Fintype.card V ≤ incidenceCount R := by
    have h := hav.trans hdense
    dsimp only [n] at h
    exact_mod_cast h
  have hsq : (c * n * Real.sqrt n) ^ 2 ≤ (incidenceCount R : ℝ) ^ 2 :=
    pow_le_pow_left₀ ((mul_nonneg (by norm_num) hn.le).trans hav) hdense 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hn.le] at hsq
  have hW : (incidenceCount R : ℝ) ^ 2 ≤ 2 * n * (wedgeMass R 1 : ℝ) := by
    dsimp only [n]
    exact_mod_cast incidenceCount_sq_le_two_mul_wedge R hN
  apply le_of_mul_le_mul_right (a := 2 * n) _ (by positivity)
  change (c ^ 2 / 2 * n ^ 2) * (2 * n) ≤ _
  linarith only [hsq.trans hW]

/-- A one-witness planting implication on the bank relations can be applied directly,
without reindexing labels. The output remembers the records whose blocks were reserved. -/
theorem exists_banked_one_placement {Y X A E : Type*} (T : Layout Y X A E)
    {block common : ι → Finset V} {root : ι → V} {p : Finset ι} {h d M : ℕ}
    (hp : IsPackagePacking block p) (hr : ∀ i ∈ p, root i ∈ block i)
    (hsize : ∀ i ∈ p, (block i).card ≤ h) (hd : ∀ i ∈ p, d ≤ (common i).card)
    (hlarge : 4 * M ≤ p.card * (d - h))
    (hplant : ∀ q ⊆ p, IsPackagePacking block q → M ≤ incidenceCount (packageRel block common root q) →
      Nonempty (Placement T 1 (packageRel block common root q))) :
    ∃ q ⊆ p, IsPackagePacking block q ∧ Nonempty (Placement T 1 (packageRel block common root q)) := by
  obtain ⟨q, hqp, hbank⟩ := exists_package_bank_of_sizes hp hr hsize hd
  have hq := hp.subset (show (q : Set ι) ⊆ p from hqp)
  exact ⟨q, hqp, hq, hplant q hqp hq (Nat.le_of_mul_le_mul_left (hlarge.trans hbank) (by decide))⟩

/-- The finite package lock under an abstract incidence obstruction. In applications
`hstop` follows by planting `S(1)` on `q` and using each line's entire reserved
package to contradict freeness. The edge count is an actual unordered edge loss. -/
theorem exists_package_lock_of_incidence_bound [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (block common : ι → Finset V) (root : ι → V) (h d Δ M : ℕ)
    (hr : ∀ i, root i ∈ block i) (hsize : ∀ i, (block i).card ≤ h)
    (hd : ∀ i, d ≤ (common i).card) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hstop : ∀ q, IsPackagePacking block q → incidenceCount (packageRel block common root q) < M) :
    ∃ p, IsMaximumPackagePacking block p ∧ p.card * (d - h) < 4 * M ∧
      (packageCover block p).card ≤ p.card * h ∧
      G.edgeFinset.card - (packageIsolate G (packageCover block p)).edgeFinset.card ≤ p.card * h * Δ ∧
      ∀ H ≤ packageIsolate G (packageCover block p), ∀ i, ∃ v ∈ block i, ∀ w, ¬ H.Adj v w := by
  obtain ⟨p, hp⟩ := exists_maximum_package_packing block root hr
  obtain ⟨q, hqp, hbank⟩ := exists_package_bank_of_sizes hp.packing (fun i _ => hr i)
    (fun i _ => hsize i) (fun i _ => hd i)
  have hq := hp.packing.subset (show (q : Set ι) ⊆ p from hqp)
  have hZ := packageCover_card_le (p := p) (fun i _ => hsize i)
  refine ⟨p, hp, hbank.trans_lt (Nat.mul_lt_mul_of_pos_left (hstop q hq) (by decide)), hZ, ?_, ?_⟩
  · exact (packageIsolate_edge_loss_le G _ (fun v _ => hΔ v)).trans (Nat.mul_le_mul_right _ hZ)
  · exact fun _ hH => hp.lock (fun i => ⟨root i, hr i⟩) hH

end Banking

#print axioms exists_maximum_package_packing
#print axioms exists_package_bank_dense
#print axioms packageRel_degree_bounds
#print axioms wedgeMass_one_of_incidence_density
#print axioms exists_banked_one_placement
#print axioms exists_package_lock_of_incidence_bound

end E713.Ports
