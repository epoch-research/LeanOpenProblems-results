import Submission.CanonicalGraph

/-!
# The canonical balanced Bukh–Conlon tree

For positive `a < b`, put `k = b-a`.  The graph has core vertices
`0, …, a-1`; a special root at the last vertex; and individually
labelled roots `j : Fin k` at core position `⌊j*a/k⌋`.  In the original
1-based notation these are `1, 1+⌊a/k⌋, …, 1+⌊(k-1)a/k⌋`, plus `a`.
Repeated positions produce the same root-leaf multiplicities as the
Bukh–Conlon densification, as proved in the arithmetic helper module.

Balance below is stated for the **actual** edge finset of a simple graph
and the **actual** set of nonroots.  Empty subsets are allowed as well.
-/

open Finset
open scoped Classical

namespace E571CanonicalTree

open E571CanonicalArithmetic E571CanonicalGraph

/-- Floor-placement map for the `k` labelled, nonspecial rooted leaves. -/
def floorParent {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (j : Fin k) : Fin a :=
  ⟨position a k j.val, position_lt_core ha hk j.isLt⟩

@[simp] lemma floorParent_val {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (j : Fin k) :
    (floorParent ha hk j).val = position a k j.val := rfl

/-- The set of core labels, regarded as a set of natural numbers. -/
noncomputable def coreLabels {a : ℕ} (S : Finset (Fin a)) : Finset ℕ := S.image Fin.val

@[simp] lemma coreLabels_card {a : ℕ} (S : Finset (Fin a)) :
    (coreLabels S).card = S.card := by
  exact Finset.card_image_of_injective _ Fin.val_injective

@[simp] lemma mem_coreLabels {a : ℕ} (S : Finset (Fin a)) (i : Fin a) :
    i.val ∈ coreLabels S ↔ i ∈ S := by
  constructor
  · intro hi
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
    have : j = i := Fin.val_injective he
    simpa [this] using hj
  · intro hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

lemma coreLabels_subset {a : ℕ} (S : Finset (Fin a)) : coreLabels S ⊆ range a := by
  intro n hn
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_range.mpr i.isLt

/-- The graph's run starts are exactly the arithmetic run starts, under the
finite-index-to-natural-number inclusion. -/
lemma starts_image_eq {a : ℕ} (S : Finset (Fin a)) :
    (starts S).image Fin.val = laterStarts a (coreLabels S) := by
  apply Finset.ext
  intro n
  constructor
  · intro hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨_, his, hip, hin⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr i.isLt, (mem_coreLabels S i).mpr his, hip, ?_⟩
    simpa [previous] using (not_congr (mem_coreLabels S (previous i))).mpr hin
  · intro hn
    obtain ⟨hnrange, hs, hp, hprev⟩ := Finset.mem_filter.mp hn
    let i : Fin a := ⟨n, Finset.mem_range.mp hnrange⟩
    have his : i ∈ S := (mem_coreLabels S i).mp hs
    have hin : previous i ∉ S := by
      intro hmem
      apply hprev
      exact (mem_coreLabels S (previous i)).mpr hmem
    refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, his, hp, hin⟩

/-- The graph's hit leaf labels are exactly the arithmetic floor hits. -/
lemma markedHits_image_eq {a k : ℕ} (ha : 0 < a) (hk : 0 < k)
    (S : Finset (Fin a)) :
    (markedHits (floorParent ha hk) S).image Fin.val = hitMarks a k (coreLabels S) := by
  apply Finset.ext
  intro n
  constructor
  · intro hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hjs : floorParent ha hk j ∈ S := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,
      (mem_coreLabels S (floorParent ha hk j)).mpr hjs⟩
  · intro hn
    obtain ⟨hnrange, hs⟩ := Finset.mem_filter.mp hn
    let j : Fin k := ⟨n, Finset.mem_range.mp hnrange⟩
    have hjs : floorParent ha hk j ∈ S := (mem_coreLabels S (floorParent ha hk j)).mp hs
    refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjs⟩

lemma starts_card_eq {a : ℕ} (S : Finset (Fin a)) :
    (starts S).card = (laterStarts a (coreLabels S)).card := by
  have h := congrArg Finset.card (starts_image_eq S)
  rwa [Finset.card_image_of_injective _ Fin.val_injective] at h

lemma markedHits_card_eq {a k : ℕ} (ha : 0 < a) (hk : 0 < k)
    (S : Finset (Fin a)) :
    (markedHits (floorParent ha hk) S).card = (hitMarks a k (coreLabels S)).card := by
  have h := congrArg Finset.card (markedHits_image_eq ha hk S)
  rwa [Finset.card_image_of_injective _ Fin.val_injective] at h

/-- Marks at one core vertex, expressed equally as a graph leaf count or
as the corresponding finite collection of floor-placement indices. -/
lemma markedHits_singleton_card {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (i : Fin a) :
    (markedHits (floorParent ha hk) {i}).card =
      ((range k).filter (fun j => position a k j = i.val)).card := by
  have h := markedHits_card_eq ha hk ({i} : Finset (Fin a))
  simpa [hitMarks, coreLabels] using h

/-- At graph level, replacing `k` by `k+a` adds exactly one rooted neighbor
at every core vertex.  Thus the uniform floor construction realizes the
paper's repeated densification, even though root labels are rearranged. -/
theorem graph_densification {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (i : Fin a) :
    ((roots a (k+a)).filter (fun r =>
      (graph (floorParent ha (show 0 < k+a by omega))).Adj r (Sum.inl i))).card =
    ((roots a k).filter (fun r => (graph (floorParent ha hk)).Adj r (Sum.inl i))).card + 1 := by
  have hk' : 0 < k+a := by omega
  rw [root_neighbors_count ha (floorParent ha hk') i,
    root_neighbors_count ha (floorParent ha hk) i,
    markedHits_singleton_card ha hk' i, markedHits_singleton_card ha hk i]
  have h := densification_multiplicity (k := k) ha hk i.isLt
  omega

@[simp] lemma first_mark_at_zero {a k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    floorParent ha hk ⟨0, hk⟩ = ⟨0, ha⟩ := by
  apply Fin.ext
  simp [floorParent, position]

/-- The balance inequality on the core, for every subset, expressed using the
number of actual graph edges with at least one endpoint in the subset. -/
theorem core_balance {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (S : Finset (Fin a)) :
    (a + k) * S.card ≤
      a * (E571Greedy.incidentEdges (graph (floorParent ha hk)) (coreSet (k := k) S)).card := by
  have harith := floor_placement_subset a k ha hk (coreLabels S) (coreLabels_subset S)
  rw [coreLabels_card, ← markedHits_card_eq ha hk S, ← starts_card_eq S] at harith
  have hgraph := incident_lower_bound (floorParent ha hk) S
  have hmul := Nat.mul_le_mul_left a hgraph
  nlinarith

/-- Canonical tree with `a` nonroot vertices and `b` edges. -/
noncomputable def tree (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    SimpleGraph (Vertex a (b-a)) :=
  graph (floorParent ha (Nat.sub_pos_of_lt hab))

lemma tree_isTree (a b : ℕ) (ha : 0 < a) (hab : a < b) : (tree a b ha hab).IsTree :=
  isTree ha (floorParent ha (Nat.sub_pos_of_lt hab))

/-- The edges induced by nonroot vertices are exactly the core path. -/
theorem tree_core_adjacency (a b : ℕ) (ha : 0 < a) (hab : a < b) (i j : Fin a) :
    (tree a b ha hab).Adj (Sum.inl i) (Sum.inl j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  exact (core_adj_iff (floorParent ha (Nat.sub_pos_of_lt hab)) i j).trans
    SimpleGraph.pathGraph_adj

/-- Each marked root has exactly its specified floor-position core neighbor. -/
theorem tree_marked_adjacency (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (j : Fin (b-a)) (i : Fin a) :
    (tree a b ha hab).Adj (Sum.inr (Sum.inl j)) (Sum.inl i) ↔
      i.val = j.val * a / (b-a) := by
  have h := root_adj_iff ha (floorParent ha (Nat.sub_pos_of_lt hab))
    (Sum.inl j : Root (b-a)) (Sum.inl i)
  simpa [tree, rootParent, Fin.ext_iff, position] using h

/-- The special rooted leaf is attached exactly to the last core vertex. -/
theorem tree_last_adjacency (a b : ℕ) (ha : 0 < a) (hab : a < b) (i : Fin a) :
    (tree a b ha hab).Adj (Sum.inr (Sum.inr ())) (Sum.inl i) ↔ i.val = a-1 := by
  have h := root_adj_iff ha (floorParent ha (Nat.sub_pos_of_lt hab))
    (Sum.inr () : Root (b-a)) (Sum.inl i)
  simpa [tree, rootParent, Fin.ext_iff, last] using h

lemma tree_edge_count (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    (tree a b ha hab).edgeFinset.card = b := by
  change (graph (floorParent ha (Nat.sub_pos_of_lt hab))).edgeFinset.card = b
  rw [edge_count]
  omega

lemma tree_vertex_count (a b : ℕ) (_ha : 0 < a) (hab : a < b) :
    Fintype.card (Vertex a (b-a)) = b + 1 := by
  rw [vertex_count]
  omega

lemma tree_roots_count (a b : ℕ) : (roots a (b-a)).card = b-a+1 := roots_card _ _
lemma tree_nonroots_count (a b : ℕ) : (nonroots a (b-a)).card = a := nonroots_card _ _

/-- Full graph balance in the cross-multiplied form used by the other
rooted-graph infrastructure. -/
theorem tree_balance (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (T : Finset (Vertex a (b-a))) (hT : T ⊆ nonroots a (b-a)) :
    b * T.card ≤ a * (E571Greedy.incidentEdges (tree a b ha hab) T).card := by
  let S : Finset (Fin a) := univ.filter fun i => (Sum.inl i : Vertex a (b-a)) ∈ T
  have hTS : coreSet (k := b-a) S = T := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hi).2
    · intro v hv
      have hcore := hT hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hcore
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hv⟩
  have hcard : S.card = T.card := by
    rw [← hTS, coreSet_card]
  have hbal := core_balance ha (Nat.sub_pos_of_lt hab) S
  rw [hTS, hcard] at hbal
  have hb : a + (b-a) = b := by omega
  rw [hb] at hbal
  exact hbal

/-- The reusable incidence finset is exactly the literal graph-edge filter:
its members are edges with an endpoint in `S`. -/
theorem incidentEdges_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    E571Greedy.incidentEdges G S = G.edgeFinset.filter (fun e => ∃ v ∈ S, v ∈ e) := by
  apply Finset.ext
  intro e
  rw [E571Greedy.mem_incidentEdges_iff, Finset.mem_filter]

/-- Incidence is preserved by an injective relabelling of graph vertices. -/
theorem incidentEdges_map {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (f : V ↪ W) (S : Finset V) :
    E571Greedy.incidentEdges (G.map f) (S.image f) =
      (E571Greedy.incidentEdges G S).image (Sym2.map f) := by
  have hmeet (e : Sym2 V) :
      (∃ w ∈ S.image f, w ∈ Sym2.map f e) ↔ ∃ v ∈ S, v ∈ e := by
    constructor
    · rintro ⟨w, hw, hwe⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨x, hx, he⟩ := Sym2.mem_map.mp hwe
      have : x = v := f.injective he
      subst x
      exact ⟨v, hv, hx⟩
    · rintro ⟨v, hv, hve⟩
      exact ⟨f v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, Sym2.mem_map.mpr ⟨v, hve, rfl⟩⟩
  let : DecidableRel (G.map f).Adj := fun _ _ => Classical.propDecidable _
  apply Finset.ext
  intro e
  rw [E571Greedy.mem_incidentEdges_iff, Finset.mem_image]
  constructor
  · rintro ⟨he, w, hw, hwe⟩
    have he' := SimpleGraph.mem_edgeFinset.mp he
    rw [SimpleGraph.edgeSet_map f G] at he'
    obtain ⟨e₀, he₀, heq⟩ := he'
    change Sym2.map f e₀ = e at heq
    subst e
    have hm := (hmeet e₀).mp ⟨w, hw, hwe⟩
    refine ⟨e₀, (E571Greedy.mem_incidentEdges_iff _ _ _).mpr ?_, rfl⟩
    exact ⟨SimpleGraph.mem_edgeFinset.mpr he₀, hm⟩
  · rintro ⟨e₀, he₀, rfl⟩
    obtain ⟨heG, v, hv, hve⟩ := (E571Greedy.mem_incidentEdges_iff _ _ _).mp he₀
    refine ⟨?_, (hmeet e₀).mpr ⟨v, hv, hve⟩⟩
    apply SimpleGraph.mem_edgeFinset.mpr
    rw [SimpleGraph.edgeSet_map f G]
    exact ⟨e₀, SimpleGraph.mem_edgeFinset.mp heG, rfl⟩

/-- Rooted balance is invariant under relabelling by a finite equivalence. -/
theorem balancedDensity_map {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) (U : Finset V) (e : V ≃ W)
    (hbal : E571Greedy.BalancedDensity G U) :
    E571Greedy.BalancedDensity (G.map e.toEmbedding) (U.image e) := by
  let : DecidableRel (G.map e.toEmbedding).Adj := fun _ _ => Classical.propDecidable _
  intro S hS
  let T : Finset V := S.image e.symm
  have hTU : T ⊆ U := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (hS hw)
    simpa [← he] using hv
  have hTS : T.image e = S := by
    dsimp [T]
    rw [Finset.image_image]
    simp [Function.comp_def]
  have hTcard : T.card = S.card := Finset.card_image_of_injective _ e.symm.injective
  have hUcard : (U.image e).card = U.card := Finset.card_image_of_injective _ e.injective
  have hGcard : (G.map e.toEmbedding).edgeFinset.card = G.edgeFinset.card :=
    (SimpleGraph.Iso.map e G).card_edgeFinset_eq.symm
  have hEcard : (E571Greedy.incidentEdges (G.map e.toEmbedding) S).card =
      (E571Greedy.incidentEdges G T).card := by
    have hmap := congrArg Finset.card (incidentEdges_map G e.toEmbedding T)
    have hTS' : T.image e.toEmbedding = S := hTS
    rw [hTS', Finset.card_image_of_injective _ (Sym2.map.injective e.toEmbedding.injective)] at hmap
    exact hmap
  rw [hGcard, hUcard, hEcard, ← hTcard]
  exact hbal T hTU

/-- Bijections carry finite-set complements to complements. -/
theorem image_compl_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) (S : Finset V) :
    (Sᶜ).image e = (S.image e)ᶜ := by
  have hm (T : Finset V) (v : V) : e v ∈ T.image e ↔ v ∈ T := by
    constructor
    · intro hv
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hv
      have : u = v := e.injective he
      simpa [this] using hu
    · intro hv
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  apply Finset.ext
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [hm, Finset.mem_compl, Finset.mem_compl, hm]

/-- Explicit graph-edge-filter form of balance, with no hidden numerical
incidence function. -/
theorem tree_balance_edge_filter (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (S : Finset (Vertex a (b-a))) (hS : S ⊆ nonroots a (b-a)) :
    b * S.card ≤ a * ((tree a b ha hab).edgeFinset.filter
      (fun e => ∃ v ∈ S, v ∈ e)).card := by
  rw [← incidentEdges_eq_filter]
  exact tree_balance a b ha hab S hS

/-- Compatibility with the reusable balanced-rooted-graph API. -/
theorem tree_balancedDensity (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    E571Greedy.BalancedDensity (tree a b ha hab) (nonroots a (b-a)) := by
  intro S hS
  rw [tree_edge_count, nonroots_card]
  exact tree_balance a b ha hab S hS

/-- The same balance inequality in the rational density notation. -/
theorem tree_balance_rational (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (T : Finset (Vertex a (b-a))) (hT : T ⊆ nonroots a (b-a)) :
    ((b : ℚ) / a) * T.card ≤
      (E571Greedy.incidentEdges (tree a b ha hab) T).card := by
  have hnat := tree_balance a b ha hab T hT
  have hq : (b : ℚ) * (T.card : ℚ) ≤
      (a : ℚ) * ((E571Greedy.incidentEdges (tree a b ha hab) T).card : ℚ) := by
    exact_mod_cast hnat
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  rw [div_mul_eq_mul_div, div_le_iff₀ ha']
  nlinarith

/-- Density of every nonempty nonroot set is at least the tree density. -/
theorem tree_density_le_incident_density (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (T : Finset (Vertex a (b-a))) (hT : T ⊆ nonroots a (b-a)) (hne : T.Nonempty) :
    (b : ℚ) / a ≤ (E571Greedy.incidentEdges (tree a b ha hab) T).card / (T.card : ℚ) := by
  have ht : (0 : ℚ) < T.card := by exact_mod_cast Finset.card_pos.mpr hne
  apply (le_div_iff₀ ht).2
  exact tree_balance_rational a b ha hab T hT

/-- Every rational in `(1,2)` has the required positive natural parameters. -/
theorem rational_parameters (α : ℚ) (hα₁ : 1 < α) (hα₂ : α < 2) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ 2 - (a : ℚ) / b = α := by
  let q : ℚ := 2 - α
  have hqpos : 0 < q := by dsimp [q]; linarith
  have hqone : q < 1 := by dsimp [q]; linarith
  have hnpos : 0 < q.num := Rat.num_pos.mpr hqpos
  let a : ℕ := q.num.natAbs
  let b : ℕ := q.den
  have hcast : (a : ℤ) = q.num := Int.natAbs_of_nonneg hnpos.le
  have ha : 0 < a := by
    have h : (0 : ℤ) < a := by rw [hcast]; exact hnpos
    exact_mod_cast h
  have hb : (0 : ℚ) < b := by exact_mod_cast q.den_pos
  have hcastQ : (a : ℚ) = (q.num : ℚ) := by exact_mod_cast hcast
  have hfrac : (a : ℚ) / b = q := by
    rw [hcastQ]
    exact Rat.num_div_den q
  have habQ : (a : ℚ) < b := (div_lt_one₀ hb).mp (hfrac ▸ hqone)
  have hab : a < b := by exact_mod_cast habQ
  refine ⟨a, b, ha, hab, ?_⟩
  rw [hfrac]
  dsimp [q]
  ring

/-- For the canonical tree, every edge meets its nonroot set. -/
theorem tree_all_edges_incident (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    E571Greedy.incidentEdges (tree a b ha hab) (nonroots a (b-a)) =
      (tree a b ha hab).edgeFinset :=
  all_edges_meet_nonroots (floorParent ha (Nat.sub_pos_of_lt hab))

/-- Every chosen root really has degree one in the canonical graph. -/
theorem tree_root_degree (a b : ℕ) (ha : 0 < a) (hab : a < b)
    (v : Vertex a (b-a)) (hv : v ∈ roots a (b-a)) :
    (tree a b ha hab).degree v = 1 := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
  exact root_degree_one ha (floorParent ha (Nat.sub_pos_of_lt hab)) r

/-- The canonical construction gives every rational exponent in `(1,2)`.
All sets and counts here refer to the explicit finite simple graph; in
particular, the inequality ranges over *every* set of nonroot vertices and
counts graph edges having at least one endpoint in that set. -/
theorem exists_balanced_rooted_tree (α : ℚ) (hα₁ : 1 < α) (hα₂ : α < 2) :
    ∃ (a b : ℕ) (ha : 0 < a) (hab : a < b),
      (tree a b ha hab).IsTree ∧
      (tree a b ha hab).IsIndepSet (roots a (b-a) : Set (Vertex a (b-a))) ∧
      (roots a (b-a))ᶜ = nonroots a (b-a) ∧
      (∀ v ∈ roots a (b-a), (tree a b ha hab).degree v = 1) ∧
      Fintype.card (Vertex a (b-a)) = b + 1 ∧
      (nonroots a (b-a)).card = a ∧
      (roots a (b-a)).card = b-a+1 ∧
      (tree a b ha hab).edgeFinset.card = b ∧
      (∀ S ⊆ nonroots a (b-a),
        b * S.card ≤ a * ((tree a b ha hab).edgeFinset.filter
          (fun e => ∃ v ∈ S, v ∈ e)).card) ∧
      2 - (a : ℚ) / b = α := by
  obtain ⟨a, b, ha, hab, hα⟩ := rational_parameters α hα₁ hα₂
  refine ⟨a, b, ha, hab, tree_isTree a b ha hab, ?_, roots_compl_nonroots a (b-a),
    tree_root_degree a b ha hab, tree_vertex_count a b ha hab,
    tree_nonroots_count a b, tree_roots_count a b, tree_edge_count a b ha hab, ?_, hα⟩
  · exact roots_independent (floorParent ha (Nat.sub_pos_of_lt hab))
  · exact tree_balance_edge_filter a b ha hab

/-- A version on `Fin (b+1)`, convenient for finite extremal-graph APIs. -/
theorem balanced_tree_on_fin_of_params (a b : ℕ) (ha : 0 < a) (hab : a < b) :
    ∃ (G : SimpleGraph (Fin (b+1))) (R : Finset (Fin (b+1))),
      G.IsTree ∧ G.IsIndepSet (R : Set (Fin (b+1))) ∧
      R.card = b-a+1 ∧ Rᶜ.card = a ∧ G.edgeFinset.card = b ∧
      (∀ v ∈ R, G.degree v = 1) ∧
      (∀ S ⊆ Rᶜ, b * S.card ≤ a *
        (G.edgeFinset.filter (fun e => ∃ v ∈ S, v ∈ e)).card) := by
  let G₀ := tree a b ha hab
  let e : Vertex a (b-a) ≃ Fin (b+1) :=
    Fintype.equivFinOfCardEq (tree_vertex_count a b ha hab)
  let G : SimpleGraph (Fin (b+1)) := G₀.map e.toEmbedding
  let R₀ := roots a (b-a)
  let U₀ := nonroots a (b-a)
  let R : Finset (Fin (b+1)) := R₀.image e
  let U : Finset (Fin (b+1)) := U₀.image e
  let : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  let iso : G₀ ≃g G := SimpleGraph.Iso.map e G₀
  have htree : G.IsTree := iso.isTree_iff.mp (tree_isTree a b ha hab)
  have hind : G.IsIndepSet (R : Set (Fin (b+1))) := by
    intro x hx y hy hne hadj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hne' : u ≠ v := by
      intro huv
      exact hne (congrArg e huv)
    have hadj' : G₀.Adj u v := iso.map_adj_iff.mp hadj
    exact (roots_independent (floorParent ha (Nat.sub_pos_of_lt hab))) hu hv hne' hadj'
  have hRcard : R.card = b-a+1 := by
    dsimp [R, R₀]
    rw [Finset.card_image_of_injective _ e.injective, roots_card]
  have hcompl : Rᶜ = U := by
    dsimp [R, R₀, U, U₀]
    rw [← image_compl_equiv, roots_compl_nonroots]
  have hUcard : U.card = a := by
    dsimp [U, U₀]
    rw [Finset.card_image_of_injective _ e.injective, nonroots_card]
  have hedges : G.edgeFinset.card = b := by
    calc
      _ = G₀.edgeFinset.card := iso.card_edgeFinset_eq.symm
      _ = b := tree_edge_count a b ha hab
  have hdegree : ∀ v ∈ R, G.degree v = 1 := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    change G.degree (iso u) = 1
    rw [iso.degree_eq u]
    exact tree_root_degree a b ha hab u hu
  have hbalanced : E571Greedy.BalancedDensity G U :=
    balancedDensity_map G₀ U₀ e (tree_balancedDensity a b ha hab)
  refine ⟨G, R, htree, hind, hRcard, ?_, hedges, hdegree, ?_⟩
  · rw [hcompl, hUcard]
  · intro S hS
    have hSU : S ⊆ U := by simpa only [hcompl] using hS
    have hh := hbalanced S hSU
    rw [hedges, hUcard] at hh
    apply hh.trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro ed hed
    have hi := (E571Greedy.mem_incidentEdges_iff G S ed).mp hed
    apply Finset.mem_filter.mpr
    refine ⟨?_, hi.2⟩
    apply SimpleGraph.mem_edgeFinset.mpr
    exact SimpleGraph.mem_edgeFinset.mp hi.1

/-- Fully abstract finite-labelled formulation of the existence theorem. -/
theorem exists_balanced_rooted_tree_on_fin (α : ℚ) (hα₁ : 1 < α) (hα₂ : α < 2) :
    ∃ (a b : ℕ) (G : SimpleGraph (Fin (b+1))) (R : Finset (Fin (b+1))),
      0 < a ∧ a < b ∧ 2 - (a : ℚ) / b = α ∧
      G.IsTree ∧ G.IsIndepSet (R : Set (Fin (b+1))) ∧
      R.card = b-a+1 ∧ Rᶜ.card = a ∧ G.edgeFinset.card = b ∧
      (∀ v ∈ R, G.degree v = 1) ∧
      (∀ S ⊆ Rᶜ, b * S.card ≤ a *
        (G.edgeFinset.filter (fun e => ∃ v ∈ S, v ∈ e)).card) := by
  obtain ⟨a, b, ha, hab, hα⟩ := rational_parameters α hα₁ hα₂
  obtain ⟨G, R, hG⟩ := balanced_tree_on_fin_of_params a b ha hab
  exact ⟨a, b, G, R, ha, hab, hα, hG⟩

end E571CanonicalTree

-- Axiom audit for the arithmetic, incidence, tree, densification, and
-- rational-exponent theorems.  None of these depends on the original spec.
#print axioms E571CanonicalArithmetic.floor_placement_subset
#print axioms E571CanonicalArithmetic.densification_multiplicity
#print axioms E571CanonicalGraph.isTree
#print axioms E571CanonicalGraph.root_adj_iff
#print axioms E571CanonicalTree.incidentEdges_map
#print axioms E571CanonicalTree.graph_densification
#print axioms E571CanonicalTree.tree_balance_edge_filter
#print axioms E571CanonicalTree.tree_balancedDensity
#print axioms E571CanonicalTree.tree_density_le_incident_density
#print axioms E571CanonicalTree.exists_balanced_rooted_tree
#print axioms E571CanonicalTree.exists_balanced_rooted_tree_on_fin
