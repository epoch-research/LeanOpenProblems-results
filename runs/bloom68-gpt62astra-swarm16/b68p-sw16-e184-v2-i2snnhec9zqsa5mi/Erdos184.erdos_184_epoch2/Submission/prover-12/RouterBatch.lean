import Submission.Router

/-! # Simultaneous routing of short paths in batches

Path requests are assigned a batch label. Globally, their selected paths are edge disjoint
and have controlled degree at every vertex. Within each batch, a path's interior avoids every
other path's support. The scheduling lemma only needs a primitive for selecting a single path
after a bounded number of vertices and a bounded degree of edges have been forbidden.
-/

namespace EGConnect

open Finset SimpleGraph
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

universe u v w
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I] {L : Type w}

/-- Vertices of the path other than its ends. -/
noncomputable def inside {G : SimpleGraph V} {a b : V} (p : G.Walk a b) : Finset V :=
  p.support.toFinset \ {a,b}

@[simp] lemma mem_inside {G : SimpleGraph V} {a b z : V} {p : G.Walk a b} :
    z ∈ inside p ↔ z ∈ p.support ∧ z ≠ a ∧ z ≠ b := by
  classical
  simp [inside, Finset.mem_sdiff, not_or]

/-- Union of the ambient edge sets of a family of paths, treated as a simple graph. -/
noncomputable def usedBy {G : SimpleGraph V} {a b : I → V} (S : Finset I)
    (p : ∀ i, G.Walk (a i) (b i)) : SimpleGraph V := S.sup (fun i ↦ (p i).toSubgraph.spanningCoe)

/-- The requests incident to `v` as an endpoint. -/
noncomputable def endsAt (a b : I → V) (v : V) : Finset I := univ.filter (fun i ↦ v=a i ∨ v=b i)

/-- The requests of the same batch as request `i`. -/
noncomputable def batchOf (col : I → L) (i : I) : Finset I := univ.filter (fun j ↦ col j = col i)

/-- The already chosen paths with `v` in the interior. -/
noncomputable def hits {G : SimpleGraph V} {a b : I → V} (S : Finset I)
    (p : ∀ i, G.Walk (a i) (b i)) (v : V) : Finset I := S.filter (fun i ↦ v ∈ inside (p i))

lemma path_edge_bound {G : SimpleGraph V} {a b : V} {p : G.Walk a b} (hp : p.IsPath) (v : V) :
    p.toSubgraph.spanningCoe.degree v ≤ 2 := by
  classical
  by_cases hv : v ∈ p.support
  · rw [Subgraph.degree_spanningCoe, ← Subgraph.finset_card_neighborSet_eq_degree,
      ← Set.ncard_eq_toFinset_card']
    by_cases hnil : p.Nil
    · cases hnil; simp
    by_cases ha : v=a
    · subst v; rw [hp.neighborSet_toSubgraph_startpoint hnil]; simp
    by_cases hb : v=b
    · subst v; rw [hp.neighborSet_toSubgraph_endpoint hnil]; simp
    obtain ⟨i, heq, hi⟩ := p.mem_support_iff_exists_getVert.mp hv
    have hnot : i ≠ 0 := by rintro rfl; simp_all
    have hlt : i < p.length := by
      exact lt_of_le_of_ne hi (fun h ↦ hb (by simpa [h] using heq.symm))
    rw [← heq, hp.ncard_neighborSet_toSubgraph_internal_eq_two hnot hlt]
  · have hv' : v ∉ p.toSubgraph.verts := mt p.mem_verts_toSubgraph.mp hv
    rw [Subgraph.degree_spanningCoe, Subgraph.degree_of_notMem_verts hv']; exact Nat.zero_le _

private lemma deg_sup_le (G H : SimpleGraph V) (v : V) :
    (G ⊔ H).degree v ≤ G.degree v + H.degree v := by
  classical
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sup]; exact Finset.card_union_le ..

private lemma used_degree_aux {G : SimpleGraph V} {a b : I → V}
    (p : ∀ i, G.Walk (a i) (b i)) (S : Finset I) (h : ∀ i∈S, (p i).IsPath) (v : V) :
    (usedBy S p).degree v ≤ 2*(S.filter (fun i ↦ v ∈ (p i).support)).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hzero : usedBy (∅ : Finset I) p = ⊥ := Finset.sup_empty
    simp [hzero, SimpleGraph.degree]
  | insert i S hi ih =>
    have hp := h i (Finset.mem_insert_self ..)
    have hle := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have heq : usedBy (insert i S) p = (p i).toSubgraph.spanningCoe ⊔ usedBy S p := Finset.sup_insert
    rw [heq]
    have h' := deg_sup_le (p i).toSubgraph.spanningCoe (usedBy S p) v
    by_cases hv : v ∈ (p i).support
    · have hcount : i ∉ S.filter (fun j ↦ v ∈ (p j).support) := by simp [hi]
      simp only [Finset.filter_insert, hv, ↓reduceIte, Finset.card_insert_of_notMem hcount]
      have hb := path_edge_bound hp v
      have h'' : ((p i).toSubgraph.spanningCoe ⊔ usedBy S p).degree v ≤ 2*((S.filter (fun j ↦ v ∈ (p j).support)).card + 1) := by
        exact h'.trans (by omega)
      convert! h'' using 2
    · have hn : v ∉ (p i).toSubgraph.verts := mt (p i).mem_verts_toSubgraph.mp hv
      rw [Subgraph.degree_spanningCoe, Subgraph.degree_of_notMem_verts hn, zero_add] at h'
      simp only [Finset.filter_insert, hv, ↓reduceIte]; convert! h'.trans hle using 2

lemma used_degree_le {G : SimpleGraph V} {a b : I → V}
    (p : ∀ i, G.Walk (a i) (b i)) (S : Finset I) (h : ∀ i∈S, (p i).IsPath) (v : V) :
    (usedBy S p).degree v ≤ 2*((hits S p v).card+(endsAt a b v).card) := by
  classical
  apply (used_degree_aux p S h v).trans
  apply Nat.mul_le_mul_left
  apply (Finset.card_le_card (t := hits S p v ∪ endsAt a b v) ?_).trans (Finset.card_union_le ..)
  intro i hi
  obtain ⟨hS, hs⟩ := Finset.mem_filter.mp hi
  simp only [hits, endsAt, Finset.mem_union, Finset.mem_filter, hS, true_and, Finset.mem_univ, mem_inside, hs]
  tauto

private lemma hc_sum {G : SimpleGraph V} {a b : I → V}
    (p : ∀ i, G.Walk (a i) (b i)) (S : Finset I) {len : ℕ} (h : ∀ i∈S, (p i).length≤len) :
    ∑ v, (hits S p v).card ≤ Fintype.card I * (len+1) := by
  classical
  have eq : (∑ v, (hits S p v).card) = ∑ i ∈ S, (inside (p i)).card := by
    simp only [hits, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_filter]
    congr 1
    ext; simp
  rw [eq]
  suffices hle : ∑ i ∈ S, (inside (p i)).card ≤ S.card * (len+1) by
    exact hle.trans (Nat.mul_le_mul_right _ S.card_le_univ)
  apply (Finset.sum_le_sum (g := fun _ ↦ len+1) ?_).trans_eq (by simp)
  · intro i hi
    exact (Finset.card_le_card (Finset.sdiff_subset (s := (p i).support.toFinset))).trans
      ((List.toFinset_card_le _).trans (by rw [Walk.length_support]; exact Nat.succ_le_succ (h i hi)))


lemma edgeSet_le_used {G : SimpleGraph V} {a b : I → V} {S : Finset I}
    (p : ∀ i, G.Walk (a i) (b i)) {i : I} (hi : i ∈ S) : (p i).edgeSet ⊆ (usedBy S p).edgeSet := by
  rw [← Walk.edgeSet_toSubgraph, ← Subgraph.edgeSet_spanningCoe]
  exact SimpleGraph.edgeSet_mono (Finset.le_sup (f := fun j ↦ (p j).toSubgraph.spanningCoe) hi)

private lemma hot_bound {G : SimpleGraph V} {a b : I → V} (S : Finset I)
    (p : ∀ i, G.Walk (a i) (b i)) (R len N : ℕ) (hR : 0<R)
    (h : ∀ i∈S, (p i).length≤len) (hN : Fintype.card I * (len+1) ≤ R*N) :
    (univ.filter (fun v : V ↦ R ≤ (hits S p v).card)).card ≤ N := by
  classical
  let T := univ.filter (fun v : V ↦ R ≤ (hits S p v).card)
  apply (Nat.mul_le_mul_right_iff hR).mp
  calc
    _ = ∑ _v ∈ T, R := (Finset.sum_const_nat (fun _ _ ↦ rfl)).symm
    _ ≤ _ := Finset.sum_le_sum (fun v hv ↦ (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ v, (hits S p v).card := Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
    _ ≤ N*R := (hc_sum p S h).trans (hN.trans_eq (Nat.mul_comm ..))

private lemma hits_congr {G : SimpleGraph V} {a b : I → V} (S : Finset I)
    {p q : ∀ i, G.Walk (a i) (b i)} (e : ∀ i∈S, p i = q i) (v : V) : hits S p v = hits S q v :=
  Finset.filter_congr (by intro i hi; rw [e i hi])

/-- Invariant (and output) of the greedy port router, covering chosen requests in `S`.
`allowed i` can for example include only the reserve vertices assigned to the request. -/
structure Scheduled {G : SimpleGraph V} {a b : I → V} (col : I → L) (S : Finset I)
    (allowed : I → Set V) (len R : ℕ) (p : ∀ i, G.Walk (a i) (b i)) : Prop where
  path : ∀ i∈S, (p i).IsPath
  length : ∀ i∈S, (p i).length ≤ len
  allow : ∀ i∈S, ∀ v ∈ inside (p i), v ∈ allowed i
  edgedis : ∀ i∈S, ∀ j∈S, i ≠ j → Disjoint (p i).edgeSet (p j).edgeSet
  intdis : ∀ i∈S, ∀ j∈S, i ≠ j → col i = col j → Disjoint (inside (p i)) (inside (p j))
  avoid : ∀ i∈S, ∀ j, col i = col j → ∀ v ∈ inside (p i), v ≠ a j ∧ v ≠ b j
  load : ∀ v, (hits S p v).card ≤ R

lemma Scheduled.congr_on {G : SimpleGraph V} {a b : I → V} {col : I → L} {S : Finset I}
    {allowed : I → Set V} {len R : ℕ} {p q : ∀ i, G.Walk (a i) (b i)}
    (s : Scheduled col S allowed len R p) (e : ∀ i∈S, p i = q i) : Scheduled col S allowed len R q :=
  ⟨fun i hi ↦ e i hi ▸ s.path i hi, fun i hi ↦ e i hi ▸ s.length i hi,
    fun i hi ↦ e i hi ▸ s.allow i hi, fun i hi j hj ↦ e i hi ▸ e j hj ▸ s.edgedis i hi j hj,
    fun i hi j hj ↦ e i hi ▸ e j hj ▸ s.intdis i hi j hj, fun i hi ↦ e i hi ▸ s.avoid i hi,
    fun v ↦ (hits_congr S e v) ▸ s.load v⟩

/-- Select paths for all requests. The interface `provide` removes previously used edges and
current forbidden vertices. A batch with repeated endpoints is allowed: the *interiors* of its
paths are mutually disjoint and avoid all its endpoints. -/
theorem schedule_paths {G : SimpleGraph V} {a b : I → V} (col : I → L) (allowed : I → Set V)
    (len R N D M : ℕ) (hR : 0 < R) (hN : Fintype.card I*(len+1) ≤ R*N)
    (hD : ∀ v, (endsAt a b v).card ≤ D) (hM : ∀ i, (batchOf col i).card ≤ M)
    (provide : ∀ i (used : SimpleGraph V) (X : Finset V), (∀ v, used.degree v ≤ 2*(R+D)) →
      X.card ≤ N + M*(len+3) → a i ∉ X → b i ∉ X →
      ∃ p : (G \ used).Walk (a i) (b i), p.IsPath ∧ p.length ≤ len ∧
        (∀ v∈p.support, v ∉ X) ∧ (∀ v∈inside p, v ∈ allowed i)) :
    ∃ p : ∀ i, G.Walk (a i) (b i), Scheduled col univ allowed len R p ∧
      (∀ v, (usedBy univ p).degree v ≤ 2*(R+D)) := by
  classical
  have build : ∀ S : Finset I, ∃ p : ∀ i, G.Walk (a i) (b i), Scheduled col S allowed len R p := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      have init (i : I) : ∃ w : (G \ ⊥).Walk (a i) (b i), w.IsPath := by
        obtain ⟨w,hp,_⟩ := provide i ⊥ ∅ (by simp [SimpleGraph.degree]) (by simp) (by simp) (by simp)
        exact ⟨w,hp⟩
      choose p h using init
      refine ⟨fun i ↦ (p i).mapLe sdiff_le, ?_⟩
      constructor <;> simp [hits]
    | insert i S hi ih =>
      obtain ⟨p,old⟩ := ih
      let T := usedBy S p
      have dT (v : V) : T.degree v ≤ 2*(R+D) := (used_degree_le p S old.path v).trans
        (Nat.mul_le_mul_left _ (Nat.add_le_add (old.load v) (hD v)))
      let hot := univ.filter (fun v : V ↦ R ≤ (hits S p v).card)
      let group := batchOf col i
      let terminals := group.biUnion (fun j ↦ ({a j,b j} : Finset V))
      let past := (S ∩ group).biUnion (fun j ↦ inside (p j))
      let X := (hot ∪ terminals ∪ past) \ {a i,b i}
      have ht : terminals.card ≤ group.card * 2 := Finset.card_biUnion_le_card_mul _ _ _
        (fun j _ ↦ (Finset.card_insert_le (a j) {b j}).trans_eq (by simp))
      have hpc : past.card ≤ group.card*(len+1) := by
        apply (Finset.card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right))
        intro j hj
        exact (Finset.card_le_card (show inside (p j) ⊆ (p j).support.toFinset from Finset.sdiff_subset)).trans
          ((List.toFinset_card_le _).trans (by rw [Walk.length_support]; exact Nat.succ_le_succ (old.length j (Finset.mem_inter.mp hj).1)))
      have hX : X.card ≤ N + M*(len+3) := by
        have hhot := hot_bound S p R len N hR old.length hN
        change hot.card ≤ N at hhot
        have := Finset.card_union_le hot terminals
        have := Finset.card_union_le (hot ∪ terminals) past
        have := Finset.card_le_card (show X ⊆ hot ∪ terminals ∪ past from Finset.sdiff_subset)
        have := Nat.mul_le_mul_right (len+3) (show group.card ≤ M from hM _)
        nlinarith
      obtain ⟨w, hw, hl, hf, ha⟩ := provide i T X dT hX (by simp [X]) (by simp [X])
      let f : ∀ j, G.Walk (a j) (b j) := Function.update p i (w.mapLe sdiff_le)
      have ff : f i = w.mapLe sdiff_le := Function.update_self ..
      have same : ∀ j∈S, p j = f j := by
        intro j hj
        have hji : j ≠ i := fun heq ↦ hi (heq ▸ hj)
        exact (Function.update_of_ne hji ..).symm
      have hSame := old.congr_on same
      have hs : (f i).support = w.support := by rw [ff]; exact Walk.support_mapLe_eq_support ..
      have hInside : inside (f i) = inside w := by simp only [inside, hs]
      have good (z : V) (hz : z ∈ inside (f i)) : z ∉ hot ∪ terminals ∪ past := by
        rw [hInside, mem_inside] at hz
        intro h
        exact hf z hz.1 (Finset.mem_sdiff.mpr ⟨h, by simpa using hz.2⟩)
      have edgesPrev : ∀ j ∈ S, Disjoint (f i).edgeSet (f j).edgeSet := by
        intro j hj
        rw [ff, Walk.edgeSet_mapLe_eq_edgeSet, ← same j hj]
        apply Set.disjoint_left.mpr
        intro e he hej
        have hU : e ∈ T.edgeSet := edgeSet_le_used p hj hej
        have hW := w.edges_subset_edgeSet he
        rw [edgeSet_sdiff] at hW; exact hW.2 hU
      have intPrev : ∀ j∈S, col i = col j → Disjoint (inside (f i)) (inside (f j)) := by
        intro j hj hcol
        rw [← same j hj]
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        exact good _ hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,
          Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol.symm⟩⟩, hz'⟩))
      refine ⟨f, ?_⟩
      constructor
      · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [ff, Walk.isPath_mapLe]; exact hw
        · exact hSame.path j hj
      · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa [ff, Walk.length_mapLe] using hl
        · exact hSame.length j hj
      · intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa only [hInside] using ha
        · exact hSame.allow j hj
      · intro k hk j hj hn
        rcases Finset.mem_insert.mp hk with rfl | hkS <;> rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact (hn rfl).elim
        · exact edgesPrev _ hjS
        · exact (edgesPrev _ hkS).symm
        · exact hSame.edgedis _ hkS _ hjS hn
      · intro k hk j hj hn he
        rcases Finset.mem_insert.mp hk with rfl | hkS <;> rcases Finset.mem_insert.mp hj with rfl | hjS
        · exact (hn rfl).elim
        · exact intPrev _ hjS he
        · exact (intPrev _ hkS he.symm).symm
        · exact hSame.intdis _ hkS _ hjS hn he
      · intro k hk j he
        rcases Finset.mem_insert.mp hk with rfl | hk
        · intro z hz
          have hn : z ∉ ({a j,b j} : Finset V) := fun h ↦ good _ hz (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩, h⟩)))
          simpa using hn
        · exact hSame.avoid _ hk j he
      · intro v
        change (Finset.filter _ (insert i S)).card ≤ R
        rw [Finset.filter_insert]
        by_cases hv : v ∈ inside (f i)
        · simp only [hv, if_true]
          have hlt : ¬ R ≤ (hits S p v).card := fun h ↦ good _ hv (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
          rw [hits_congr S same] at hlt
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt (lt_of_not_ge hlt))
        · simp only [hv, if_false]
          convert! hSame.load v using 3
  obtain ⟨p,h⟩ := build univ
  exact ⟨p, h, fun v ↦ (used_degree_le p univ h.path _).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add (h.load v) (hD v)))⟩

end EGConnect
