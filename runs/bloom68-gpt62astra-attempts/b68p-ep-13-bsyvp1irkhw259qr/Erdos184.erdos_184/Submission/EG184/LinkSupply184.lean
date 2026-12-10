import Submission.EG184.Tolerant184

/-!
# Integral simultaneous link supply

`EG184Work.LinkSupply184.allocate` routes a finite family in one bank `R`, using
`Tolerant184.Router` in the physical part of each request. Edges are private to
one request; within a job only common terminals can occur on two paths.
`allocate_local` uses the actual vertex budget at each nonzero request. Both
budgets count forbidden vertices only inside the part, apart from the two ends.
Put permanent forbidden vertices in every job's target set (or use
`allocate_with_permanent`). No disjointness assumption on the parts is needed.

The spent graph is the union of the actual undirected path traces. Its saturated
vertices (degree **at least** `σ`) cannot be future interiors, but can still
be terminals. Equal-end requests get the empty walk and consume no link, edge,
or endpoint capacity. Use `Fin k`, or the subtype of a finset, for the index type.

`allocate_of_counts` takes ordinary start and finish fiber counts. From any of
these theorems obtain `⟨a⟩ : Nonempty (Allocation R q forbid ℓ σ r)`. Then
`a.good i` certifies the ambient walk `a.path i`, `a.support_inter` computes a
same-job intersection, and `a.edge_owner` characterizes `a.spent.edgeSet`.
`a.maxDegree_le_sharp` bounds its maximum degree by `σ + 1 + r`.
-/

open SimpleGraph
open scoped Classical

namespace EG184Work.LinkSupply184

variable {V J ι : Type*}

/-- One gap to fill, on ambient vertex labels. Jobs need not form a finite type. -/
structure Request (V J : Type*) where
  src : V
  dst : V
  part : Finset V
  job : J

/-- The terminals, not to be deleted even if saturated or listed among the targets. -/
noncomputable def Request.ends (a : Request V J) : Finset V := {a.src, a.dst}

@[simp] theorem Request.mem_ends {a : Request V J} {v : V} :
    v ∈ a.ends ↔ v = a.src ∨ v = a.dst := by simp [Request.ends]

theorem Request.ends_eq [DecidableEq V] (a : Request V J) : a.ends = {a.src, a.dst} := by
  ext; simp

/-- Exactly the fixed targets that cost vertex deletions for this request. -/
noncomputable def Request.localTargets (a : Request V J) (forbid : J → Finset V) : Finset V :=
  (forbid a.job ∩ a.part) \ a.ends

@[simp] theorem Request.mem_localTargets {a : Request V J} {f : J → Finset V} {v : V} :
    v ∈ a.localTargets f ↔ (v ∈ f a.job ∧ v ∈ a.part) ∧ v ∉ a.ends := by
  simp only [Request.localTargets, Finset.mem_sdiff, Finset.mem_inter]

/-- Requests that actually need an edge. -/
noncomputable def active (q : ι → Request V J) (S : Finset ι) : Finset ι :=
  S.filter fun i ↦ (q i).src ≠ (q i).dst

@[simp] theorem mem_active {q : ι → Request V J} {S : Finset ι} {i : ι} :
    i ∈ active q S ↔ i ∈ S ∧ (q i).src ≠ (q i).dst := Finset.mem_filter

/-- Nonzero requests of a single job. -/
noncomputable def inJob (q : ι → Request V J) (S : Finset ι) (j : J) : Finset ι :=
  (active q S).filter fun i ↦ (q i).job = j

@[simp] theorem mem_inJob {q : ι → Request V J} {S : Finset ι} {i : ι} {j : J} :
    i ∈ inJob q S j ↔ i ∈ active q S ∧ (q i).job = j := Finset.mem_filter

/-- Endpoint-occurrence load. Each nonzero request contributes one at each end. -/
noncomputable def endpointLoad (q : ι → Request V J) (S : Finset ι) (v : V) : ℕ :=
  ((active q S).filter fun i ↦ v ∈ (q i).ends).card

theorem endpointLoad_eq_start_add_end [DecidableEq V] (q : ι → Request V J) (S : Finset ι) (v : V) :
    endpointLoad q S v = ((active q S).filter fun i ↦ (q i).src = v).card +
      ((active q S).filter fun i ↦ (q i).dst = v).card := by
  classical
  have hu : endpointLoad q S v = (((active q S).filter fun i ↦ (q i).src = v) ∪
      ((active q S).filter fun i ↦ (q i).dst = v)).card := by
    unfold endpointLoad; congr 1
    ext i; simp only [Finset.mem_filter, Finset.mem_union, Request.mem_ends]; tauto
  rw [hu, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨hi, hs⟩ := Finset.mem_filter.mp hi
  exact (mem_active.mp hi).2 (hs.trans (Finset.mem_filter.mp hj).2.symm)

private theorem active_mono (q : ι → Request V J) {S T : Finset ι} (h : S ⊆ T) :
    active q S ⊆ active q T := Finset.filter_subset_filter _ h

private theorem endpointLoad_mono (q : ι → Request V J) {S T : Finset ι} (h : S ⊆ T) (v : V) :
    endpointLoad q S v ≤ endpointLoad q T v :=
  Finset.card_le_card (Finset.filter_subset_filter _ (active_mono q h))

private theorem endpointLoad_insert (q : ι → Request V J) {S : Finset ι} {i : ι} (hi : i ∉ S) (v : V) :
    endpointLoad q (insert i S) v = endpointLoad q S v +
      if (q i).src ≠ (q i).dst ∧ v ∈ (q i).ends then 1 else 0 := by
  classical
  by_cases hn : (q i).src ≠ (q i).dst <;> by_cases hv : v ∈ (q i).ends <;>
    simp [endpointLoad, active, Finset.filter_insert, hn, hv, hi, -Request.mem_ends]

section Spent

variable {R : SimpleGraph V} {x y : ι → V}

/-- The graph of edges actually spent on the indicated paths, on the host vertex type. -/
noncomputable def spentGraph (S : Finset ι) (p : ∀ i, R.Walk (x i) (y i)) : SimpleGraph V :=
  S.sup fun i ↦ (p i).toSubgraph.spanningCoe

theorem spentGraph_le (S : Finset ι) (p : ∀ i, R.Walk (x i) (y i)) : spentGraph S p ≤ R :=
  Finset.sup_le fun i _ ↦ (p i).toSubgraph.spanningCoe_le

theorem mem_spentGraph (S : Finset ι) (p : ∀ i, R.Walk (x i) (y i)) (e : Sym2 V) :
    e ∈ (spentGraph S p).edgeSet ↔ ∃ i ∈ S, e ∈ (p i).edges := by
  classical
  induction S using Finset.induction with
  | empty => simp [spentGraph]
  | insert i S _ ih =>
    rw [spentGraph, Finset.sup_insert, edgeSet_sup, Set.mem_union, Subgraph.edgeSet_spanningCoe,
      (p i).mem_edges_toSubgraph, ← spentGraph, ih]
    simp

variable [Fintype V]

theorem card_spentGraph_le_sum (S : Finset ι) (p : ∀ i, R.Walk (x i) (y i)) :
    (spentGraph S p).edgeFinset.card ≤ ∑ i ∈ S, (p i).length := by
  classical
  have eqn : (spentGraph S p).edgeFinset = S.biUnion fun i ↦ (p i).edges.toFinset := by
    ext e; simp [mem_spentGraph]
  rw [eqn]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦
    (p i).edges.toFinset_card_le.trans_eq (p i).length_edges)

/-- Saturation is tested before inserting the next path. -/
noncomputable def saturated (D : SimpleGraph V) (σ : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ σ ≤ D.degree v

@[simp] theorem mem_saturated {D : SimpleGraph V} {σ : ℕ} {v : V} :
    v ∈ saturated D σ ↔ σ ≤ D.degree v := by simp [saturated]

/-- The handshaking bound, with natural-number (floor) division. -/
theorem card_saturated_le (D : SimpleGraph V) {σ : ℕ} (hσ : 0 < σ) :
    (saturated D σ).card ≤ 2 * D.edgeFinset.card / σ := by
  classical
  apply (Nat.le_div_iff_mul_le hσ).mpr
  calc
    _ = ∑ _v ∈ saturated D σ, σ := by simp
    _ ≤ ∑ v ∈ saturated D σ, D.degree v := Finset.sum_le_sum fun _ hv ↦ mem_saturated.mp hv
    _ ≤ ∑ v, D.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = _ := D.sum_degrees_eq_twice_card_edges

private theorem degree_sup_le (A B : SimpleGraph V) (v : V) :
    (A ⊔ B).degree v ≤ A.degree v + B.degree v := by
  simpa only [← card_neighborFinset_eq_degree, neighborFinset_sup] using
    Finset.card_union_le (A.neighborFinset v) (B.neighborFinset v)

variable {u w : V} {p : R.Walk u w}

private theorem trace_degree (p : R.Walk u w) (v : V) :
    p.toSubgraph.spanningCoe.degree v = (p.toSubgraph.neighborSet v).ncard := by
  rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]; rfl

private theorem trace_degree_of_nil (hp : p.Nil) (v : V) : p.toSubgraph.spanningCoe.degree v = 0 := by
  apply Nat.eq_zero_of_not_pos
  rintro hv
  obtain ⟨_, hw⟩ := (degree_pos_iff_exists_adj ..).mp hv
  exact (Walk.not_nil_of_adj_toSubgraph hw) hp

private theorem trace_degree_off_support (v : V) (h : v ∉ p.support) : p.toSubgraph.spanningCoe.degree v = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hv
  obtain ⟨w, hw⟩ := (degree_pos_iff_exists_adj ..).mp hv
  exact h (p.fst_mem_support_of_mem_edges ((p.mem_edges_toSubgraph (e := s(v,w))).mp hw))

private theorem trace_degree_of_end (hp : p.IsPath) (hn : u ≠ w) {v : V} (hv : v = u ∨ v = w) :
    p.toSubgraph.spanningCoe.degree v = 1 := by
  rcases hv with rfl | rfl
  · rw [trace_degree, hp.neighborSet_toSubgraph_startpoint (Walk.not_nil_of_ne hn), Set.ncard_singleton]
  · rw [trace_degree, hp.neighborSet_toSubgraph_endpoint (Walk.not_nil_of_ne hn), Set.ncard_singleton]

private theorem trace_degree_of_interior (hp : p.IsPath) {v : V} (hv : v ∈ p.support)
    (hu : v ≠ u) (hw : v ≠ w) : p.toSubgraph.spanningCoe.degree v = 2 := by
  obtain ⟨n, hnv, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have h₀ : n ≠ 0 := by rintro rfl; exact hu (hnv.symm.trans p.getVert_zero)
  have h₁ : n < p.length := hlen.lt_of_ne (by rintro rfl; exact hw (hnv.symm.trans p.getVert_length))
  rw [trace_degree, ← hnv, hp.ncard_neighborSet_toSubgraph_internal_eq_two h₀ h₁]

end Spent

variable {R : SimpleGraph V} {q : ι → Request V J} {forbid : J → Finset V} {ℓ σ r b : ℕ}

/-- Properties of one delivered link. Avoidance is imposed on the interior;
requiring the entire support to miss `forbid` would incorrectly delete terminals. -/
structure GoodPath (R : SimpleGraph V) (a : Request V J) (forbid : J → Finset V)
    (ℓ : ℕ) (p : R.Walk a.src a.dst) : Prop where
  simple : p.IsPath
  short : p.length ≤ ℓ
  inside : ∀ v ∈ p.support, v ∈ a.part
  avoids : ∀ v ∈ p.support, v ∉ a.ends → v ∉ forbid a.job

/-- Edge separation is global. Support separation is only required inside a job. -/
structure Compatible (a c : Request V J) (p : R.Walk a.src a.dst) (s : R.Walk c.src c.dst) : Prop where
  edges : p.edges.Disjoint s.edges
  meet : a.job = c.job → ∀ v ∈ p.support, v ∈ s.support → v ∈ a.ends ∧ v ∈ c.ends

theorem Compatible.symm {a c : Request V J} {p : R.Walk a.src a.dst} {s : R.Walk c.src c.dst}
    (h : Compatible a c p s) : Compatible c a s p :=
  ⟨h.edges.symm, fun hj v hs hp ↦ (h.meet hj.symm v hp hs).symm⟩

variable [Fintype V]

/-- The non-numeric hypotheses. `ports` lists *all* the job's terminals ahead
of time, including the vertices of zero gaps. The router is only used for a
nonzero gap; there are no hypotheses about relations between different parts. -/
structure Admissible (R : SimpleGraph V) (q : ι → Request V J) (forbid : J → Finset V) (b ℓ : ℕ) : Prop where
  terminals : ∀ i, (q i).ends ⊆ (q i).part
  ports : ∀ i, (q i).ends ⊆ forbid (q i).job
  router : ∀ i, (q i).src ≠ (q i).dst → Tolerant184.Router R (q i).part b ℓ

/-- A mixed-fault-tolerant link embedded in the bank with the inclusion
`(R \ D) →g R`. For equal terminals the empty walk suffices, without a router. -/
theorem exists_fresh_path {x y : V} {P B : Finset V} (hx : x ∈ P) (hy : y ∈ P)
    (router : x ≠ y → Tolerant184.Router R P b ℓ) (D : SimpleGraph V)
    (hDR : D ≤ R) (hD : D.maxDegree ≤ b) (hB : x ≠ y → B.card ≤ b) (hnx : x ∉ B) (hny : y ∉ B) :
    ∃ p : R.Walk x y, p.IsPath ∧ p.length ≤ ℓ ∧ (∀ v ∈ p.support, v ∈ P \ B) ∧
      ∀ e ∈ p.edges, e ∉ D.edgeSet := by
  classical
  have res : ∃ s : (R \ D).Walk x y, s.IsPath ∧ s.length ≤ ℓ ∧ ∀ v ∈ s.support, v ∈ P \ B := by
    by_cases hxy : x = y
    · subst y; exact ⟨.nil, by simp, by simp, by simpa using And.intro hx hnx⟩
    · exact router hxy x hx y hy hxy D hDR hD B (hB hxy) hnx hny
  obtain ⟨s, hs, hlen, hsupp⟩ := res
  have incl : R \ D ≤ R := sdiff_le
  refine ⟨s.mapLe incl, hs.mapLe incl, (s.length_mapLe incl).trans_le hlen, ?_, ?_⟩
  · rwa [Walk.support_mapLe_eq_support]
  · intro e he
    rw [Walk.edges_mapLe_eq_edges] at he
    exact (edgeSet_sdiff R D ▸ s.edges_subset_edgeSet he : e ∈ R.edgeSet \ D.edgeSet).2

/-- A path of equal ends is nil and thus does not enter the edge bound. -/
theorem card_spentGraph_le_active (S : Finset ι) (p : ∀ i, R.Walk (q i).src (q i).dst)
    (hp : ∀ i ∈ S, (p i).IsPath) (hl : ∀ i ∈ S, (p i).length ≤ ℓ) :
    (spentGraph S p).edgeFinset.card ≤ (active q S).card * ℓ := by
  classical
  calc
    _ ≤ ∑ i ∈ S, (p i).length := card_spentGraph_le_sum S p
    _ ≤ ∑ i ∈ S, if (q i).src ≠ (q i).dst then ℓ else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with hn
      · exact hl i hi
      · exact ((hp i hi).nil_iff_eq.mpr (not_ne_iff.mp hn)).length_eq_zero.le
    _ = _ := by rw [← Finset.sum_filter]; simp [active]

/-- Pointwise invariant at insertion: below threshold an interior can add two;
from the threshold onwards each new incident edge is paid for by a terminal.
The target set never needs to forbid the current terminals. -/
private theorem degree_insert {S : Finset ι} {i : ι} (hi : i ∉ S) (D : SimpleGraph V)
    (dold : ∀ v, D.degree v ≤ σ + 1 + endpointLoad q S v)
    (s : R.Walk (q i).src (q i).dst) (hs : s.IsPath)
    (safe : ∀ v ∈ s.support, v ∉ (q i).ends → v ∉ saturated D σ) (v : V) :
    (s.toSubgraph.spanningCoe ⊔ D).degree v ≤ σ + 1 + endpointLoad q (insert i S) v := by
  classical
  apply (degree_sup_le _ _ _).trans
  rw [endpointLoad_insert q hi]
  have hold := dold v
  by_cases heq : (q i).src = (q i).dst
  · rw [trace_degree_of_nil (hs.nil_iff_eq.mpr heq)]; simpa [heq] using hold
  by_cases he : v ∈ (q i).ends
  · rw [trace_degree_of_end hs heq (Request.mem_ends.mp he), if_pos ⟨heq, he⟩]; omega
  rw [if_neg (fun h ↦ he h.2), Nat.add_zero]
  by_cases hv : v ∈ s.support
  · have hlt : D.degree v < σ := Nat.lt_of_not_ge (fun h ↦ safe v hv he (mem_saturated.mpr h))
    rw [trace_degree_of_interior hs hv (fun h ↦ he (Request.mem_ends.mpr (.inl h)))
      (fun h ↦ he (Request.mem_ends.mpr (.inr h)))]
    omega
  · rw [trace_degree_off_support _ hv, Nat.zero_add]; exact hold

/-- The integral output: actual walks, not fractional flow or independent
existence assertions. The spent graph is definitionally `spentGraph univ path`. -/
structure Allocation [Fintype ι] (R : SimpleGraph V) (q : ι → Request V J)
    (forbid : J → Finset V) (ℓ σ r : ℕ) where
  path : ∀ i, R.Walk (q i).src (q i).dst
  good : ∀ i, GoodPath R (q i) forbid ℓ (path i)
  compatible : Pairwise fun i j ↦ Compatible (q i) (q j) (path i) (path j)
  maxDegree_le_sharp : (spentGraph Finset.univ path).maxDegree ≤ σ + 1 + r

variable [Fintype ι]

/-- The part/job-sensitive vertex budget. Only requests with distinct ends
need to pass this test. An exterior portion of a job may be arbitrarily large. -/
def LocalBudget (q : ι → Request V J) (forbid : J → Finset V) (ℓ σ b : ℕ) : Prop :=
  ∀ i, (q i).src ≠ (q i).dst →
    2 * (active q Finset.univ).card * ℓ / σ + ((q i).localTargets forbid).card +
      (inJob q Finset.univ (q i).job).card * (ℓ + 1) ≤ b

private theorem saturated_spent_le (S : Finset ι) (p : ∀ i, R.Walk (q i).src (q i).dst)
    (hp : ∀ i ∈ S, GoodPath R (q i) forbid ℓ (p i)) (hσ : 0 < σ) :
    (saturated (spentGraph S p) σ).card ≤ 2 * (active q Finset.univ).card * ℓ / σ := by
  apply (card_saturated_le _ hσ).trans (Nat.div_le_div_right ?_)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact (card_spentGraph_le_active S p (fun i hi ↦ (hp i hi).simple) (fun i hi ↦ (hp i hi).short)).trans
    (Nat.mul_le_mul_right ℓ (Finset.card_le_card (active_mono q (Finset.subset_univ S))))

/-- One greedy insertion, independent of an ordering of the requests. -/
private theorem next_link (cfg : Admissible R q forbid b ℓ) (hσ : 0 < σ)
    (hr : ∀ v, endpointLoad q Finset.univ v ≤ r) (hd : σ + 1 + r ≤ b)
    (budget : LocalBudget q forbid ℓ σ b) {S : Finset ι} (p : ∀ i, R.Walk (q i).src (q i).dst)
    (hp : ∀ i ∈ S, GoodPath R (q i) forbid ℓ (p i))
    (deg : ∀ v, (spentGraph S p).degree v ≤ σ + 1 + endpointLoad q S v) (i : ι) :
    ∃ s : R.Walk (q i).src (q i).dst, GoodPath R (q i) forbid ℓ s ∧
      (∀ j ∈ S, Compatible (q i) (q j) s (p j)) ∧
      ∀ v ∈ s.support, v ∉ (q i).ends → v ∉ saturated (spentGraph S p) σ := by
  classical
  let D := spentGraph S p
  let C := inJob q S (q i).job
  let prev := C.biUnion fun j ↦ (p j).support.toFinset
  let fixed := (q i).localTargets forbid
  let bad := ((saturated D σ ∪ fixed) ∪ prev) \ (q i).ends
  have hD : D.maxDegree ≤ b := D.maxDegree_le_of_forall_degree_le b fun v ↦
    (deg v).trans <| (Nat.add_le_add_left ((endpointLoad_mono q (Finset.subset_univ S) v).trans (hr v)) _).trans hd
  have hprev : prev.card ≤ (inJob q Finset.univ (q i).job).card * (ℓ + 1) := calc
    _ ≤ ∑ j ∈ C, (p j).support.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ C, (ℓ + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjS : j ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      exact (p j).support.toFinset_card_le.trans <| (p j).length_support ▸ Nat.add_le_add_right (hp j hjS).short 1
    _ = C.card * (ℓ + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset_filter _
      (active_mono q (Finset.subset_univ S))))
  have hbad (hn : (q i).src ≠ (q i).dst) : bad.card ≤ b := calc
    _ ≤ ((saturated D σ ∪ fixed) ∪ prev).card := Finset.card_le_card Finset.sdiff_subset
    _ ≤ (saturated D σ ∪ fixed).card + prev.card := Finset.card_union_le ..
    _ ≤ _ := (Nat.add_le_add ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (saturated_spent_le S p hp hσ) fixed.card)) hprev).trans (budget i hn)
  have exempt {v} (he : v ∈ (q i).ends) : v ∉ bad := fun h ↦ (Finset.mem_sdiff.mp h).2 he
  obtain ⟨s, hs, hlen, hsupp, fresh⟩ := exists_fresh_path
    (cfg.terminals i (by simp : (q i).src ∈ (q i).ends))
    (cfg.terminals i (by simp : (q i).dst ∈ (q i).ends))
    (cfg.router i) D (spentGraph_le S p) hD hbad (exempt (by simp)) (exempt (by simp))
  have inside (v) (hv : v ∈ s.support) := (Finset.mem_sdiff.mp (hsupp v hv)).1
  have miss {v} (hv : v ∈ s.support) (he : v ∉ (q i).ends) : v ∉ (saturated D σ ∪ fixed) ∪ prev :=
    fun h ↦ (Finset.mem_sdiff.mp (hsupp v hv)).2 (Finset.mem_sdiff.mpr ⟨h, he⟩)
  have good : GoodPath R (q i) forbid ℓ s := ⟨hs, hlen, inside, fun v hv he hf ↦
    miss hv he (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hf, inside v hv⟩, he⟩ : v ∈ fixed)))⟩
  refine ⟨s, good, ?_, fun _ hv he hsat ↦ miss hv he (Finset.mem_union_left _ (Finset.mem_union_left _ hsat))⟩
  intro j hj
  refine ⟨List.disjoint_left.mpr (fun e h₁ h₂ ↦ fresh e h₁ ((mem_spentGraph S p e).mpr ⟨j, hj, h₂⟩)), ?_⟩
  intro hjob v hvs hvp
  have hend : v ∈ (q i).ends := by
    by_contra he
    by_cases hz : (q j).src = (q j).dst
    · rw [Walk.nil_iff_support_eq.mp ((hp j hj).simple.nil_iff_eq.mpr hz)] at hvp
      have oldend : v ∈ (q j).ends := Request.mem_ends.mpr (.inl (List.mem_singleton.mp hvp))
      exact good.avoids v hvs he (hjob.symm ▸ cfg.ports j oldend)
    · have hjC : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj, hz⟩, hjob.symm⟩
      exact miss hvs he (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjC, List.mem_toFinset.mpr hvp⟩))
  refine ⟨hend, ?_⟩
  by_contra he
  exact (hp j hj).avoids v hvp he (hjob ▸ cfg.ports i hend)

/-- **Simultaneous integral routing**, with local rather than uniform target and
job sizes. The proof reserves the whole spent graph at each call to the router.
Its degree invariant charges subsequent uses of saturated terminals individually. -/
theorem allocate_local (cfg : Admissible R q forbid b ℓ) (hσ : 0 < σ)
    (hr : ∀ v, endpointLoad q Finset.univ v ≤ r) (hd : σ + 1 + r ≤ b)
    (budget : LocalBudget q forbid ℓ σ b) : Nonempty (Allocation R q forbid ℓ σ r) := by
  classical
  -- Total families make insertion an ordinary dependent function update. The
  -- placeholders outside the current index set spend no edges and need no separation.
  have zero_degree (D : SimpleGraph V) (hD : D = ⊥) : D.maxDegree ≤ b :=
    (maxDegree_eq_zero_iff.mpr hD).le.trans (Nat.zero_le _)
  have init (i) : Nonempty (R.Walk (q i).src (q i).dst) := by
    obtain ⟨p, _⟩ := exists_fresh_path (B := ∅)
      (cfg.terminals i (by simp : (q i).src ∈ (q i).ends))
      (cfg.terminals i (by simp : (q i).dst ∈ (q i).ends))
      (cfg.router i) ⊥ bot_le (zero_degree _ rfl)
      (by simp) (by simp) (by simp)
    exact ⟨p⟩
  have partialRoutes (S : Finset ι) : ∃ p : ∀ i, R.Walk (q i).src (q i).dst,
      (∀ i ∈ S, GoodPath R (q i) forbid ℓ (p i)) ∧
      (S : Set ι).Pairwise (fun i j ↦ Compatible (q i) (q j) (p i) (p j)) ∧
      ∀ v, (spentGraph S p).degree v ≤ σ + 1 + endpointLoad q S v := by
    induction S using Finset.induction with
    | empty =>
      refine ⟨fun i ↦ (init i).some, by simp, by simp, fun v ↦ ?_⟩
      rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]; simp [spentGraph]
    | @insert i S hi ih =>
      obtain ⟨p, hp, hsep, hdeg⟩ := ih
      obtain ⟨s, hs, hcomp, hsafe⟩ := next_link cfg hσ hr hd budget p hp hdeg i
      let p' := Function.update p i s
      have new_at : p' i = s := Function.update_self ..
      have old_at (j) (hj : j ∈ S) : p' j = p j := Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..
      have spent' : spentGraph (insert i S) p' = s.toSubgraph.spanningCoe ⊔ spentGraph S p := by
        rw [spentGraph, Finset.sup_insert, new_at]; congr 1
        exact Finset.sup_congr rfl fun j hj ↦ by rw [old_at j hj]
      refine ⟨p', ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [new_at]
        · rw [old_at j hj]; exact hp j hj
      · rw [Finset.coe_insert, Set.pairwise_insert_of_notMem (show i ∉ (S : Set ι) from hi)]
        constructor
        · intro u hu v hv huv
          rw [old_at u hu, old_at v hv]; exact hsep hu hv huv
        · intro j hj; rw [new_at, old_at j hj]; exact ⟨hcomp j hj, (hcomp j hj).symm⟩
      · intro v; rw [spent']
        simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
          degree_insert hi _ hdeg s hs.simple hsafe v
  obtain ⟨p, hp, hsep, hdeg⟩ := partialRoutes Finset.univ
  exact ⟨⟨p, fun i ↦ hp i (Finset.mem_univ _), fun _ _ h ↦ hsep (Finset.mem_univ _) (Finset.mem_univ _) h,
    (spentGraph _ p).maxDegree_le_of_forall_degree_le _ fun v ↦ (hdeg v).trans (Nat.add_le_add_left (hr v) _)⟩⟩

/-- Uniform-budget interface. `k` and `M` bound *counts of requests*, allowing
parallel demands. `F` includes all fixed local exclusions (e.g. hot vertices
and the job's ports and objects); the two current ends need not be counted. -/
theorem allocate {k F M : ℕ} (cfg : Admissible R q forbid b ℓ) (hσ : 0 < σ)
    (hk : (active q Finset.univ).card ≤ k) (hr : ∀ v, endpointLoad q Finset.univ v ≤ r)
    (hF : ∀ i, ((q i).localTargets forbid).card ≤ F) (hM : ∀ j, (inJob q Finset.univ j).card ≤ M)
    (hd : σ + 2 + r ≤ b) (budget : 2*k*ℓ/σ + F + M*(ℓ+1) ≤ b) :
    Nonempty (Allocation R q forbid ℓ σ r) :=
  allocate_local cfg hσ hr (by omega) fun i _ ↦ (Nat.add_le_add (Nat.add_le_add
    (Nat.div_le_div_right (Nat.mul_le_mul_right ℓ (Nat.mul_le_mul_left 2 hk))) (hF i))
    (Nat.mul_le_mul_right (ℓ+1) (hM _))).trans budget

/-- Convenience form for a *separately* budgeted permanent set `T`: charge `t`
only when it is not already accounted for in `F`. Nothing requires the current
terminals to be outside `T`; if they are outside, the entire path avoids `T`. -/
theorem allocate_with_permanent [DecidableEq V] {k t F M : ℕ} (T : Finset V) (cfg : Admissible R q forbid b ℓ)
    (hσ : 0 < σ) (hk : (active q Finset.univ).card ≤ k) (hr : ∀ v, endpointLoad q Finset.univ v ≤ r)
    (ht : T.card ≤ t) (hF : ∀ i, ((q i).localTargets forbid).card ≤ F)
    (hM : ∀ j, (inJob q Finset.univ j).card ≤ M) (hd : σ + 2 + r ≤ b)
    (budget : 2*k*ℓ/σ + (t+F) + M*(ℓ+1) ≤ b) :
    Nonempty (Allocation R q (fun j ↦ T ∪ forbid j) ℓ σ r) := by
  classical
  apply allocate (k := k) (F := t+F) (M := M)
    ⟨cfg.terminals, fun i v hv ↦ Finset.mem_union_right _ (cfg.ports i hv), cfg.router⟩ hσ hk hr _ hM hd budget
  intro i
  apply (Finset.card_le_card (t := T ∪ (q i).localTargets forbid) ?_).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add ht (hF i)))
  intro v hv
  obtain ⟨⟨hj, hP⟩, he⟩ := Request.mem_localTargets.mp hv
  exact (Finset.mem_union.mp hj).elim (Finset.mem_union_left _)
    (fun hf ↦ Finset.mem_union_right _ (Request.mem_localTargets.mpr ⟨⟨hf, hP⟩, he⟩))

/-- Direct interface using ordinary counts (in particular for `ι = Fin k`).
The endpoint assumption here is literally the number of starts plus the number
of finishes. Unlike `allocate`, this corollary need not filter out zero gaps. -/
theorem allocate_of_counts [DecidableEq V] [DecidableEq J] {F M : ℕ} (cfg : Admissible R q forbid b ℓ) (hσ : 0 < σ)
    (hr : ∀ v, (Finset.univ.filter fun i ↦ (q i).src = v).card +
      (Finset.univ.filter fun i ↦ (q i).dst = v).card ≤ r)
    (hF : ∀ i, (forbid (q i).job ∩ (q i).part).card ≤ F)
    (hM : ∀ j, (Finset.univ.filter fun i ↦ (q i).job = j).card ≤ M)
    (hd : σ + 2 + r ≤ b) (budget : 2 * Fintype.card ι * ℓ / σ + F + M*(ℓ+1) ≤ b) :
    Nonempty (Allocation R q forbid ℓ σ r) := by
  classical
  apply allocate cfg hσ (Finset.card_le_univ _) _ _ _ hd budget
  · intro v; rw [endpointLoad_eq_start_add_end]
    exact (Nat.add_le_add (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))).trans (hr v)
  · intro i
    apply (Finset.card_le_card ?_).trans (hF i)
    exact fun v hv ↦ Finset.mem_inter.mpr (Request.mem_localTargets.mp hv).1
  · intro j
    apply (Finset.card_le_card ?_).trans (hM j)
    exact fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_inJob.mp hi).2⟩

namespace Allocation

variable (a : Allocation R q forbid ℓ σ r)

/-- All spent edges, on the same vertex type as `R`. -/
noncomputable abbrev spent : SimpleGraph V := spentGraph Finset.univ a.path

theorem spent_le : a.spent ≤ R := spentGraph_le _ _

theorem maxDegree_le : a.spent.maxDegree ≤ σ + 2 + r := a.maxDegree_le_sharp.trans (by omega)

theorem mem_spent_iff (e : Sym2 V) : e ∈ a.spent.edgeSet ↔ ∃ i, e ∈ (a.path i).edges := by
  simpa using mem_spentGraph Finset.univ a.path e

theorem edges_subset_spent (i : ι) : (a.path i).edgeSet ⊆ a.spent.edgeSet :=
  fun e he ↦ (a.mem_spent_iff e).mpr ⟨i, he⟩

theorem edge_disjoint : Pairwise fun i j ↦ (a.path i).edges.Disjoint (a.path j).edges :=
  fun _ _ h ↦ (a.compatible h).edges

/-- No unused or multiply-owned edge is billed to the spent graph. -/
theorem edge_owner (e : Sym2 V) : e ∈ a.spent.edgeSet ↔ ∃! i, e ∈ (a.path i).edges := by
  rw [a.mem_spent_iff]
  refine ⟨?_, ExistsUnique.exists⟩
  rintro ⟨i, hi⟩
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact List.disjoint_left.mp (a.edge_disjoint hne) hj hi

theorem nil_iff (i : ι) : (a.path i).Nil ↔ (q i).src = (q i).dst := (a.good i).simple.nil_iff_eq

/-- Interiors, with endpoints removed by vertex label (the walks are simple). -/
noncomputable def interior (i : ι) : Finset V := (a.path i).support.toFinset \ (q i).ends

@[simp] theorem mem_interior {v : V} {i : ι} :
    v ∈ a.interior i ↔ v ∈ (a.path i).support ∧ v ∉ (q i).ends := by
  simp only [interior, Finset.mem_sdiff, List.mem_toFinset]

theorem avoids (i : ι) : Disjoint (a.interior i) (forbid (q i).job) := by
  apply Finset.disjoint_left.mpr
  intro v hv
  obtain ⟨hs, he⟩ := a.mem_interior.mp hv
  exact (a.good i).avoids v hs he

/-- A permanent set containing neither terminal is missed by the whole path. -/
theorem support_disjoint [DecidableEq V] (i : ι) {T : Finset V} (hT : T ⊆ forbid (q i).job)
    (he : Disjoint (q i).ends T) : Disjoint (a.path i).support.toFinset T := by
  apply Finset.disjoint_left.mpr
  intro v hv ht
  by_cases hend : v ∈ (q i).ends
  · exact Finset.disjoint_left.mp he hend ht
  · exact (a.good i).avoids v (List.mem_toFinset.mp hv) hend (hT ht)

theorem interior_disjoint [DecidableEq V] {i j : ι} (hne : i ≠ j) (hj : (q i).job = (q j).job) :
    Disjoint (a.interior i) (a.path j).support.toFinset := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨hs, he⟩ := a.mem_interior.mp hv
  exact he ((a.compatible hne).meet hj v hs (List.mem_toFinset.mp hw)).1

/-- The precise support intersection: repeated endpoints in the same job are
legal, and these are the *only* intersections. -/
theorem support_inter [DecidableEq V] {i j : ι} (hne : i ≠ j) (hj : (q i).job = (q j).job) :
    (a.path i).support.toFinset ∩ (a.path j).support.toFinset = (q i).ends ∩ (q j).ends := by
  have mem {k : ι} {v : V} (he : v ∈ (q k).ends) : v ∈ (a.path k).support := by
    rcases Request.mem_ends.mp he with rfl | rfl
    · exact (a.path k).start_mem_support
    · exact (a.path k).end_mem_support
  ext v
  simp only [Finset.mem_inter, List.mem_toFinset]
  exact ⟨fun h ↦ (a.compatible hne).meet hj v h.1 h.2, fun h ↦ ⟨mem h.1, mem h.2⟩⟩

theorem card_spent_le : a.spent.edgeFinset.card ≤ (active q Finset.univ).card * ℓ :=
  card_spentGraph_le_active _ a.path (fun i _ ↦ (a.good i).simple) (fun i _ ↦ (a.good i).short)

theorem card_saturated (hσ : 0 < σ) : (saturated a.spent σ).card ≤ 2 * (active q Finset.univ).card * ℓ / σ :=
  saturated_spent_le _ a.path (fun i _ ↦ a.good i) hσ

end Allocation

end EG184Work.LinkSupply184
