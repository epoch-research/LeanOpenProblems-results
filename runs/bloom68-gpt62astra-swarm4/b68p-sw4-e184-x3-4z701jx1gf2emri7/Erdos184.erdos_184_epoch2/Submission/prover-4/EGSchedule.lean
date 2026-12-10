import Submission.EGDenseDefs

/-!
# Scheduling edge-disjoint routes

The oracle sees only a set of forbidden **internal** vertices and a finset of
used unordered edges. A vertex enters the forbidden set after `T ^ 63` internal
visits; occurrences as a demand endpoint are budgeted separately.
-/

namespace EGRoute.Schedule

open Finset SimpleGraph

universe u
variable {V : Type u}

open scoped Classical in
/-- Consecutive pairs of a vertex list, with orientation forgotten. -/
noncomputable def edges (l : List V) : Finset (Sym2 V) :=
  ((l.zip l.tail).map (fun e ↦ s(e.1, e.2))).toFinset

theorem edges_card_le_length (l : List V) : (edges l).card ≤ l.length := by
  classical
  unfold edges
  apply (List.toFinset_card_le _).trans
  simp

open scoped Classical in
theorem edges_eq_zipWith (l : List V) :
    edges l = (List.zipWith Sym2.mk l l.tail).toFinset := by
  unfold edges
  rw [List.map_zip_eq_zipWith]
  rfl

/-- Membership in `edges` allows either of the two orientations. -/
theorem mem_edges {a b : V} {l : List V} :
    s(a,b) ∈ edges l ↔ (a,b) ∈ l.zip l.tail ∨ (b,a) ∈ l.zip l.tail := by
  simp only [edges, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨i,j⟩, hij, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl hij
    · exact Or.inr hij
  · rintro (h | h)
    · exact ⟨(a,b), h, rfl⟩
    · exact ⟨(b,a), h, Sym2.eq_swap⟩

/-- A symmetric step relation holds along a list exactly when it holds on its unordered edges. -/
theorem isChain_iff_edges {R : V → V → Prop} (hs : ∀ {a b}, R a b → R b a) (l : List V) :
    l.IsChain R ↔ ∀ a b, s(a,b) ∈ edges l → R a b := by
  classical
  induction l with
  | nil => simp [edges]
  | cons v l ih =>
    cases l with
    | nil => simp [edges]
    | cons w l =>
      have he : edges (v :: w :: l) = insert s(v,w) (edges (w :: l)) := by simp [edges]
      rw [List.isChain_cons_cons, ih, he]
      constructor
      · rintro ⟨hvw, ht⟩ a b hab
        rcases mem_insert.mp hab with h | h
        · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact hvw
          · exact hs hvw
        · exact ht a b h
      · intro h
        exact ⟨h v w (mem_insert_self ..), fun a b hab ↦ h a b (mem_insert_of_mem hab)⟩

open scoped Classical in
/-- Vertices of a route other than its two prescribed endpoints. -/
noncomputable def internal {G : SimpleGraph V} {y x : V} (p : RPath G y x) : Finset V :=
  p.verts.toFinset \ {y, x}

@[simp] theorem mem_internal {G : SimpleGraph V} {y x v : V} {p : RPath G y x} :
    v ∈ internal p ↔ v ∈ p.verts ∧ v ≠ y ∧ v ≠ x := by simp [internal]

/-- This is also valid for the usual path length (number of steps). An oracle using that
convention can apply `greedy` with this estimate instead of `internal_card_le_length`. -/
theorem internal_card_le_steps {G : SimpleGraph V} {y x : V} (p : RPath G y x) :
    (internal p).card ≤ p.verts.tail.length := by
  classical
  apply (card_le_card (t := p.verts.tail.toFinset) ?_).trans p.verts.tail.toFinset_card_le
  intro v hv
  obtain ⟨hm, hy, _⟩ := mem_internal.mp hv
  have he : y :: p.verts.tail = p.verts := List.cons_head?_tail p.head_eq
  rw [← he] at hm
  exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hy)

theorem internal_card_le_length {G : SimpleGraph V} {y x : V} (p : RPath G y x) :
    (internal p).card ≤ p.verts.length := (internal_card_le_steps p).trans (by simp)

open scoped Classical in
/-- Neighbors in the used edge finset; no graph conversion or edge-count hypothesis. -/
noncomputable def neighbors [Fintype V] (used : Finset (Sym2 V)) (v : V) : Finset V :=
  univ.filter fun w ↦ s(v,w) ∈ used

theorem neighbors_eq_filter [Fintype V] (used : Finset (Sym2 V)) (v : V)
    [DecidablePred fun w ↦ s(v,w) ∈ used] :
    neighbors used v = univ.filter (fun w ↦ s(v,w) ∈ used) := by
  ext w
  simp only [neighbors, mem_filter]

@[simp] theorem mem_neighbors [Fintype V] {used : Finset (Sym2 V)} {v w : V} :
    w ∈ neighbors used v ↔ s(v,w) ∈ used := by simp [neighbors]

/-- The local oracle certificate, with length measured in vertices. -/
structure RouteOK (T : ℕ) (c : V → Fin 4) (S : Finset V) (used : Finset (Sym2 V))
    {x y : V} {G : SimpleGraph V} (p : RPath G y x) : Prop where
  length_le : p.verts.length ≤ T ^ 12 + 2
  fresh : Disjoint (edges p.verts) used
  interior : ∀ v ∈ internal p, v ∉ S ∧ c v ≠ c x
  hetero : p.verts.IsChain (fun a b ↦ c a ≠ c b)

theorem RouteOK.edge_color {T : ℕ} {c : V → Fin 4} {S : Finset V} {used : Finset (Sym2 V)}
    {G : SimpleGraph V} {x y : V} {p : RPath G y x} (h : RouteOK T c S used p) (a b : V) :
    s(a,b) ∈ edges p.verts → c a ≠ c b :=
  (isChain_iff_edges (R := fun u v ↦ c u ≠ c v) (fun h ↦ h.symm) _).mp h.hetero a b

/-- Discard local restrictions after committing the path to the family. -/
theorem RouteOK.forget {T : ℕ} {c : V → Fin 4} {S : Finset V} {used : Finset (Sym2 V)}
    {G : SimpleGraph V} {x y : V} {p : RPath G y x} (h : RouteOK T c S used p) :
    RouteOK T c ∅ ∅ p :=
  ⟨h.length_le, by simp, fun v hv ↦ ⟨notMem_empty _, (h.interior v hv).2⟩, h.hetero⟩

/-- Single-demand routing, independent of how the oracle itself was obtained. -/
def RouteOracle [Fintype V] (G : SimpleGraph V) (T : ℕ) (c : V → Fin 4) : Prop :=
  ∀ (x y : V), x ≠ y → c x = c y → ∀ (S : Finset V) (used : Finset (Sym2 V)),
    S.card ≤ T ^ 60 → (∀ v, (neighbors used v).card ≤ T ^ 64) →
    ∃ p : RPath G y x, RouteOK T c S used p

private theorem map_fst_adjacent (l : List V) :
    (l.zip l.tail).map Prod.fst = l.dropLast := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact congrArg (a :: ·) ih

private theorem map_snd_adjacent (l : List V) :
    (l.zip l.tail).map Prod.snd = l.tail :=
  List.map_snd_zip (by simp)

variable [Fintype V]

open scoped Classical in
theorem edges_subset_graph {G : SimpleGraph V} {l : List V} (h : l.IsChain G.Adj) :
    edges l ⊆ G.edgeFinset := by
  intro e he
  induction e using Sym2.ind with
  | h a b => exact mem_edgeFinset.mpr ((isChain_iff_edges G.adj_symm l).mp h a b he)

open scoped Classical in
/-- A row (or column) of a list of ordered pairs has at most one entry if its
row (or column) labels are repetition-free; missing labels have no entries. -/
private theorem fiber_bound {α : Type*} (z : List α) (read : α → V) (write : V → α)
    (hn : (z.map read).Nodup) (hi : Function.Injective write) (v : V)
    (hw : ∀ w, read (write w) = v) :
    (univ.filter fun w ↦ write w ∈ z).card ≤ if v ∈ z.map read then 1 else 0 := by
  split_ifs with hv
  · apply card_le_one_iff.mpr
    intro a b ha hb
    exact hi (List.inj_on_of_nodup_map hn (mem_filter.mp ha).2 (mem_filter.mp hb).2
      ((hw a).trans (hw b).symm))
  · have h (w : V) : write w ∉ z := fun h ↦ hv (List.mem_map.mpr ⟨_, h, hw w⟩)
    simp [h]

open scoped Classical in
/-- Each simple path costs at most two used neighbors at an internal vertex,
one at an endpoint, and zero elsewhere. -/
theorem path_degree_le {G : SimpleGraph V} {x y : V} (p : RPath G y x) (v : V) :
    (neighbors (edges p.verts) v).card ≤
      2 * (if v ∈ internal p then 1 else 0) + (if x = v ∨ y = v then 1 else 0) := by
  let l := p.verts
  let z := l.zip l.tail
  have hfst : (z.map Prod.fst).Nodup := (map_fst_adjacent l) ▸ l.dropLast_sublist.nodup p.nodup
  have hsnd : (z.map Prod.snd).Nodup := (map_snd_adjacent l) ▸ p.nodup.tail
  have h₁ := fiber_bound z Prod.fst (fun w ↦ (v,w)) hfst (fun _ _ h ↦ congrArg Prod.snd h) v
    (fun _ ↦ rfl)
  have h₂ := fiber_bound z Prod.snd (fun w ↦ (w,v)) hsnd (fun _ _ h ↦ congrArg Prod.fst h) v
    (fun _ ↦ rfl)
  rw [show z.map Prod.fst = _ from map_fst_adjacent l] at h₁
  rw [show z.map Prod.snd = _ from map_snd_adjacent l] at h₂
  have hsubset : neighbors (edges l) v ⊆ (univ.filter fun w ↦ (v,w) ∈ z) ∪
      (univ.filter fun w ↦ (w,v) ∈ z) := by
    intro w hw
    simpa only [mem_union, mem_filter, mem_univ, true_and] using mem_edges.mp (mem_neighbors.mp hw)
  apply (card_le_card hsubset).trans
  apply (card_union_le _ _).trans
  trans (if v ∈ l.dropLast then 1 else 0) + (if v ∈ l.tail then 1 else 0)
  · convert! Nat.add_le_add h₁ h₂
  have hhead : y ∉ l.tail := by
    have hd : l.Nodup := p.nodup
    have he : y :: l.tail = l := List.cons_head?_tail p.head_eq
    rw [← he] at hd
    exact (List.nodup_cons.mp hd).1
  have hlast : x ∉ l.dropLast := by
    have hd : l.Nodup := p.nodup
    have he : l.dropLast ++ [x] = l := List.dropLast_append_getLast? _ p.last_eq
    rw [← he] at hd
    intro hx
    exact (List.nodup_append.mp hd).2.2 x hx x (by simp) rfl
  have hdr : v ∈ l.dropLast → v ∈ l := fun hv ↦ l.dropLast_subset hv
  have htl : v ∈ l.tail → v ∈ l := List.mem_of_mem_tail
  simp only [mem_internal]
  change _ ≤ 2 * (if v ∈ l ∧ v ≠ y ∧ v ≠ x then 1 else 0) + _
  split_ifs <;> grind

section Family

variable {ι : Type*} {G : SimpleGraph V} {x y : ι → V}

/-- A path for each demand, with the orientation supplied by the oracle. -/
abbrev Paths (G : SimpleGraph V) (x y : ι → V) := (j : ι) → RPath G (y j) (x j)

open scoped Classical in
/-- Edge union of the demands already scheduled. -/
noncomputable def usedEdges (D : Finset ι) (P : Paths G x y) : Finset (Sym2 V) :=
  D.biUnion fun j ↦ edges (P j).verts

open scoped Classical in
theorem usedEdges_subset_graph (D : Finset ι) (P : Paths G x y) :
    usedEdges D P ⊆ G.edgeFinset := biUnion_subset.mpr fun j _ ↦ edges_subset_graph (P j).chain

omit [Fintype V] in
theorem usedEdges_card_le_sum_lengths (D : Finset ι) (P : Paths G x y) :
    (usedEdges D P).card ≤ ∑ j ∈ D, (P j).verts.length := by
  classical
  exact card_biUnion_le.trans (sum_le_sum fun j _ ↦ edges_card_le_length (P j).verts)

open scoped Classical in
/-- A simple route visits each internal vertex at most once. -/
noncomputable def visits (D : Finset ι) (P : Paths G x y) (v : V) : ℕ :=
  (D.filter fun j ↦ v ∈ internal (P j)).card

open scoped Classical in
/-- The number of demands incident with `v`. For distinct endpoints this is their total incidence. -/
noncomputable def endpointLoad (D : Finset ι) (x y : ι → V) (v : V) : ℕ :=
  (D.filter fun j ↦ x j = v ∨ y j = v).card

omit [Fintype V] in
theorem endpointLoad_eq_filter (D : Finset ι) (x y : ι → V) (v : V)
    [DecidablePred fun j ↦ x j = v ∨ y j = v] :
    endpointLoad D x y v = (D.filter fun j ↦ x j = v ∨ y j = v).card := by
  unfold endpointLoad
  exact congrArg card (by ext j; simp only [mem_filter])

/-- Vertices at or beyond the internal-visit quota. They may still be used as endpoints. -/
noncomputable def saturated (quota : ℕ) (D : Finset ι) (P : Paths G x y) : Finset V :=
  univ.filter fun v ↦ quota ≤ visits D P v

@[simp] theorem mem_saturated {q : ℕ} {D : Finset ι} {P : Paths G x y} {v : V} :
    v ∈ saturated q D P ↔ q ≤ visits D P v := by simp [saturated]

/-- Sum the single-path incidence bounds over all previously chosen paths. -/
theorem family_degree_le (D : Finset ι) (P : Paths G x y) (v : V) :
    (neighbors (usedEdges D P) v).card ≤ 2 * visits D P v + endpointLoad D x y v := by
  classical
  have he : neighbors (usedEdges D P) v = D.biUnion (fun j ↦ neighbors (edges (P j).verts) v) := by
    ext w
    simp [usedEdges]
  rw [he]
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ j ∈ D, (2 * (if v ∈ internal (P j) then 1 else 0) +
        (if x j = v ∨ y j = v then 1 else 0)) := sum_le_sum fun j _ ↦ path_degree_le (P j) v
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, visits, endpointLoad, card_filter]

/-- Double-count internal visits, by vertex and by demand. -/
theorem sum_visits (D : Finset ι) (P : Paths G x y) :
    ∑ v, visits D P v = ∑ j ∈ D, (internal (P j)).card := by
  classical
  simp only [visits, card_filter]
  rw [sum_comm]
  simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]

/-- The number of saturated vertices times the quota cannot exceed total internal visits. -/
theorem saturated_card_mul_le (q : ℕ) (D : Finset ι) (P : Paths G x y) :
    (saturated q D P).card * q ≤ ∑ j ∈ D, (internal (P j)).card := by
  calc
    _ = ∑ _v ∈ saturated q D P, q := by simp
    _ ≤ ∑ v ∈ saturated q D P, visits D P v := sum_le_sum fun _ hv ↦ mem_saturated.mp hv
    _ ≤ ∑ v, visits D P v := sum_le_sum_of_subset (subset_univ _)
    _ = _ := sum_visits D P

/-- Simultaneous routing with a per-path certificate `accept`, internal quota `quota`,
and maximum neighbor count `maxDegree` for the union. -/
structure Scheduled [Fintype ι] (G : SimpleGraph V) (x y : ι → V)
    (accept : (j : ι) → RPath G (y j) (x j) → Prop) (quota maxDegree : ℕ) where
  path : Paths G x y
  ok : ∀ j, accept j (path j)
  disjoint : Pairwise fun i j ↦ Disjoint (edges (path i).verts) (edges (path j).verts)
  visits_le : ∀ v, visits univ path v ≤ quota
  degree_le : ∀ v, (neighbors (usedEdges univ path) v).card ≤ maxDegree

variable (accept : (j : ι) → RPath G (y j) (x j) → Prop)

/-- Entries of `P` outside `D` are ignored, so a partial family can be extended with
`Function.update` without any changes of index type. -/
private structure Partial (q : ℕ) (D : Finset ι) (P : Paths G x y) : Prop where
  ok : ∀ j ∈ D, accept j (P j)
  disjoint : (D : Set ι).PairwiseDisjoint (fun j ↦ edges (P j).verts)
  visits_le : ∀ v, visits D P v ≤ q

open scoped Classical in
private theorem extend {q : ℕ} {D : Finset ι} {P : Paths G x y} (h : Partial accept q D P)
    {j : ι} (hj : j ∉ D) (p : RPath G (y j) (x j)) (hok : accept j p)
    (he : Disjoint (edges p.verts) (usedEdges D P)) (hs : Disjoint (internal p) (saturated q D P)) :
    ∃ Q : Paths G x y, Partial accept q (insert j D) Q := by
  let Q := Function.update P j p
  have hself : Q j = p := Function.update_self ..
  have hold {k : ι} (hk : k ∈ D) : Q k = P k :=
    Function.update_of_ne (show k ≠ j from fun e ↦ hj (e ▸ hk)) ..
  refine ⟨Q, ⟨?_, ?_, ?_⟩⟩
  · intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · simpa only [hself] using hok
    · simpa only [hold hk] using h.ok k hk
  · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem hj]
    constructor
    · exact h.disjoint.mono_on fun k hk ↦ (hold hk ▸ Subset.rfl)
    · intro k hk
      rw [hself, hold hk]
      exact he.mono_right (subset_biUnion_of_mem (fun k ↦ edges (P k).verts) hk)
  · intro v
    have hsum : visits (insert j D) Q v = (if v ∈ internal p then 1 else 0) + visits D P v := by
      simp only [visits, card_filter, sum_insert hj, hself]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [hold hk]
    rw [hsum]
    by_cases hv : v ∈ internal p
    · have hlt : ¬ q ≤ visits D P v := fun hc ↦ disjoint_left.mp hs hv (mem_saturated.mpr hc)
      rw [if_pos hv]
      omega
    · simpa only [if_neg hv, zero_add] using h.visits_le v

/-- Greedy scheduling for arbitrary finite demands, local certificates and budgets. The
only global hypotheses are volume (`#demands * L ≤ maxSat * quota`) and endpoint capacity.
The local choice need only avoid the supplied forbidden and used sets. -/
theorem greedy [Fintype ι] {L quota maxSat maxDegree : ℕ}
    (hq : 0 < quota) (hvol : Fintype.card ι * L ≤ maxSat * quota)
    (hdeg : ∀ v, 2 * quota + endpointLoad univ x y v ≤ maxDegree)
    (hL : ∀ j p, accept j p → (internal p).card ≤ L)
    (oracle : ∀ j (S : Finset V) (used : Finset (Sym2 V)), S.card ≤ maxSat →
      (∀ v, (neighbors used v).card ≤ maxDegree) → ∃ p, accept j p ∧
        Disjoint (edges p.verts) used ∧ Disjoint (internal p) S) :
    Nonempty (Scheduled G x y accept quota maxDegree) := by
  classical
  have hbound {D : Finset ι} {P : Paths G x y} (h : Partial accept quota D P) (v : V) :
      (neighbors (usedEdges D P) v).card ≤ maxDegree := by
    apply (family_degree_le D P v).trans
    apply (le_trans _ (hdeg v))
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.visits_le v))
      (card_le_card (filter_subset_filter _ (subset_univ D)))
  have routable (D : Finset ι) : ∃ P : Paths G x y, Partial accept quota D P := by
    induction D using Finset.induction_on with
    | empty =>
      have init (j : ι) := oracle j ∅ ∅ (by simp) (fun v ↦ by simp [neighbors])
      exact ⟨fun j ↦ (init j).choose, ⟨by simp, by simp, by simp [visits]⟩⟩
    | @insert j D hj ih =>
      obtain ⟨P, hP⟩ := ih
      have hs : (saturated quota D P).card ≤ maxSat := by
        apply (Nat.mul_le_mul_right_iff hq).mp
        calc
          _ ≤ ∑ k ∈ D, (internal (P k)).card := saturated_card_mul_le quota D P
          _ ≤ ∑ _k ∈ D, L := sum_le_sum fun k hk ↦ hL k _ (hP.ok k hk)
          _ = D.card * L := by simp
          _ ≤ Fintype.card ι * L := Nat.mul_le_mul_right _ D.card_le_univ
          _ ≤ _ := hvol
      obtain ⟨p, hok, he, hi⟩ := oracle j _ _ hs (hbound hP)
      exact extend accept hP hj p hok he hi
  obtain ⟨P, hP⟩ := routable univ
  exact ⟨⟨P, fun j ↦ hP.ok j (mem_univ _), fun i j hij ↦ hP.disjoint (mem_univ i) (mem_univ j) hij,
    hP.visits_le, hbound hP⟩⟩

end Family

/-- Scheduled paths with the original length and color guarantees, and both congestion bounds. -/
abbrev Output (G : SimpleGraph V) (T : ℕ) (c : V → Fin 4) {ι : Type*} [Fintype ι] (x y : ι → V) :=
  Scheduled G x y (fun _ p ↦ RouteOK T c ∅ ∅ p) (T ^ 63) (T ^ 64)

theorem volume_budget {T : ℕ} (hT : 100 ≤ T) :
    T ^ 101 * (T ^ 12 + 2) ≤ T ^ 60 * T ^ 63 := by
  have hpos : 0 < T := by omega
  have hlen : T ^ 12 + 2 ≤ T ^ 13 := by
    have h₁ : 0 < T ^ 12 := pow_pos hpos _
    have h₂ : 3 * T ^ 12 ≤ T * T ^ 12 := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ' T 12]
    omega
  calc
    _ ≤ T ^ 101 * T ^ 13 := Nat.mul_le_mul_left _ hlen
    _ = T ^ 114 := (pow_add T 101 13).symm
    _ ≤ T ^ (60 + 63) := Nat.pow_le_pow_right hpos (by decide)
    _ = _ := pow_add T 60 63

theorem degree_budget {T : ℕ} (hT : 100 ≤ T) :
    2 * T ^ 63 + T ^ 52 ≤ T ^ 64 := by
  have h₁ : T ^ 52 ≤ T ^ 63 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₂ : 3 * T ^ 63 ≤ T * T ^ 63 := Nat.mul_le_mul_right _ (by omega)
  rw [pow_succ' T 63]
  omega

/-- The power-budget scheduler for an arbitrary finite index (for example, the subtype
of demands retained by a trimming step). -/
theorem exists_schedule_finite (G : SimpleGraph V) {T : ℕ} (hT : 100 ≤ T) {ι : Type*} [Fintype ι]
    (hN : Fintype.card ι ≤ T ^ 101) (c : V → Fin 4) (x y : ι → V)
    (hxy : ∀ j, x j ≠ y j) (hcolor : ∀ j, c (x j) = c (y j))
    (hload : ∀ v, endpointLoad univ x y v ≤ T ^ 52) (oracle : RouteOracle G T c) :
    Nonempty (Output G T c x y) := by
  apply greedy (L := T ^ 12 + 2) (maxSat := T ^ 60) (fun _ p ↦ RouteOK T c ∅ ∅ p)
  · exact pow_pos (by omega) _
  · exact (Nat.mul_le_mul_right _ hN).trans (volume_budget hT)
  · intro v
    exact (Nat.add_le_add_left (hload v) _).trans (degree_budget hT)
  · intro j p hp
    exact (internal_card_le_length p).trans hp.length_le
  · intro j S used hs hd
    obtain ⟨p, hp⟩ := oracle (x j) (y j) (hxy j) (hcolor j) S used hs hd
    exact ⟨p, hp.forget, hp.fresh, disjoint_left.mpr fun {v} hv ↦ (hp.interior v hv).1⟩

/-- Route all `N` demands at once. Only the number of demands and their endpoint loads enter
this scheduler: no bound on the number of vertices, expansion, or scaffold hypothesis is needed. -/
theorem exists_schedule (G : SimpleGraph V) {T N : ℕ} (hT : 100 ≤ T) (hN : N ≤ T ^ 101)
    (c : V → Fin 4) (x y : Fin N → V) (hxy : ∀ j, x j ≠ y j) (hcolor : ∀ j, c (x j) = c (y j))
    (hload : ∀ v, endpointLoad univ x y v ≤ T ^ 52) (oracle : RouteOracle G T c) :
    Nonempty (Output G T c x y) :=
  exists_schedule_finite G hT (by simpa only [Fintype.card_fin] using hN) c x y hxy hcolor
    hload oracle

end EGRoute.Schedule
