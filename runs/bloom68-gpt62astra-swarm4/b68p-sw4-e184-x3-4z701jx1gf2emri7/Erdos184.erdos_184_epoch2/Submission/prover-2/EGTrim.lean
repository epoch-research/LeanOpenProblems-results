import Submission.EGDenseDefs

/-!
# Trimming paths to balance endpoint loads

`EGRoute.Trim.exists_trim` takes edge-disjoint list paths indexed by `Fin h`. It
retains at most one nontrivial contiguous subpath per index. All remaining edges are
returned as singletons, disjoint from the retained paths. Only endpoints of retained
paths are counted in the load bound (not endpoints of singleton edges).
-/

namespace EGRoute.Trim

open Finset SimpleGraph

universe u
variable {V : Type u} [Fintype V]

open scoped Classical in
/-- Unordered edges between consecutive entries of a vertex list. -/
noncomputable def edges (p : List V) : Finset (Sym2 V) :=
  univ.filter fun e ↦ ∃ a b : V, [a, b] <:+: p ∧ e = s(a, b)

@[simp] theorem mem_edges {e : Sym2 V} {p : List V} :
    e ∈ edges p ↔ ∃ a b : V, [a, b] <:+: p ∧ e = s(a, b) := by simp [edges]

theorem edges_mono {p q : List V} (h : p <:+: q) : edges p ⊆ edges q := by
  intro e he
  obtain ⟨a, b, hab, rfl⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨a, b, hab.trans h, rfl⟩

open scoped Classical in
theorem edges_subset_graph {G : SimpleGraph V} {p : List V} (hp : p.IsChain G.Adj) :
    edges p ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨a, b, hab, rfl⟩ := mem_edges.mp he
  exact mem_edgeFinset.mpr (hp.infix hab).rel

private theorem reverse_subset (p : List V) : edges p ⊆ edges p.reverse := by
  intro e he
  obtain ⟨a, b, hab, rfl⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨b, a, by simpa using hab.reverse, Sym2.eq_swap⟩

@[simp] theorem edges_reverse (p : List V) : edges p.reverse = edges p := by
  apply Subset.antisymm _ (reverse_subset p)
  simpa using reverse_subset p.reverse

open scoped Classical in
@[simp] theorem edges_cons_cons (v w : V) (t : List V) :
    edges (v :: w :: t) = insert s(v, w) (edges (w :: t)) := by
  ext e
  constructor
  · intro he
    obtain ⟨a, b, hab, rfl⟩ := mem_edges.mp he
    rcases List.infix_cons_iff.mp hab with h | h
    · obtain ⟨rfl, rfl⟩ : a = v ∧ b = w := by simpa using h
      exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_edges.mpr ⟨a, b, h, rfl⟩)
  · intro he
    rcases mem_insert.mp he with rfl | h
    · exact mem_edges.mpr ⟨v, w, (List.prefix_append [v, w] t).isInfix, rfl⟩
    · exact edges_mono (List.suffix_cons _ _).isInfix h

theorem edges_eq_empty_of_short {p : List V} (hp : p.length < 2) : edges p = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨a, b, hab, _⟩ := mem_edges.mp he
  exact (Nat.not_le_of_lt hp) hab.length_le

open scoped Classical in
/-- Equivalently, zip the vertex list with its tail and forget the order of each pair. -/
theorem edges_eq_zipWith (p : List V) :
    edges p = (List.zipWith (fun a b ↦ s(a, b)) p p.tail).toFinset := by
  induction p with
  | nil => rw [edges_eq_empty_of_short (by simp)]; rfl
  | cons v t ih =>
    cases t with
    | nil => rw [edges_eq_empty_of_short (by simp)]; rfl
    | cons w t => rw [edges_cons_cons, ih]; simp

open scoped Classical in
/-- Compatibility with the edge list of a mathlib walk. -/
@[simp] theorem edges_support {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    edges p.support = p.edges.toFinset := by rw [edges_eq_zipWith, Walk.edges_eq_zipWith_support]

/-- View a simple mathlib walk as a list-based `RPath` with exactly its original support. -/
def ofWalk {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (hp : p.IsPath) : RPath G x y where
  verts := p.support
  nodup := hp.support_nodup
  chain := p.isChain_adj_support
  head_eq := by rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  last_eq := by rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]

open scoped Classical in
/-- The endpoints of a nontrivial list path; a list of length at most one contributes none. -/
noncomputable def tips (p : List V) : Finset V :=
  if 2 ≤ p.length then p.head?.toFinset ∪ p.getLast?.toFinset else ∅

omit [Fintype V] in
@[simp] theorem mem_tips {p : List V} {v : V} :
    v ∈ tips p ↔ 2 ≤ p.length ∧ (p.head? = some v ∨ p.getLast? = some v) := by
  by_cases hp : 2 ≤ p.length <;> simp [tips, hp, Option.mem_def]

omit [Fintype V] in
@[simp] theorem tips_reverse (p : List V) : tips p.reverse = tips p := by
  ext v
  simp [or_comm]

omit [Fintype V] in
private theorem tips_card (p : List V) : (tips p).card ≤ 2 := by
  classical
  unfold tips
  split_ifs
  · refine (card_union_le ..).trans ?_
    cases p.head? <;> cases p.getLast? <;> simp
  · simp

omit [Fintype V] in
private theorem mem_list_of_tip {p : List V} {v : V} (hv : v ∈ tips p) : v ∈ p :=
  (mem_tips.mp hv).2.elim List.mem_of_head? List.mem_of_getLast?

open scoped Classical in
/-- The local certificate for one peel. The next row `q` may be a single vertex,
which has neither tips nor edges. -/
private structure Peel (p : List V) (v w : V) (q : List V) : Prop where
  inside : q <:+: p
  edge : s(v, w) ∈ edges p
  cover : edges p ⊆ insert s(v, w) (edges q)
  gone : v ∉ tips q
  only : ∀ z ∈ tips q, z = w ∨ z ∈ tips p

private theorem peel_front {v w : V} {t : List V} (hn : (v :: w :: t).Nodup) :
    Peel (v :: w :: t) v w (w :: t) where
  inside := (List.suffix_cons _ _).isInfix
  edge := by
    classical
    rw [edges_cons_cons]
    exact mem_insert_self ..
  cover := (edges_cons_cons ..).le
  gone := fun hv ↦ (List.nodup_cons.mp hn).1 (mem_list_of_tip hv)
  only z hz := by
    obtain ⟨hL, h | h⟩ := mem_tips.mp hz
    · left; simpa [eq_comm] using h
    · right; apply mem_tips.mpr
      exact ⟨by simp only [List.length_cons] at *; omega, Or.inr (by simpa using h)⟩

private theorem peel_reverse {p q : List V} {v w : V} (H : Peel p v w q) :
    Peel p.reverse v w q.reverse where
  inside := H.inside.reverse
  edge := by simpa using H.edge
  cover := by simpa using H.cover
  gone := by simpa using H.gone
  only := by simpa using H.only

private theorem peel_head {p : List V} {v : V} (hL : 2 ≤ p.length) (hn : p.Nodup)
    (hv : p.head? = some v) : ∃ w q, Peel p v w q := by
  cases p with
  | nil => simp at hL
  | cons a t =>
    obtain rfl : a = v := by simpa using hv
    cases t with
    | nil => simp at hL
    | cons w t => exact ⟨w, w :: t, peel_front hn⟩

private theorem peel_at_tip {p : List V} {v : V} (hn : p.Nodup) (hv : v ∈ tips p) :
    ∃ w q, Peel p v w q := by
  obtain ⟨hL, h | h⟩ := mem_tips.mp hv
  · exact peel_head hL hn h
  · obtain ⟨w, q, H⟩ := peel_head (p := p.reverse) (v := v) (by simpa using hL)
        (by simpa using hn) (by simpa using h)
    exact ⟨w, q.reverse, by simpa using peel_reverse H⟩

open scoped Classical in
/-- The union of the edges of all rows of a family. -/
noncomputable def familyEdges {ι : Type*} [Fintype ι] (P : ι → List V) : Finset (Sym2 V) :=
  univ.biUnion fun i ↦ edges (P i)

@[simp] theorem mem_familyEdges {ι : Type*} [Fintype ι] {P : ι → List V} {e : Sym2 V} :
    e ∈ familyEdges P ↔ ∃ i, e ∈ edges (P i) := by simp [familyEdges]

open scoped Classical in
/-- Rows ending at `v` (only rows with at least one edge participate). -/
noncomputable def incident {ι : Type*} [Fintype ι] (P : ι → List V) (v : V) : Finset ι :=
  univ.filter fun i ↦ v ∈ tips (P i)

omit [Fintype V] in
@[simp] theorem mem_incident {ι : Type*} [Fintype ι] {P : ι → List V} {v : V} {i : ι} :
    i ∈ incident P v ↔ v ∈ tips (P i) := by simp [incident]

/-- Number of nontrivial paths ending at a vertex. -/
noncomputable def load {ι : Type*} [Fintype ι] (P : ι → List V) (v : V) : ℕ :=
  (incident P v).card

/-- Potential spent on deleted end edges. -/
noncomputable def excess {ι : Type*} [Fintype ι] (P : ι → List V) (r : ℕ) : ℕ :=
  ∑ v, (load P v - r)

private theorem sum_load {h : ℕ} (P : Fin h → List V) : ∑ v, load P v ≤ 2 * h := by
  classical
  unfold load incident
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ i, (tips (P i)).card := by
      apply sum_congr rfl
      intro i _
      simp only [sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
    _ ≤ ∑ _ : Fin h, 2 := sum_le_sum fun i _ ↦ tips_card (P i)
    _ = _ := by simp [Nat.mul_comm]

private theorem excess_le {h : ℕ} (P : Fin h → List V) (r : ℕ) : excess P r ≤ 2 * h :=
  (sum_le_sum fun v _ ↦ Nat.sub_le (load P v) r).trans (sum_load P)

open scoped Classical in
private theorem hot_card {h r : ℕ} (P : Fin h → List V) (hr : 0 < r) (hs : 2 * h ≤ r ^ 2) :
    (univ.filter (fun w ↦ r ≤ load P w)).card ≤ r := by
  let H := univ.filter fun w ↦ r ≤ load P w
  change H.card ≤ r
  apply Nat.le_of_mul_le_mul_right _ hr
  calc
    H.card * r = ∑ _w ∈ H, r := by simp
    _ ≤ ∑ w ∈ H, load P w := sum_le_sum fun w hw ↦ (mem_filter.mp hw).2
    _ ≤ ∑ w, load P w := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ ≤ 2 * h := sum_load P
    _ ≤ r * r := by simpa [pow_two] using hs

/-- At a heavy vertex, one incident path can be shortened toward a light vertex.
The neighbor map on incident paths is injective by edge-disjointness. -/
private theorem peel_light {h r : ℕ} {P : Fin h → List V} (hn : ∀ i, (P i).Nodup)
    (hd : Pairwise fun i j ↦ Disjoint (edges (P i)) (edges (P j)))
    (hr : 0 < r) (hs : 2 * h ≤ r ^ 2) {v : V} (hv : r < load P v) :
    ∃ i w q, v ∈ tips (P i) ∧ Peel (P i) v w q ∧ load P w < r := by
  let I := incident P v
  have hh (i : I) := peel_at_tip (hn i.val) (mem_incident.mp i.property)
  choose f q hf using hh
  have inj : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    exact (disjoint_left.mp (hd hne)) (hf i).edge (hij ▸ (hf j).edge)
  have hex : ∃ i, load P (f i) < r := by
    by_contra! hall
    let H := univ.filter fun w ↦ r ≤ load P w
    let g : I → H := fun i ↦ ⟨f i, mem_filter.mpr ⟨mem_univ _, hall i⟩⟩
    have hg : Function.Injective g := fun _ _ he ↦ inj (congrArg Subtype.val he)
    have hj : I.card ≤ H.card := by simpa using Fintype.card_le_of_injective g hg
    exact hv.not_ge (hj.trans (hot_card P hr hs))
  obtain ⟨i, hi⟩ := hex
  exact ⟨i.val, f i, q i, mem_incident.mp i.property, hf i, hi⟩

/-- Updating a single row removes a tip at `v` and increases load only (possibly) at `w`,
by at most one. Thus the sum of positive excesses strictly decreases. -/
private theorem peel_decreases {h r : ℕ} {P : Fin h → List V} {i : Fin h}
    {v w : V} {q : List V} (hi : v ∈ tips (P i)) (H : Peel (P i) v w q)
    (hv : r < load P v) (hw : load P w < r) :
    excess (Function.update P i q) r < excess P r := by
  let Q := Function.update P i q
  have same {j : Fin h} (hj : j ≠ i) (z : V) : j ∈ incident Q z ↔ j ∈ incident P z := by
    simp only [mem_incident, Q, Function.update_of_ne hj]
  have sub (z : V) (hz : z ≠ w) : incident Q z ⊆ incident P z := by
    intro j hj
    by_cases he : j = i
    · subst j
      have hzq : z ∈ tips q := by simpa only [mem_incident, Q, Function.update_self] using hj
      exact mem_incident.mpr ((H.only _ hzq).resolve_left hz)
    · exact (same he z).mp hj
  have hne : v ≠ w := by rintro rfl; omega
  have dec : load Q v < load P v := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub v hne, ?_⟩
    intro heq
    have him : i ∈ incident Q v := heq.symm ▸ mem_incident.mpr hi
    exact H.gone (by simpa only [mem_incident, Q, Function.update_self] using him)
  have inc : load Q w ≤ load P w + 1 := by
    refine (card_le_card (t := insert i (incident P w)) ?_).trans (card_insert_le ..)
    intro j hj
    by_cases he : j = i
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem ((same he w).mp hj)
  apply sum_lt_sum (f := fun z ↦ load Q z - r) (g := fun z ↦ load P z - r)
  · intro z _
    by_cases hzw : z = w
    · subst z; omega
    · exact Nat.sub_le_sub_right (card_le_card (sub z hzw)) _
  · exact ⟨v, mem_univ _, by omega⟩

/-- One step of the procedure: all rows shrink by infix, at most one edge is lost,
and the excess strictly decreases. -/
private theorem trim_step {h r : ℕ} {P : Fin h → List V} (hn : ∀ i, (P i).Nodup)
    (hd : Pairwise fun i j ↦ Disjoint (edges (P i)) (edges (P j)))
    (hr : 0 < r) (hs : 2 * h ≤ r ^ 2) {v : V} (hv : r < load P v) :
    ∃ Q : Fin h → List V, (∀ j, Q j <:+: P j) ∧
      (familyEdges P).card ≤ (familyEdges Q).card + 1 ∧ excess Q r < excess P r := by
  classical
  obtain ⟨i, w, q, hi, H, hw⟩ := peel_light hn hd hr hs hv
  let Q := Function.update P i q
  refine ⟨Q, ?_, ?_, peel_decreases hi H hv hw⟩
  · intro j
    by_cases he : j = i
    · subst j; simpa only [Q, Function.update_self] using H.inside
    · simp only [Q, Function.update_of_ne he, List.infix_refl]
  · refine (card_le_card (t := insert s(v, w) (familyEdges Q)) ?_).trans (card_insert_le ..)
    intro e he
    obtain ⟨j, hj⟩ := mem_familyEdges.mp he
    by_cases hji : j = i
    · subst j
      rcases mem_insert.mp (H.cover hj) with h | h
      · exact mem_insert.mpr (Or.inl h)
      · refine mem_insert_of_mem (mem_familyEdges.mpr ⟨i, ?_⟩)
        simpa only [Q, Function.update_self] using h
    · refine mem_insert_of_mem (mem_familyEdges.mpr ⟨j, ?_⟩)
      simpa only [Q, Function.update_of_ne hji] using hj

/-- Induct on excess, not on path lengths: the initial excess is also our budget for
singleton edges. Inactive rows need not be deleted from the indexing type. -/
private theorem trim_rows {h r : ℕ} {P : Fin h → List V} (hn : ∀ i, (P i).Nodup)
    (hd : Pairwise fun i j ↦ Disjoint (edges (P i)) (edges (P j)))
    (hr : 0 < r) (hs : 2 * h ≤ r ^ 2) :
    ∃ Q : Fin h → List V, (∀ i, Q i <:+: P i) ∧ (∀ v, load Q v ≤ r) ∧
      (familyEdges P).card ≤ (familyEdges Q).card + excess P r := by
  by_cases done : ∀ v, load P v ≤ r
  · exact ⟨P, fun _ ↦ List.infix_refl _, done, Nat.le_add_right ..⟩
  · obtain ⟨v, hv⟩ := not_forall.mp done
    obtain ⟨A, ha, hedge, hdec⟩ := trim_step hn hd hr hs (lt_of_not_ge hv)
    have hn' (i) := (ha i).sublist.nodup (hn i)
    have hd' : Pairwise fun i j ↦ Disjoint (edges (A i)) (edges (A j)) :=
      fun i j hij ↦ (hd hij).mono (edges_mono (ha i)) (edges_mono (ha j))
    obtain ⟨Q, hq, hload, hcard⟩ := trim_rows hn' hd' hr hs
    exact ⟨Q, fun i ↦ (hq i).trans (ha i), hload, by omega⟩
termination_by excess P r

omit [Fintype V] in
private theorem head_ne_last {p : List V} (hl : 2 ≤ p.length) (hn : p.Nodup) (hne : p ≠ []) :
    p.head hne ≠ p.getLast hne := by
  cases p with
  | nil => simp at hl
  | cons a t =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      intro he
      change a = (b :: t).getLast _ at he
      exact (List.nodup_cons.mp hn).1 (he ▸ List.getLast_mem _)

variable {G : SimpleGraph V} {h : ℕ} {x y : Fin h → V}

open scoped Classical in
/-- An injectively indexed family of retained nontrivial paths and the leftover single
edges. `inside` uses **infix**, not just sublist: trimming preserves contiguity and
orientation. `partition` is an equality of edge sets; the two disjointness fields make
it a partition without multiplicities. -/
structure Output (P : (i : Fin h) → RPath G (x i) (y i)) (r : ℕ) where
  keep : Finset (Fin h)
  src : keep → V
  dst : keep → V
  path : (i : keep) → RPath G (src i) (dst i)
  nontrivial : ∀ i, src i ≠ dst i
  length_ge : ∀ i, 2 ≤ (path i).verts.length
  inside : ∀ i, (path i).verts <:+: (P i.val).verts
  path_disjoint : Pairwise fun i j ↦ Disjoint (edges (path i).verts) (edges (path j).verts)
  singles : Finset (Sym2 V)
  singles_in_graph : singles ⊆ G.edgeFinset
  singles_le_excess : singles.card ≤ excess (fun i ↦ (P i).verts) r
  singles_bound : singles.card ≤ 2 * h
  singles_disjoint : Disjoint singles (familyEdges (fun i ↦ (path i).verts))
  partition : singles ∪ familyEdges (fun i ↦ (path i).verts) =
    familyEdges (fun i ↦ (P i).verts)
  endpoint_bound : ∀ v, (univ.filter (fun i : keep ↦ src i = v ∨ dst i = v)).card ≤ r

/-- No original index supplies more than one retained path. -/
theorem Output.keep_card_le {P : (i : Fin h) → RPath G (x i) (y i)} {r : ℕ} (O : Output P r) :
    O.keep.card ≤ h := by simpa using card_le_card (subset_univ O.keep)

/-- Endpoint trimming for a partition into `h` paths. Nontrivial input paths are the usual
application; any trivial input rows are harmless. The edge set being partitioned is their
union, so no assumption that the paths cover *all* of the ambient graph is needed. -/
theorem exists_trim (P : (i : Fin h) → RPath G (x i) (y i))
    (hd : Pairwise fun i j ↦ Disjoint (edges (P i).verts) (edges (P j).verts))
    {r : ℕ} (hr : 0 < r) (hs : 2 * h ≤ r ^ 2) : Nonempty (Output P r) := by
  classical
  let U := fun i ↦ (P i).verts
  obtain ⟨Q, hq, hload, hcard⟩ := trim_rows (P := U) (fun i ↦ (P i).nodup) hd hr hs
  let K := univ.filter fun i ↦ 2 ≤ (Q i).length
  have hlen (i : K) : 2 ≤ (Q i.val).length := (mem_filter.mp i.property).2
  have hne (i : K) : Q i.val ≠ [] := by
    intro hempty
    simpa [hempty] using hlen i
  have hnodup (i) := (hq i).sublist.nodup (P i).nodup
  let src (i : K) := (Q i.val).head (hne i)
  let dst (i : K) := (Q i.val).getLast (hne i)
  let A (i : K) : RPath G (src i) (dst i) := {
    verts := Q i.val
    nodup := hnodup i.val
    chain := (P i.val).chain.infix (hq i.val)
    head_eq := List.head?_eq_some_head _
    last_eq := List.getLast?_eq_some_getLast _ }
  have hkeep : familyEdges (fun i ↦ (A i).verts) = familyEdges Q := by
    ext e
    simp only [mem_familyEdges]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i.val, hi⟩
    · rintro ⟨i, hi⟩
      have hL : 2 ≤ (Q i).length := by
        by_contra! hshort
        simp [edges_eq_empty_of_short hshort] at hi
      exact ⟨⟨i, mem_filter.mpr ⟨mem_univ _, hL⟩⟩, hi⟩
  have hsub : familyEdges Q ⊆ familyEdges U := by
    intro e he
    obtain ⟨i, hi⟩ := mem_familyEdges.mp he
    exact mem_familyEdges.mpr ⟨i, edges_mono (hq i) hi⟩
  let S := familyEdges U \ familyEdges Q
  have hb : S.card ≤ excess U r := by
    unfold S
    rw [card_sdiff_of_subset hsub]
    omega
  refine ⟨{
    keep := K
    src := src
    dst := dst
    path := A
    nontrivial := fun i ↦ head_ne_last (hlen i) (hnodup i.val) _
    length_ge := hlen
    inside := fun i ↦ hq i.val
    path_disjoint := fun i j hij ↦ (hd (fun e ↦ hij (Subtype.ext e))).mono
      (edges_mono (hq i.val)) (edges_mono (hq j.val))
    singles := S
    singles_in_graph := ?_
    singles_le_excess := hb
    singles_bound := hb.trans (excess_le U r)
    singles_disjoint := ?_
    partition := ?_
    endpoint_bound := ?_ }⟩
  · intro e he
    obtain ⟨i, hi⟩ := mem_familyEdges.mp (mem_sdiff.mp he).1
    exact edges_subset_graph (P i).chain hi
  · rw [hkeep]; exact sdiff_disjoint
  · rw [hkeep]; exact sdiff_union_of_subset hsub
  · intro v
    refine (card_le_card_of_injOn (t := incident Q v) Subtype.val ?_
      (fun _ _ _ _ he ↦ Subtype.ext he)).trans (hload v)
    intro i hi
    apply mem_incident.mpr
    refine mem_tips.mpr ⟨hlen i, ?_⟩
    rcases (mem_filter.mp hi).2 with hi | hi
    · exact Or.inl ((A i).head_eq.trans (congrArg some hi))
    · exact Or.inr ((A i).last_eq.trans (congrArg some hi))

/-- A convenient threshold with no side conditions, within one of the real square root. -/
theorem exists_trim_sqrt (P : (i : Fin h) → RPath G (x i) (y i))
    (hd : Pairwise fun i j ↦ Disjoint (edges (P i).verts) (edges (P j).verts)) :
    Nonempty (Output P ((2 * h).sqrt + 1)) :=
  exists_trim P hd (Nat.succ_pos _) (Nat.lt_succ_sqrt' _).le

end EGRoute.Trim
