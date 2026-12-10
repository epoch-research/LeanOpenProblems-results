import Submission.DenseTrips
import Submission.DenseJoins

/-!
# From trips to ambient routes

Tag each local section by its trip before routing the requests with `exists_joins`.
The physical bridges connect the resulting joins in the listed order.
-/

open SimpleGraph Finset

namespace EGDense
namespace RouteAux

variable {V ι : Type*}

open Classical in
/-- Count tagged requests satisfying `P` by summing over the individual lists.
Passing to a finset in each fiber can only decrease the count. -/
private theorem card_requests_le {α : Type*} [DecidableEq α] [Fintype ι] (l : ι → List α)
    (P : α → Prop) [DecidablePred P] :
    ((univ : Finset (Σ i, ↥(l i).toFinset)).filter fun r ↦ P r.2.val).card ≤
      ∑ i, ((l i).filter fun a ↦ decide (P a)).length := by
  classical
  rw [← univ_sigma_univ, filter_sigma, card_sigma]
  apply sum_le_sum
  intro i _
  change ((l i).toFinset.attach.filter (fun a ↦ P a.val)).card ≤ _
  rw [filter_attach P (l i).toFinset, card_map, card_attach, List.filter_toFinset]
  exact List.toFinset_card_le _

variable [Fintype V] [Fintype ι] {G : SimpleGraph V} {b : ℕ} {C : CellData G b}
variable {F : FanData G b C} {T : Finset V}

open Classical in
/-- Obtain a join for each listed section. In particular, joins tagged by
*different* trips are disjoint even when they request the same terminal pair. -/
private theorem joins_for_trips (s : Sample G b C F T) (p : ι → PathItem s.client) (t : Trips s p)
    (hcard : Fintype.card ι ≤ 8 * Fintype.card V) (hb : 1000 ≤ b) (hn : Fintype.card V ≤ b ^ 100) :
    ∃ q : ∀ i (a : (sections (p i).src (p i).dst (t.steps i)).toFinset), G.Walk a.val.1 a.val.2,
      (∀ i a, IsJoin s (q i a)) ∧
      ∀ ⦃i j⦄, i ≠ j → ∀ a d, Disjoint (q i a).edgeSet (q j d).edgeSet := by
  classical
  let l (i : ι) := sections (p i).src (p i).dst (t.steps i)
  let ρ := Σ i, ↥(l i).toFinset
  let L (r : ρ) := r.2.val.1
  let R (r : ρ) := r.2.val.2
  have same (r : ρ) : C.lab (L r) = C.lab (R r) := t.same r.1 _ (List.mem_toFinset.mp r.2.property)
  have cell (c) : (univ.filter fun r ↦ C.lab (L r) = c).card ≤ 8 * Fintype.card V := by
    apply (card_requests_le l (fun a ↦ C.lab a.1 = c)).trans
    refine le_trans ?_ hcard
    calc
      _ ≤ ∑ _i : ι, 1 := by
        apply sum_le_sum
        intro i _
        have h := List.nodup_iff_count_le_one.mp (t.nodup i) c
        rw [List.count_eq_countP, List.countP_map] at h
        rw [← List.countP_eq_length_filter]
        exact (List.countP_mono_left (fun a _ ha ↦ beq_iff_eq.mpr (of_decide_eq_true ha))).trans h
      _ = Fintype.card ι := by simp
  have terminal (v) : (univ.filter fun r ↦ L r = v ∨ R r = v).card ≤ b ^ 62 :=
    (card_requests_le l (fun a ↦ a.1 = v ∨ a.2 = v)).trans (t.term_load v)
  obtain ⟨q, geom, dis, _⟩ := exists_joins s L R hb hn same cell terminal
  exact ⟨fun i a ↦ q ⟨i,a⟩, fun i a ↦ geom ⟨i,a⟩,
    fun {_ _} hij a d ↦ dis (fun he ↦ hij (congrArg Sigma.fst he))⟩

/-- Induction invariant for concatenating a sublist of the trip. Keeping the
remaining labels makes it possible to prove simplicity of the concatenation
itself, without deleting any of the prescribed bridges. -/
private structure Stitched (s : Sample G b C F T) (E : Set (Sym2 V)) (l : List (V × V))
    {x y : V} (w : G.Walk x y) : Prop where
  path : w.IsPath
  edges : w.edgeSet ⊆ E
  labels : ∀ v ∈ w.support, C.lab v ∈ (sections x y l).map fun a ↦ C.lab a.1
  outside : ∀ v ∈ w.support, v ∈ s.S → v = x ∨ v = y

/-- Alternate the listed joins with single physical bridge edges. A bridge
separates the entire support of the first join from the rest of the support:
the first cell does not occur among the remaining labels. -/
private theorem stitch (s : Sample G b C F T) (E : Set (Sym2 V)) (x y : V) (l : List (V × V))
    (bridge : ∀ e ∈ l, G.Adj e.1 e.2 ∧ e.1 ∉ s.S ∧ e.2 ∉ s.S ∧ s(e.1,e.2) ∈ E)
    (localJoin : ∀ a ∈ sections x y l, ∃ w : G.Walk a.1 a.2, IsJoin s w ∧ w.edgeSet ⊆ E)
    (nd : ((sections x y l).map fun a ↦ C.lab a.1).Nodup) :
    ∃ w : G.Walk x y, Stitched s E l w := by
  induction l generalizing x with
  | nil =>
    obtain ⟨w, hw, hE⟩ := localJoin (x,y) (by simp [sections])
    refine ⟨w, ⟨hw.path, hE, ?_, hw.outside⟩⟩
    intro v hv
    simpa [sections] using hw.cell v hv
  | cons e l ih =>
    obtain ⟨a,d⟩ := e
    obtain ⟨had, ha, hd, he⟩ := bridge (a,d) List.mem_cons_self
    obtain ⟨u, hu, hue⟩ := localJoin (x,a) List.mem_cons_self
    obtain ⟨fresh, tailnd⟩ := List.nodup_cons.mp nd
    obtain ⟨w, hw⟩ := ih d (fun e he ↦ bridge e (List.mem_cons_of_mem _ he))
      (fun f hf ↦ localJoin f (List.mem_cons_of_mem _ hf)) tailnd
    let q := u.append (Walk.cons had w)
    have support : q.support = u.support ++ w.support := by rw [Walk.support_append]; rfl
    refine ⟨q, ⟨?_, ?_, ?_, ?_⟩⟩
    · apply Walk.IsPath.mk'
      rw [support]
      apply hu.path.support_nodup.append hw.path.support_nodup
      intro v hv hv'
      have hlabel := hw.labels v hv'
      rw [hu.cell v hv] at hlabel
      exact fresh hlabel
    · rw [Walk.edgeSet_append, Walk.edgeSet_cons]
      exact Set.union_subset hue (Set.insert_subset he hw.edges)
    · intro v hv
      rw [support, List.mem_append] at hv
      exact List.mem_cons.mpr (hv.imp (hu.cell v) (hw.labels v))
    · intro v hv hS
      rw [support, List.mem_append] at hv
      rcases hv with h | h
      · exact Or.inl ((hu.outside v h hS).resolve_right (by rintro rfl; exact ha hS))
      · exact Or.inr ((hw.outside v h hS).resolve_left (by rintro rfl; exact hd hS))

/-- Both ends are sampled: use the first client edge, in each orientation
of the nonempty client path. -/
private theorem sampled_ends (s : Sample G b C F T) (p : PathItem s.client) :
    p.src ∈ s.S ∧ p.dst ∈ s.S := by
  have incident {v u : V} (h : s.client.Adj v u) : v ∈ s.S :=
    (s.le_inside h).1.2 v (Sym2.mem_mk_left v u)
  exact ⟨incident (p.walk.adj_snd (Walk.not_nil_of_ne p.different)),
    incident (p.walk.reverse.adj_snd (Walk.not_nil_of_ne p.different.symm))⟩

omit [Fintype V] in
private theorem long_of_missing_edge {x y : V} (w : G.Walk x y) (hne : x ≠ y)
    (h : s(x,y) ∉ w.edgeSet) : 2 ≤ w.length := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons _ w =>
    cases w with
    | nil => exact (h (by simp)).elim
    | cons _ w => simp [Walk.length_cons]

end RouteAux
open RouteAux

variable {V ι : Type*} [Fintype V] [Fintype ι] {G : SimpleGraph V} {b : ℕ}
variable {C : CellData G b} {F : FanData G b C} {T : Finset V}

/-- Realize the trips by edge-disjoint simple ambient paths of length at least
two. Only the two endpoints of each route can belong to the sample. -/
theorem exists_routes (s : Sample G b C F T) (p : ι → PathItem s.client) (t : Trips s p)
    (hcard : Fintype.card ι ≤ 8 * Fintype.card V) (hb : 1000 ≤ b) (hn : Fintype.card V ≤ b ^ 100) :
    ∃ q : ∀ i, G.Walk (p i).src (p i).dst,
      (∀ i, (q i).IsPath) ∧ (∀ i, 2 ≤ (q i).length) ∧
      (∀ i v, v ∈ (q i).support → v ∈ s.S → v = (p i).src ∨ v = (p i).dst) ∧
      Pairwise fun i j ↦ Disjoint (q i).edgeSet (q j).edgeSet := by
  classical
  obtain ⟨u, geom, dis⟩ := joins_for_trips s p t hcard hb hn
  -- Each trip may use exactly its assigned joins and physical bridges.
  let E (i : ι) : Set (Sym2 V) := {z | (∃ a, z ∈ (u i a).edgeSet) ∨
    ∃ e ∈ t.steps i, z = s(e.1,e.2)}
  have route (i : ι) : ∃ w : G.Walk (p i).src (p i).dst, Stitched s (E i) (t.steps i) w := by
    apply stitch s (E i) _ _ _ _ _ (t.nodup i)
    · intro e he
      obtain ⟨ha, h₁, h₂, _⟩ := t.bridge_ok i e he
      exact ⟨ha, h₁, h₂, Or.inr ⟨e, he, rfl⟩⟩
    · intro e he
      let a : (sections (p i).src (p i).dst (t.steps i)).toFinset := ⟨e, List.mem_toFinset.mpr he⟩
      exact ⟨u i a, geom i a, fun _ hz ↦ Or.inl ⟨a, hz⟩⟩
  choose q hq using route
  have noSS (i : ι) {x y : V} (hx : x ∈ s.S) (hy : y ∈ s.S) : s(x,y) ∉ E i := by
    rintro (⟨a, ha⟩ | ⟨e, he, eq⟩)
    · exact (geom i a).noSS x y hx hy ha
    · have hall : ∀ v ∈ s(x,y), v ∈ s.S := Sym2.forall_mem_pair.mpr ⟨hx, hy⟩
      rw [eq] at hall
      exact (t.bridge_ok i e he).2.1 (hall _ (Sym2.mem_mk_left _ _))
  -- Every bridge crosses labels; every edge of a join stays in its one cell.
  have separate i j a e (he : e ∈ t.steps j) : s(e.1,e.2) ∉ (u i a).edgeSet := by
    intro hz
    have h₁ := (geom i a).cell _ ((u i a).fst_mem_support_of_mem_edges hz)
    have h₂ := (geom i a).cell _ ((u i a).snd_mem_support_of_mem_edges hz)
    exact (t.bridge_ok j e he).2.2.2 (h₁.trans h₂.symm)
  have disE : Pairwise fun i j ↦ Disjoint (E i) (E j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    rcases hi with ⟨a, ha⟩ | ⟨e, he, rfl⟩
    · rcases hj with ⟨d, hd⟩ | ⟨f, hf, rfl⟩
      · exact Set.disjoint_left.mp (dis hij a d) ha hd
      · exact separate i j a f hf ha
    · rcases hj with ⟨d, hd⟩ | ⟨f, hf, eq⟩
      · exact separate j i d e he hd
      · exact t.disjoint i j hij e he f hf eq
  refine ⟨q, fun i ↦ (hq i).path, ?_, fun i ↦ (hq i).outside,
    fun {i j} hij ↦ (disE hij).mono (hq i).edges (hq j).edges⟩
  intro i
  obtain ⟨hx,hy⟩ := sampled_ends s (p i)
  exact long_of_missing_edge (q i) (p i).different (fun h ↦ noSS i hx hy ((hq i).edges h))

end EGDense
