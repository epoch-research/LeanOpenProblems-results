import Submission.PathDef

/-! # Paths of a partial successor relation on the edges

A successor step continues from the previous edge's destination. A decreasing
rank ensures termination; nested vertex sets ensure that the resulting walks
are paths. The two endpoint bounds count only unlinked starts and ends.
-/

namespace Erdos184
open Finset SimpleGraph Relation

/-- Follow all successors of `e`. Its path visits exactly the reachable edges,
ends on an edge with no successor, and stays in `box e`. -/
private theorem chain_suffix {V : Type*} (G : SimpleGraph V)
    (src dst : G.edgeSet → V) (uedge : ∀ e, s(src e, dst e) = e.val)
    (Next : G.edgeSet → G.edgeSet → Prop)
    (hsucc : ∀ {e f g}, Next e f → Next e g → f = g)
    (dec : G.edgeSet → ℕ) (decreases : ∀ {e f}, Next e f → dec f < dec e)
    (vcomp : ∀ {e f}, Next e f → dst e = src f)
    (box : G.edgeSet → Set V) (src_mem : ∀ e, src e ∈ box e) (dst_mem : ∀ e, dst e ∈ box e)
    (shrink : ∀ {e f}, Next e f → box f ⊆ box e ∧ src e ∉ box f)
    (e : G.edgeSet) :
    ∃ (t : G.edgeSet) (w : G.Walk (src e) (dst t)),
      (¬ ∃ j, Next t j) ∧ ReflTransGen Next e t ∧ w.IsPath ∧ 0 < w.length ∧
      (∀ v ∈ w.support, v ∈ box e) ∧
      ∀ x : G.edgeSet, x.val ∈ w.edgeSet ↔ ReflTransGen Next e x := by
  classical
  have adj (a : G.edgeSet) : G.Adj (src a) (dst a) := by
    rw [← SimpleGraph.mem_edgeSet, uedge]
    exact a.property
  induction e using (measure dec).wf.induction with
  | h e ih =>
    by_cases hasNext : ∃ f, Next e f
    · obtain ⟨f, hef⟩ := hasNext
      obtain ⟨t, w, hstop, hreach, hpath, _, hsupp, hedge⟩ := ih f (decreases hef)
      have hadj : G.Adj (src e) (src f) := vcomp hef ▸ adj e
      have heq : s(src e, src f) = e.val := vcomp hef ▸ uedge e
      refine ⟨t, .cons hadj w, hstop, hreach.head hef, ?_, by simp, ?_, ?_⟩
      · exact hpath.cons (fun h ↦ (shrink hef).2 (hsupp _ h))
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact src_mem e
        · exact (shrink hef).1 (hsupp _ hv)
      · intro x
        rw [Walk.edgeSet_cons, Set.mem_insert_iff, heq, hedge]
        constructor
        · rintro (h | h)
          · have : x = e := Subtype.ext h
            subst x
            exact .refl
          · exact h.head hef
        · intro h
          rcases h.cases_head with h | ⟨g, heg, hgx⟩
          · exact Or.inl (congrArg Subtype.val h.symm)
          · exact Or.inr (hsucc heg hef ▸ hgx)
    · refine ⟨e, (adj e).toWalk, hasNext, .refl, (adj e).isPath_toWalk, by simp, ?_, ?_⟩
      · intro v hv
        rw [Adj.support_toWalk] at hv
        rcases List.mem_cons.mp hv with rfl | h
        · exact src_mem e
        · exact List.mem_singleton.mp h ▸ dst_mem e
      · intro x
        change x.val ∈ (Walk.cons (adj e) Walk.nil).edgeSet ↔ _
        simp only [Walk.edgeSet_cons, Walk.edgeSet_nil, Set.mem_insert_iff,
          Set.mem_empty_iff_false, or_false, uedge]
        constructor
        · intro h
          have : x = e := Subtype.ext h
          subst x
          exact .refl
        · intro h
          rcases h.cases_head with h | ⟨f, hf, _⟩
          · exact congrArg Subtype.val h.symm
          · exact (hasNext ⟨f, hf⟩).elim

/-- Among the ancestors of `e`, one of largest rank has no predecessor. -/
private theorem chain_source_exists {E : Type*} [Fintype E] {Next : E → E → Prop}
    (dec : E → ℕ) (decreases : ∀ {e f}, Next e f → dec f < dec e) (e : E) :
    ∃ a, (¬ ∃ j, Next j a) ∧ ReflTransGen Next a e := by
  classical
  let ancestors := univ.filter fun a ↦ ReflTransGen Next a e
  have mem_anc {a} : a ∈ ancestors ↔ ReflTransGen Next a e := mem_filter.trans (by simp)
  obtain ⟨a, ha, hmax⟩ := ancestors.exists_max_image dec ⟨e, mem_anc.2 .refl⟩
  refine ⟨a, ?_, mem_anc.1 ha⟩
  rintro ⟨j, hja⟩
  exact (decreases hja).not_ge (hmax j (mem_anc.2 ((mem_anc.1 ha).head hja)))

/-- Two starts of chains reaching the same edge coincide: trace back the two
chains using uniqueness of each predecessor. -/
private theorem chain_source_unique {E : Type*} {Next : E → E → Prop}
    (hpred : ∀ {e f g}, Next e g → Next f g → e = f) {a b e : E}
    (ha : ¬ ∃ j, Next j a) (hb : ¬ ∃ j, Next j b) (he : ReflTransGen Next a e) :
    ReflTransGen Next b e → a = b := by
  induction he with
  | refl =>
    intro he'
    rcases he'.cases_tail with h | ⟨p, _, hp⟩
    · exact h
    · exact (ha ⟨p, hp⟩).elim
  | @tail p e _ hpe ih =>
    intro he'
    rcases he'.cases_tail with h | ⟨q, hbq, hqe⟩
    · exact (hb ⟨p, h ▸ hpe⟩).elim
    · have heq : q = p := hpred hqe hpe
      exact ih (heq ▸ hbq)

open scoped Classical in
/-- A finite partial successor system on the oriented edges partitions the
edges into maximal paths when the rank decreases and each successor's box
omits the source of the edge before it. Counts of predecessor-free and
successor-free edges at each vertex bound the number and load of the paths. -/
theorem chain_paths {V : Type*} [Fintype V] (G : SimpleGraph V)
    (src dst : G.edgeSet → V) (uedge : ∀ e, s(src e, dst e) = e.val)
    (Next : G.edgeSet → G.edgeSet → Prop)
    (hsucc : ∀ {e f g}, Next e f → Next e g → f = g)
    (hpred : ∀ {e f g}, Next e g → Next f g → e = f)
    (dec : G.edgeSet → ℕ) (decreases : ∀ {e f}, Next e f → dec f < dec e)
    (vcomp : ∀ {e f}, Next e f → dst e = src f)
    (box : G.edgeSet → Set V) (src_mem : ∀ e, src e ∈ box e) (dst_mem : ∀ e, dst e ∈ box e)
    (shrink : ∀ {e f}, Next e f → box f ⊆ box e ∧ src e ∉ box f) {A B : ℕ}
    (startBound : ∀ v, (univ.filter fun e ↦ src e = v ∧ ¬ ∃ j, Next j e).card ≤ A)
    (endBound : ∀ v, (univ.filter fun e ↦ dst e = v ∧ ¬ ∃ j, Next e j).card ≤ B) :
    ∃ (n : ℕ) (p : Fin n → Piece G), n ≤ A * Fintype.card V ∧ PathPartition G p ∧
      ∀ v, EndLoad G p v ≤ A + B := by
  classical
  choose last w hstop hreach hpath hpos _ hedge using
    chain_suffix G src dst uedge Next hsucc dec decreases vcomp box src_mem dst_mem shrink
  let Start := {e : G.edgeSet // ¬ ∃ j, Next j e}
  let n := Fintype.card Start
  let idx : Fin n ≃ Start := (Fintype.equivFin Start).symm
  let initial (i : Fin n) : G.edgeSet := (idx i).val
  have isStart (i) : ¬ ∃ j, Next j (initial i) := (idx i).property
  have init_inj : Function.Injective initial := fun _ _ h ↦ idx.injective (Subtype.ext h)
  have sameIdx {i j : Fin n} {e} (hi : ReflTransGen Next (initial i) e)
      (hj : ReflTransGen Next (initial j) e) : i = j :=
    init_inj (chain_source_unique (Next := Next) (a := initial i) (b := initial j)
      hpred (isStart i) (isStart j) hi hj)
  have last_inj : Function.Injective (fun i ↦ last (initial i)) := by
    intro i j h
    apply sameIdx (hreach (initial i))
    change last (initial i) = last (initial j) at h
    rw [h]
    exact hreach (initial j)
  let p (i : Fin n) : Piece G :=
    ⟨src (initial i), dst (last (initial i)), w (initial i), hpath _, hpos _⟩
  have countSrc (v : V) : (univ.filter fun i ↦ (p i).src = v).card ≤ A := by
    refine (card_le_card_of_injOn initial ?_ init_inj.injOn).trans (startBound v)
    intro i hi
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2, isStart i⟩
  have countDst (v : V) : (univ.filter fun i ↦ (p i).dst = v).card ≤ B := by
    refine (card_le_card_of_injOn (fun i ↦ last (initial i)) ?_ last_inj.injOn).trans (endBound v)
    intro i hi
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2, hstop _⟩
  refine ⟨n, p, ?_, ⟨?_, ?_⟩, fun v ↦ Nat.add_le_add (countSrc v) (countDst v)⟩
  · have h := card_le_mul_card_image_of_maps_to (s := (univ : Finset (Fin n)))
      (f := fun i ↦ (p i).src) (fun _ _ ↦ mem_univ _) A (fun v _ ↦ countSrc v)
    simpa only [card_univ, Fintype.card_fin] using h
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    intro z hi hj
    let e : G.edgeSet := ⟨z, (p i).walk.edges_subset_edgeSet hi⟩
    exact hij (sameIdx ((hedge (initial i) e).1 hi) ((hedge (initial j) e).1 hj))
  · ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
      exact (p i).walk.edges_subset_edgeSet hi
    · intro hz
      let e : G.edgeSet := ⟨z, hz⟩
      obtain ⟨a, ha, hae⟩ := chain_source_exists dec decreases e
      let a' : Start := ⟨a, ha⟩
      let i := idx.symm a'
      have hi : initial i = a := congrArg Subtype.val (idx.apply_symm_apply a')
      exact Set.mem_iUnion.2 ⟨i, (hedge (initial i) e).2 (hi ▸ hae)⟩

end Erdos184
