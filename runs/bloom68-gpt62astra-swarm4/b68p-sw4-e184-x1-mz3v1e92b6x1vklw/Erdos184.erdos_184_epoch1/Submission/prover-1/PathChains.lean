import Submission.PathSeed
import Submission.PathChainIndices

/-!
# Edge-disjoint paths from a shrinking threading

`EG.PathSeed.chains` cuts the threading just after each bad edge. A good
step nests the next rank interval inside the current one and excludes the
current source, so prepending the current edge preserves simplicity.
-/

namespace EG

open SimpleGraph

universe u v
variable {V : Type u} {G : SimpleGraph V} {E : Type v}

/-- The nonempty paths between consecutive breaks of a seed, indexed by the
*preceding* break. Each seed edge belongs to the path ending at its first bad
edge. In particular this specifies the entire edge set, not just coverage. -/
structure PathChains (d : PathSeed G E) where
  finish : d.Bad ≃ d.Bad
  p : ∀ i : d.Bad, G.Walk (d.dst i) (d.dst (finish i))
  isPath : ∀ i, (p i).IsPath
  length_pos : ∀ i, 0 < (p i).length
  finish_spec : ∀ i, finish i = d.firstBad (d.next i)
  mem_edgeSet_iff : ∀ i a, a ∈ (p i).edgeSet ↔
    ∃ e : E, s(d.src e, d.dst e) = a ∧ finish i = d.firstBad e

namespace PathChains

variable {d : PathSeed G E} (C : PathChains d)

/-- The source of a chain is the destination of its preceding break. -/
abbrev src (_ : PathChains d) (i : d.Bad) : V := d.dst i

/-- The destination of a chain is the destination of its final (bad) edge. -/
abbrev dst (i : d.Bad) : V := d.dst (C.finish i)

/-- The path containing a specified seed edge is characterized by its ending break. -/
theorem mem_seed_iff (i : d.Bad) (e : E) :
    s(d.src e, d.dst e) ∈ (C.p i).edgeSet ↔ C.finish i = d.firstBad e := by
  rw [C.mem_edgeSet_iff]
  constructor
  · rintro ⟨f, hef, hf⟩
    exact d.inject hef ▸ hf
  · exact fun h => ⟨e, rfl, h⟩

theorem disjoint : Pairwise fun i j => Disjoint (C.p i).edgeSet (C.p j).edgeSet := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro a hi hj
  obtain ⟨e, rfl, he⟩ := (C.mem_edgeSet_iff i a).mp hi
  exact hij (C.finish.injective (he.trans ((C.mem_seed_iff j e).mp hj).symm))

theorem covers (e : E) : ∃ i : d.Bad, s(d.src e, d.dst e) ∈ (C.p i).edgeSet :=
  ⟨C.finish.symm (d.firstBad e), (C.mem_seed_iff _ e).mpr (C.finish.apply_symm_apply _)⟩

theorem covers_unique (e : E) : ∃! i : d.Bad, s(d.src e, d.dst e) ∈ (C.p i).edgeSet := by
  obtain ⟨i, hi⟩ := C.covers e
  refine ⟨i, hi, fun j hj => C.finish.injective ?_⟩
  exact ((C.mem_seed_iff j e).mp hj).trans ((C.mem_seed_iff i e).mp hi).symm

theorem uses_seed (i : d.Bad) (a : Sym2 V) (ha : a ∈ (C.p i).edgeSet) :
    ∃ e : E, s(d.src e, d.dst e) = a := by
  obtain ⟨e, he, _⟩ := (C.mem_edgeSet_iff i a).mp ha
  exact ⟨e, he⟩

theorem covered_iff (a : Sym2 V) :
    (∃ i : d.Bad, a ∈ (C.p i).edgeSet) ↔ ∃ e : E, s(d.src e, d.dst e) = a :=
  ⟨fun ⟨i, hi⟩ => C.uses_seed i a hi, fun ⟨e, he⟩ => he ▸ C.covers e⟩

end PathChains

namespace PathSeed

variable (d : PathSeed G E)

/-- The actual undirected edges encountered on starting at `e`. -/
private def chainEdges (e : E) : Set (Sym2 V) :=
  {a | ∃ f : E, d.Reaches e f ∧ s(d.src f, d.dst f) = a}

private theorem chainEdges_of_bad {e : E} (hb : d.bad e) :
    d.chainEdges e = {s(d.src e, d.dst e)} := by
  ext a
  change (∃ f : E, d.Reaches e f ∧ s(d.src f, d.dst f) = a) ↔ a = s(d.src e, d.dst e)
  constructor
  · rintro ⟨f, hf, rfl⟩
    rcases d.reaches_iff_head.mp hf with rfl | ⟨hg, _⟩
    · rfl
    · exact (hg hb).elim
  · rintro rfl
    exact ⟨e, .refl, rfl⟩

private theorem chainEdges_of_good {e : E} (hg : ¬ d.bad e) :
    d.chainEdges e = insert s(d.src e, d.dst e) (d.chainEdges (d.next e)) := by
  ext a
  change (∃ f : E, d.Reaches e f ∧ s(d.src f, d.dst f) = a) ↔
    a = s(d.src e, d.dst e) ∨ ∃ f : E, d.Reaches (d.next e) f ∧ s(d.src f, d.dst f) = a
  constructor
  · rintro ⟨f, hf, rfl⟩
    rcases d.reaches_iff_head.mp hf with rfl | ⟨_, hf'⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨f, hf', rfl⟩
  · rintro (rfl | ⟨f, hf, rfl⟩)
    · exact ⟨e, .refl, rfl⟩
    · exact ⟨f, hf.head ⟨hg, rfl⟩, rfl⟩

/-- The closed interval of ranks spanned by `e`, including its endpoints. -/
private def Within (e : E) (x : V) : Prop :=
  min (d.rank (d.src e)) (d.rank (d.dst e)) ≤ d.rank x ∧
    d.rank x ≤ max (d.rank (d.src e)) (d.rank (d.dst e))

private theorem within_src (e : E) : d.Within e (d.src e) := ⟨min_le_left .., le_max_left ..⟩

private theorem within_dst (e : E) : d.Within e (d.dst e) := ⟨min_le_right .., le_max_right ..⟩

private theorem within_next {e : E} (hg : ¬ d.bad e) {x : V} (hx : d.Within (d.next e) x) :
    d.Within e x ∧ x ≠ d.src e := by
  have hs := d.shrink e hg
  simp only [Within, d.follows] at hx ⊢
  constructor
  · constructor <;> omega
  · rintro rfl
    omega

/-- Induct from the bad end of a segment. Along with simplicity we carry a
bound on *all* support ranks; the bound on the tail excludes the new source. -/
private theorem exists_segment {e t : E} (hb : d.bad t) (hr : d.Reaches e t) :
    ∃ p : G.Walk (d.src e) (d.dst t), p.IsPath ∧ 0 < p.length ∧
      (∀ x ∈ p.support, d.Within e x) ∧ p.edgeSet = d.chainEdges e := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨(d.adj t).toWalk, (d.adj t).isPath_toWalk, Nat.zero_lt_succ _, ?_, ?_⟩
    · intro x hx
      rw [Adj.support_toWalk] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact d.within_src t
      · obtain rfl := List.mem_singleton.mp hx
        exact d.within_dst t
    · rw [d.chainEdges_of_bad hb]
      simp [Adj.toWalk]
  | @head e g h _ ih =>
    obtain ⟨hg, rfl⟩ := h
    obtain ⟨q, hq, _, hbound, hedges⟩ := ih
    let tail := q.copy (d.follows e) rfl
    refine ⟨tail.cons (d.adj e), ?_, Nat.zero_lt_succ _, ?_, ?_⟩
    · apply Walk.IsPath.cons ((Walk.isPath_copy ..).mpr hq)
      intro hm
      have hx : d.src e ∈ q.support := by simpa only [tail, Walk.support_copy] using hm
      exact (d.within_next hg (hbound _ hx)).2 rfl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact d.within_src e
      · have hx' : x ∈ q.support := by simpa only [tail, Walk.support_copy] using hx
        exact (d.within_next hg (hbound _ hx')).1
    · rw [Walk.edgeSet_cons, d.chainEdges_of_good hg]
      simp only [tail, Walk.edgeSet_copy, hedges]

private theorem exists_chain [Fintype E] (i : d.Bad) :
    ∃ p : G.Walk (d.dst i) (d.dst (d.breakPerm i)), p.IsPath ∧
      0 < p.length ∧ p.edgeSet = d.chainEdges (d.next i) := by
  rw [d.breakPerm_apply]
  obtain ⟨q, hq, hlen, _, hedges⟩ :=
    d.exists_segment (d.firstBad (d.next i)).property (d.reaches_firstBad (d.next i))
  refine ⟨q.copy (d.follows i) rfl, (Walk.isPath_copy ..).mpr hq, ?_, ?_⟩
  · simpa only [Walk.length_copy] using hlen
  · simpa only [Walk.edgeSet_copy] using hedges

/-- Cut a shrinking threading into positive, simple, edge-disjoint paths
starting at `d.dst i` and ending at the destination of the next break. -/
noncomputable def chains [Fintype E] : PathChains d := by
  choose p hp hl he using d.exists_chain
  refine ⟨d.breakPerm, p, hp, hl, fun _ => rfl, ?_⟩
  intro i a
  rw [he]
  change (∃ e : E, d.Reaches (d.next i) e ∧ s(d.src e, d.dst e) = a) ↔ _
  constructor
  · rintro ⟨e, hr, rfl⟩
    exact ⟨e, rfl, (d.reaches_next_break_iff i e).mp hr⟩
  · rintro ⟨e, rfl, hf⟩
    exact ⟨e, (d.reaches_next_break_iff i e).mpr hf, rfl⟩

end PathSeed
end EG
