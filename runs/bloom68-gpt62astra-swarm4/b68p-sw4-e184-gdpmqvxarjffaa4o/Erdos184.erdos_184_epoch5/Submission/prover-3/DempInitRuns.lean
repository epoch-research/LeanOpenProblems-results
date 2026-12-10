import Submission.DemandBasic
import Submission.DempInitTurn

/-! Maximal increasing runs give an edge partition into positive simple paths. -/

namespace Erdos184.Highmin.DP
open SimpleGraph Finset Relation

variable {E V : Type*} {G : SimpleGraph V} {T : Turn E V}

/-- A certificate that every transition grows the occupied region and that the new
vertex is outside the old region. -/
structure Geometry (T : Turn E V) (G : SimpleGraph V) where
  adj (e) : G.Adj (T.head e) (T.tail e)
  weight : E → ℕ
  inc {e f} : T.Next e f → weight e < weight f
  box : E → Set V
  head_mem (e) : T.head e ∈ box e
  tail_mem (e) : T.tail e ∈ box e
  nest {e f} : T.Next e f → box e ⊆ box f
  fresh {e f} : T.Next e f → T.head f ∉ box e

namespace Turn

def atom (T : Turn E V) (e : E) : Sym2 V := s(T.head e, T.tail e)

private theorem terminal_eq_of_reach {a b : E} (ha : T.Terminal a)
    (h : ReflTransGen T.Next a b) : a = b := by
  obtain h | ⟨c, hc, _⟩ := h.cases_head
  · exact h
  · exact (ha c hc).elim

private theorem same_terminal {a b c : E} (ha : T.Terminal a) (hb : T.Terminal b)
    (h₁ : ReflTransGen T.Next c a) (h₂ : ReflTransGen T.Next c b) : a = b := by
  have hu : Relator.RightUnique T.Next := fun _ _ _ h k => T.unique_next h k
  obtain h | h := ReflTransGen.total_of_right_unique hu h₁ h₂
  · exact terminal_eq_of_reach ha h
  · exact (terminal_eq_of_reach hb h).symm

end Turn

namespace Geometry
variable (B : Geometry T G)

/-- The prefix ending with a specified directed edge. Store the walk in reverse
order, so that extending the prefix is just `Walk.cons`. -/
private structure Run (B : Geometry T G) (e : E) where
  first : E
  stroke : Stroke G
  init : T.Initial first
  reach : ReflTransGen T.Next first e
  start : stroke.s = T.head e
  stop : stroke.t = T.tail first
  inside : ∀ x ∈ stroke.vert, x ∈ B.box e
  used : ∀ x, x ∈ stroke.edges ↔ ∃ d, ReflTransGen T.Next d e ∧ T.atom d = x

private def unitRun (e : E) (h : T.Initial e) : Run B e := by
  classical
  let w := (B.adj e).toWalk
  refine ⟨e, ⟨_, _, w, (B.adj e).isPath_toWalk, (B.adj e).ne⟩, h, .refl, rfl, rfl, ?_, ?_⟩
  · intro x hx
    change x ∈ w.support.toFinset at hx
    simp only [w, Adj.support_toWalk, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl
    · exact B.head_mem _
    · exact B.tail_mem _
  · intro x
    change x ∈ w.edges.toFinset ↔ _
    simp only [w, Adj.edges_toWalk, List.mem_toFinset, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨e, .refl, rfl⟩
    · rintro ⟨d, hd, he⟩
      rcases hd.cases_tail with rfl | ⟨a, _, ha⟩
      · exact he.symm
      · exact (h a ha).elim

private def extendRun {e f : E} (k : T.Next e f) (p : Run B e) : Run B f := by
  classical
  have pivot : p.stroke.s = T.tail f := p.start.trans k.2.1
  have a : G.Adj (T.head f) p.stroke.s := pivot ▸ B.adj f
  have hn : T.head f ∉ p.stroke.vert := fun h => B.fresh k (p.inside _ h)
  have hn' : T.head f ∉ p.stroke.walk.support := fun h => hn (List.mem_toFinset.mpr h)
  have ne : T.head f ≠ p.stroke.t := fun h => hn (h ▸ p.stroke.t_mem_vert)
  let w := Walk.cons a p.stroke.walk
  refine ⟨p.first, ⟨_, _, w, (Walk.cons_isPath_iff ..).mpr ⟨p.stroke.path, hn'⟩, ne⟩,
    p.init, p.reach.tail k, rfl, p.stop, ?_, ?_⟩
  · intro x hx
    change x ∈ w.support.toFinset at hx
    simp only [w, List.mem_toFinset, Walk.support_cons, List.mem_cons] at hx
    obtain rfl | hm := hx
    · exact B.head_mem _
    · exact B.nest k (p.inside _ (List.mem_toFinset.mpr hm))
  · intro x
    change x ∈ w.edges.toFinset ↔ _
    rw [show w.edges.toFinset = insert (T.atom f) p.stroke.edges by
      simp [w, Walk.edges_cons, pivot, Stroke.edges, Turn.atom]]
    rw [mem_insert, p.used]
    constructor
    · rintro (rfl | ⟨d, hd, he⟩)
      · exact ⟨f, .refl, rfl⟩
      · exact ⟨d, hd.tail k, he⟩
    · rintro ⟨d, hd, he⟩
      rcases hd.cases_tail with rfl | ⟨b, hb, hi⟩
      · exact Or.inl he.symm
      · exact Or.inr ⟨d, T.unique_prev hi k ▸ hb, he⟩

private theorem exists_run (e : E) : Nonempty (Run B e) := by
  classical
  induction n : B.weight e using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases h : ∃ d, T.Next d e
    · obtain ⟨d, hd⟩ := h
      obtain ⟨p⟩ := ih (B.weight d) (n ▸ B.inc hd) d rfl
      exact ⟨B.extendRun hd p⟩
    · exact ⟨B.unitRun e (not_exists.mp h)⟩

include B

private theorem exists_terminal [Fintype E] (e : E) :
    ∃ f, T.Terminal f ∧ ReflTransGen T.Next e f := by
  classical
  let S := univ.filter (fun d => ReflTransGen T.Next e d)
  have he : e ∈ S := mem_filter.mpr ⟨mem_univ _, .refl⟩
  obtain ⟨f, hf, hm⟩ := S.exists_max_image B.weight ⟨e, he⟩
  have hr := (mem_filter.mp hf).2
  refine ⟨f, ?_, hr⟩
  intro d hd
  exact (not_lt_of_ge (hm d (mem_filter.mpr ⟨mem_univ _, hr.tail hd⟩))) (B.inc hd)

open scoped Classical in
/-- Extract the maximal runs once the atomic edges have been identified with the graph. -/
theorem family [Fintype E] [Fintype V] (ainj : Function.Injective T.atom)
    (onto : ∀ x ∈ G.edgeFinset, ∃ e, T.atom e = x) : Nonempty (PathFamily G 8) := by
  classical
  let D := {d : E // T.Terminal d}
  let run (d : D) := (B.exists_run d.val).some
  let p (d : D) := (run d).stroke
  refine ⟨univ.image p, ?_, ?_, ?_⟩
  · intro a ha b hb hne
    obtain ⟨d, _, rfl⟩ := mem_image.mp ha
    obtain ⟨f, _, rfl⟩ := mem_image.mp hb
    refine disjoint_left.mpr (fun {x} hx hy => hne ?_)
    obtain ⟨i, hi, hix⟩ := ((run d).used x).mp hx
    obtain ⟨j, hj, hjx⟩ := ((run f).used x).mp hy
    cases ainj (hix.trans hjx.symm)
    exact congrArg p (Subtype.ext (Turn.same_terminal d.2 f.2 hi hj))
  · ext x
    constructor
    · intro hx
      obtain ⟨a, _, ha⟩ := mem_biUnion.mp hx
      exact a.edges_subset ha
    · intro hx
      obtain ⟨e, he⟩ := onto x hx
      obtain ⟨f, hf, hr⟩ := B.exists_terminal e
      let d : D := ⟨f, hf⟩
      exact mem_biUnion.mpr ⟨p d, mem_image_of_mem _ (mem_univ d), ((run d).used _).mpr ⟨e, hr, he⟩⟩
  · intro x
    rw [filter_image]
    apply le_trans card_image_le
    let U := univ.filter (fun d : D => x ∈ (p d).ends)
    let tag (d : D) : Bool × Bool × Bool := if (p d).s = x
      then (true, T.color d.val, T.endBit d.val) else (false, T.color (run d).first, false)
    have atStop {d : D} (hd : d ∈ U) (hs : (p d).s ≠ x) : (p d).t = x := by
      have h := (mem_filter.mp hd).2
      rcases mem_insert.mp h with h | h
      · exact (hs h.symm).elim
      · exact (mem_singleton.mp h).symm
    calc U.card ≤ (univ : Finset (Bool × Bool × Bool)).card := by
          apply card_le_card_of_injOn tag (fun _ _ => mem_univ _)
          intro a ha b hb h
          by_cases h₁ : (p a).s = x <;> by_cases h₂ : (p b).s = x <;>
            simp only [tag, h₁, h₂, if_true, if_false, Prod.mk.injEq, Bool.true_eq_false,
              Bool.false_eq_true, false_and, true_and, and_true] at h
          · have hr := (run a).start.symm.trans ((h₁.trans h₂.symm).trans (run b).start)
            exact Subtype.ext (T.terminal_unique a.2 b.2 hr h.1 h.2)
          · have hr := (run a).stop.symm.trans (((atStop ha h₁).trans (atStop hb h₂).symm).trans (run b).stop)
            have he := T.initial_unique (run a).init (run b).init hr h
            exact Subtype.ext (Turn.same_terminal a.2 b.2 (he ▸ (run a).reach) (run b).reach)
      _ = 8 := by simp

end Geometry
end Erdos184.Highmin.DP
