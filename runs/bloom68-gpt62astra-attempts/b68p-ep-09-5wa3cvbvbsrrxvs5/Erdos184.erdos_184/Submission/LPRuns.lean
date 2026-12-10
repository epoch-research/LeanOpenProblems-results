import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Cutting a permutation of edges at marked turns. `point e` is the vertex
just after traversing `e`. A run grows inside nested regions, with its new
endpoint outside the previous region. The regions supply a finite rank in
both directions; there is no need to choose a basepoint on a cyclic orbit. -/
namespace EG.LP
open SimpleGraph Finset
noncomputable section

variable {V E : Type*} {G : SimpleGraph V}

structure System (G : SimpleGraph V) (E : Type*) where
  next : Equiv.Perm E
  point : E → V
  cut : E → Prop
  adj : ∀ e, G.Adj (point (next.symm e)) (point e)
  region : E → Finset V
  enter_mem : ∀ e, point (next.symm e) ∈ region e
  exit_mem : ∀ e, point e ∈ region e
  grow : ∀ e, ¬cut e → region e ⊆ region (next e) ∧ point (next e) ∉ region e

namespace System
variable (D : System G E)

def edge (e : E) := s(D.point (D.next.symm e), D.point e)

def Step (a b : E) : Prop := ¬D.cut a ∧ D.next a = b

abbrev Reaches := Relation.ReflTransGen D.Step

/-- Cardinal rank strictly increases along the uncut part of an orbit. -/
theorem rank_lt {a b : E} (h : D.Step a b) : (D.region a).card < (D.region b).card := by
  obtain ⟨ha,rfl⟩ := h
  obtain ⟨hsub, hout⟩ := D.grow a ha
  exact card_lt_card ((ssubset_iff_of_subset hsub).2 ⟨_, D.exit_mem _, hout⟩)

/-- Every edge reaches a cut on its own orbit, including when it is already a cut. -/
theorem reaches_cut [Fintype V] (e : E) : ∃ b, D.Reaches e b ∧ D.cut b := by
  classical
  by_cases he : D.cut e
  · exact ⟨e, .refl, he⟩
  · have step : D.Step e (D.next e) := ⟨he,rfl⟩
    obtain ⟨b,hb,hcut⟩ := reaches_cut (D.next e)
    exact ⟨b, hb.head step, hcut⟩
termination_by Fintype.card V - (D.region e).card
decreasing_by
  have hlt := D.rank_lt step
  have hle := (D.region (D.next e)).card_le_univ
  omega

private theorem stopped {a b : E} (h : D.Reaches a b) (ha : D.cut a) : a = b := by
  rcases h.cases_head with h|⟨_,h,_⟩
  · exact h
  · exact (h.1 ha).elim

theorem cut_unique {a b c : E} (hb : D.Reaches a b) (hc : D.Reaches a c)
    (cb : D.cut b) (cc : D.cut c) : b = c := by
  have det : Relator.RightUnique D.Step := by
    intro a b c h k; exact h.2.symm.trans k.2
  rcases Relation.ReflTransGen.total_of_right_unique det hb hc with h|h
  · exact D.stopped h cb
  · exact (D.stopped h cc).symm

private theorem reaches_pred {t e : E} : D.Reaches t e ↔
    t = e ∨ D.Reaches t (D.next.symm e) ∧ ¬D.cut (D.next.symm e) := by
  constructor
  · intro h
    rcases h.cases_tail with h | ⟨a,hta,ha⟩
    · exact Or.inl h.symm
    · obtain rfl : a = D.next.symm e := D.next.eq_symm_apply.mpr ha.2
      exact Or.inr ⟨hta, ha.1⟩
  · rintro (rfl | ⟨ht,hn⟩)
    · exact .refl
    · exact ht.tail ⟨hn, D.next.apply_symm_apply e⟩

/-- The part of the current run up to and including edge `e`. The start
index is the preceding cut (not the first edge). -/
structure Run (e : E) where
  start : {a // D.cut a}
  first_reaches : D.Reaches (D.next start.val) e
  walk : G.Walk (D.point start.val) (D.point e)
  simple : walk.IsPath
  apart : D.point start.val ≠ D.point e
  within : ∀ v ∈ walk.support, v ∈ D.region e
  edges_iff : ∀ q, q ∈ walk.edges ↔ ∃ t, D.Reaches t e ∧ D.edge t = q

private theorem exists_run (e : E) : Nonempty (D.Run e) := by
  classical
  let a := D.next.symm e
  have hn : D.next a = e := D.next.apply_symm_apply _
  have adj : G.Adj (D.point a) (D.point e) := D.adj e
  by_cases ha : D.cut a
  · refine ⟨⟨⟨a,ha⟩, ?_, adj.toWalk, Walk.IsPath.of_adj adj, adj.ne, ?_, ?_⟩⟩
    · change D.Reaches (D.next a) e
      rw [hn]
    · intro v hv
      simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl|rfl
      · exact D.enter_mem _
      · exact D.exit_mem _
    · intro q
      rw [Adj.edges_toWalk, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨e, .refl, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        rcases D.reaches_pred.mp ht with rfl | ⟨_,hc⟩
        · rfl
        · exact (hc ha).elim
  · have step : D.Step a e := ⟨ha,hn⟩
    obtain ⟨sub, outside⟩ := D.grow a ha
    rw [hn] at sub outside
    obtain ⟨r⟩ := exists_run a
    have fresh : D.point e ∉ r.walk.support := fun h ↦ outside (r.within _ h)
    refine ⟨⟨r.start, r.first_reaches.tail step, r.walk.concat adj,
      r.simple.concat fresh adj, ?_, ?_, ?_⟩⟩
    · exact fun h ↦ fresh (h ▸ r.walk.start_mem_support)
    · intro v hv
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with h|rfl
      · exact sub (r.within _ h)
      · exact D.exit_mem _
    · intro q
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton, r.edges_iff]
      constructor
      · rintro (⟨t,ht,rfl⟩ | rfl)
        · exact ⟨t, ht.tail step, rfl⟩
        · exact ⟨e, .refl, rfl⟩
      · rintro ⟨t,ht,rfl⟩
        rcases D.reaches_pred.mp ht with rfl | ⟨h,_⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨_,h,rfl⟩
termination_by (D.region e).card
decreasing_by exact D.rank_lt step

def run (e : E) : D.Run e := (D.exists_run e).some

/-- Distinct completed runs also have distinct starting cuts: the successor
of a common starting cut would reach two different terminal cuts. -/
theorem start_injective : Function.Injective (fun b : {e // D.cut e} ↦ (D.run b.val).start) := by
  intro b c h
  have hb := (D.run b.val).first_reaches
  rw [show (D.run b.val).start = (D.run c.val).start from h] at hb
  exact Subtype.ext (D.cut_unique hb (D.run c.val).first_reaches b.property c.property)

theorem cover [Fintype V] (e : E) : ∃ b : {e // D.cut e}, D.edge e ∈ (D.run b.val).walk.edges := by
  obtain ⟨b,hr,hc⟩ := D.reaches_cut e
  exact ⟨⟨b,hc⟩, ((D.run b).edges_iff _).2 ⟨e,hr,rfl⟩⟩

theorem disjoint [DecidableEq V] (hinj : Function.Injective D.edge) {b c : {e // D.cut e}} (hne : b ≠ c) :
    Disjoint (D.run b.val).walk.edges.toFinset (D.run c.val).walk.edges.toFinset := by
  apply Finset.disjoint_left.mpr
  intro q hb hc
  obtain ⟨t,ht,rfl⟩ := ((D.run b.val).edges_iff q).1 (List.mem_toFinset.mp hb)
  obtain ⟨s,hs,eq⟩ := ((D.run c.val).edges_iff _).1 (List.mem_toFinset.mp hc)
  obtain rfl : s = t := hinj eq
  exact hne (Subtype.ext (D.cut_unique ht hs b.property c.property))

end System
end
end EG.LP
