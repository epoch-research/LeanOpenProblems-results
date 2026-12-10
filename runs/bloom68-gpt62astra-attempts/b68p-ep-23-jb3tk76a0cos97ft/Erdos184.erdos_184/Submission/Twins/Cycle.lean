import Submission.Twins.Trimming
import Submission.Twins.Incidence
import Submission.Twins.Midpoint

/-! Glue two oriented, vertex-disjoint path bodies to a single simple cycle.
As seen from the two new midpoints the cycle is the union of two paths
with disjoint interiors. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG.Twins
variable {V : Type*} {G : SimpleGraph V}

open Classical in
private def bridges (p q : PathPiece G) (z w : V) : ES V :=
  {s(p.src,z), s(q.src,z), s(p.dst,w), s(q.dst,w)}

open Classical in
private lemma bridged_cycle (p q : PathPiece G) (hd : Disjoint (verts p) (verts q))
    {z w : V} (hwz : w ≠ z)
    (hzp : z ∉ p.walk.support) (hzq : z ∉ q.walk.support)
    (hwp : w ∉ p.walk.support) (hwq : w ∉ q.walk.support)
    (hpz : G.Adj p.src z) (hqz : G.Adj q.src z) (hpw : G.Adj p.dst w) (hqw : G.Adj q.dst w) :
    Good G ((PathE p ∪ PathE q) ∪ bridges p q z w) := by
  let a : G.Walk z w := .cons hpz.symm (p.walk.concat hpw)
  let b : G.Walk w z := .cons hqw.symm (q.walk.reverse.concat hqz)
  have ha : a.IsPath := (p.isPath.concat hwp hpw).cons (by simp [Walk.support_concat, hzp, hwz.symm])
  have hb : b.IsPath := (q.isPath.reverse.concat (by simpa) hqz).cons
    (by simp [Walk.support_concat, hwq, hwz])
  refine .inl ⟨z, a.append b, ha.isCycle_append hb ?_ (.inl (by simp [a, Walk.length_concat])), ?_⟩
  · apply List.disjoint_left.mpr
    intro x hx hy
    simp only [a, b, Walk.support_cons, List.tail_cons, Walk.support_concat, Walk.support_reverse,
      List.mem_append, List.mem_singleton, List.mem_reverse] at hx hy
    rcases hx with h | rfl
    · rcases hy with h' | rfl
      · exact disjoint_left.mp hd (mem_verts.mpr h) (mem_verts.mpr h')
      · exact hzp h
    · exact hy.elim hwq hwz
  · ext e
    simp only [a, b, Walk.edges_append, Walk.edges_cons, Walk.edges_concat, Walk.edges_reverse,
      List.concat_eq_append, List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_reverse,
      PathE, bridges, mem_union, mem_insert, mem_singleton,
      Sym2.eq_swap (a := z) (b := p.src), Sym2.eq_swap (a := w) (b := q.dst)]
    tauto

variable [Fintype V] {A : Finset V} {m : ℕ} {T : Classes G A m} (J : Layout T)

open Classical in
lemma close_pair (hm : 1024 ≤ m) {L : ℕ} {p q : PathPiece G} (hp : Body T.D J.S L p)
    (hq : Body T.D J.S L q) (hd : Disjoint (verts p) (verts q))
    (hl : T.col p.src = T.col q.src) (hr : T.col p.dst = T.col q.dst)
    (F : ES V) (hload : ∀ x ∈ T.D \ J.S, load F x ≤ 256 + 5*m^333333) :
    ∃ C : ES V, Good G ((PathE p ∪ PathE q) ∪ C) ∧ C ⊆ Zone G J.S T.W \ F ∧
      ∀ x ∉ J.S, load ((PathE p ∪ PathE q) ∪ C) x ≤ 5 * load (PathE p ∪ PathE q) x := by
  have funSep {x y : V} (hx : x ∈ p.walk.support) (hy : y ∈ q.walk.support) : x ≠ y :=
    hd.forall_ne_finset (mem_verts.mpr hx) (mem_verts.mpr hy)
  have pl := mem_sdiff.mpr ⟨hp.left, hp.outside _ p.walk.start_mem_support⟩
  have pr := mem_sdiff.mpr ⟨hp.right, hp.outside _ p.walk.end_mem_support⟩
  have ql := mem_sdiff.mpr ⟨hq.left, hq.outside _ q.walk.start_mem_support⟩
  have qr := mem_sdiff.mpr ⟨hq.right, hq.outside _ q.walk.end_mem_support⟩
  obtain ⟨z, hz, _, hpz, hqz, h₁, h₂⟩ := midpoint J hm pl ql
    (funSep p.walk.start_mem_support q.walk.start_mem_support) hl F ∅ (by simp) (hload _ pl) (hload _ ql)
  obtain ⟨w, hw, hnot, hpw, hqw, h₃, h₄⟩ := midpoint J hm pr qr
    (funSep p.walk.end_mem_support q.walk.end_mem_support) hr F {z} (by simp) (hload _ pr) (hload _ qr)
  have hwz : w ≠ z := by simpa using hnot
  refine ⟨bridges p q z w, bridged_cycle p q hd hwz
    (fun h => hp.outside _ h hz) (fun h => hq.outside _ h hz)
    (fun h => hp.outside _ h hw) (fun h => hq.outside _ h hw) hpz hqz hpw hqw,
    by simp only [bridges, insert_subset_iff, singleton_subset_iff]; exact ⟨h₁, h₂, h₃, h₄⟩, ?_⟩
  intro x hx
  apply charge_links _ _ card_le_four
  intro e he hxe
  have charge {t v : V} (hv : v ∈ J.S) (ht : t ∈ p.walk.support ∨ t ∈ q.walk.support)
      (heq : e = s(t,v)) : ∃ f ∈ PathE p ∪ PathE q, x ∈ f := by
    subst e
    have hxt : x = t := (Sym2.mem_iff.mp hxe).resolve_right (fun h => hx (h ▸ hv))
    subst x
    rcases ht with ht | ht
    · obtain ⟨f, hf, htf⟩ := incident hp.ne ht
      exact ⟨f, mem_union_left _ hf, htf⟩
    · obtain ⟨f, hf, htf⟩ := incident hq.ne ht
      exact ⟨f, mem_union_right _ hf, htf⟩
  simp only [mem_insert, mem_singleton] at he
  rcases he with h | h | h | h
  · exact charge hz (.inl p.walk.start_mem_support) h
  · exact charge hz (.inr q.walk.start_mem_support) h
  · exact charge hw (.inl p.walk.end_mem_support) h
  · exact charge hw (.inr q.walk.end_mem_support) h

end EG.Twins
