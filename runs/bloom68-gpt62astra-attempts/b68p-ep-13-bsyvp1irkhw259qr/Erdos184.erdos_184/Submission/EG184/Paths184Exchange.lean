import Submission.EG184.CyclePack184

/-!
# Moving a path start across one unused edge

The edge accounting here is in *multisets*: an equality records disjointness as
well as coverage when the target has no repeated edge. Empty paths are allowed
as spare starts during the construction, and are removed from the final answer.
-/

open SimpleGraph

namespace EG184Work.PathPartition

variable {V : Type*} {G : SimpleGraph V}

/-- A simple path, bundled with its ordered endpoints. -/
structure Part (G : SimpleGraph V) where
  start : V
  finish : V
  walk : G.Walk start finish
  simple : walk.IsPath

/-- The multiset of undirected edges of a part. -/
def Part.es (P : Part G) : Multiset (Sym2 V) := P.walk.edges

abbrev edges (D : Multiset (Part G)) := D.bind Part.es
abbrev starts (D : Multiset (Part G)) := D.map Part.start
abbrev ends (D : Multiset (Part G)) := D.map Part.finish

@[simp] theorem edges_cons (P : Part G) (S) : edges (P ::ₘ S) = P.es + edges S :=
  Multiset.cons_bind ..
@[simp] theorem starts_cons (P : Part G) (S) : starts (P ::ₘ S) = P.start ::ₘ starts S :=
  Multiset.map_cons ..
@[simp] theorem ends_cons (P : Part G) (S) : ends (P ::ₘ S) = P.finish ::ₘ ends S :=
  Multiset.map_cons ..

/-- A spare path with no edges. -/
def Part.empty (G : SimpleGraph V) (v : V) : Part G := ⟨v, v, .nil, by simp⟩

/-- If `v` lies on `P`, write `P = k · wv · r`. Reversing `k` gives the
simple path `reverse k · (start P)v · r`. Its new start is the predecessor `w`
of `v`; the only edge left to insert is `wv`. -/
private theorem rotate (P : Part G) {v : V} (h : G.Adj P.start v) (hm : v ∈ P.walk.support) :
    ∃ Q : Part G, G.Adj Q.start v ∧ Q.finish = P.finish ∧ s(Q.start, v) ∈ P.es ∧
      s(Q.start, v) ::ₘ Q.es = s(P.start, v) ::ₘ P.es := by
  obtain ⟨q, r, hqr⟩ := Walk.mem_support_iff_exists_append.mp hm
  let k := q.dropLast
  have hw : G.Adj q.penultimate v := q.adj_penultimate (Walk.not_nil_of_ne h.ne)
  have hsplit : P.walk = k.append (r.cons hw) := by
    rw [← Walk.concat_append, Walk.concat_dropLast]; exact hqr
  let z := k.reverse.append (r.cons h)
  have hz : z.IsPath := by
    have hp := P.simple.support_nodup
    simp only [hsplit, Walk.support_append, Walk.support_cons, List.tail_cons] at hp
    apply Walk.IsPath.mk'
    simpa only [z, Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse]
      using (k.support.reverse_perm.append_right r.support).nodup_iff.mpr hp
  refine ⟨⟨_, _, z, hz⟩, hw, rfl, ?_, ?_⟩
  · simp [Part.es, hsplit]
  · change s(q.penultimate, v) ::ₘ (z.edges : Multiset (Sym2 V)) = _
    simp only [Part.es, hsplit, z, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse,
      ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_reverse, ← Multiset.singleton_add]
    ac_rfl

/-- Exchange lemma with only *local* spare starts required. `A` is active;
`S` consists of the other paths. Every neighbor of the pivot `v` whose edge
has already been used has a spare start in `S`. In the rotation case one
spare is consumed, making this an induction on `S.card`, not on edges. -/
private theorem exchange (A : Part G) (S : Multiset (Part G)) {v : V}
    (h : G.Adj A.start v) (hn : (s(A.start, v) ::ₘ (A.es + edges S)).Nodup)
    (hsp : ∀ w, s(w, v) ∈ A.es + edges S → w ∈ starts S) :
    ∃ D : Multiset (Part G), edges D = s(A.start, v) ::ₘ (A.es + edges S) ∧
      starts D = v ::ₘ starts S ∧ ends D = A.finish ::ₘ ends S := by
  classical
  by_cases hm : v ∈ A.walk.support
  · obtain ⟨Q, hQ, hfin, he, hrot⟩ := rotate A h hm
    have hws := hsp Q.start (Multiset.mem_add.mpr (Or.inl he))
    obtain ⟨B, hB, hb⟩ := Multiset.mem_map.mp hws
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem hB
    have hnd := (Multiset.nodup_add.mp (Multiset.nodup_cons.mp hn).2).2
    have hno : s(Q.start, v) ∉ edges (B ::ₘ T) := Multiset.disjoint_left.mp hnd.2 he
    have hn' : (s(B.start, v) ::ₘ (B.es + edges T)).Nodup := by
      rw [hb, ← edges_cons]; exact Multiset.nodup_cons.mpr ⟨hno, hnd.1⟩
    have hsp' (w) (hw : s(w, v) ∈ B.es + edges T) : w ∈ starts T := by
      have hw' : s(w, v) ∈ edges (B ::ₘ T) := by simpa [edges] using hw
      have H := hsp w (Multiset.mem_add.mpr (Or.inr hw'))
      change w ∈ (B ::ₘ T).map Part.start at H
      rw [Multiset.map_cons, Multiset.mem_cons] at H
      exact H.resolve_left (fun heq ↦ hno (by simpa only [heq, hb] using hw'))
    obtain ⟨D, hE, hS, hF⟩ := exchange B T (hb ▸ hQ) hn' hsp'
    refine ⟨Q ::ₘ D, ?_, ?_, ?_⟩
    · rw [edges_cons]
      rw [hE, hb, Multiset.add_cons, ← Multiset.cons_add, hrot, Multiset.cons_add, edges_cons]
    · simp only [starts, Multiset.map_cons] at hS ⊢
      rw [hS, hb, Multiset.cons_swap]
    · simp only [ends, Multiset.map_cons] at hF ⊢
      rw [hF, hfin]
  · let Q : Part G := ⟨v, _, A.walk.cons h.symm, (Walk.cons_isPath_iff ..).mpr ⟨A.simple, hm⟩⟩
    refine ⟨Q ::ₘ S, ?_, by simp [Q], by simp [Q]⟩
    rw [edges_cons]
    change (s(v, A.start) ::ₘ A.es) + edges S = _
    rw [Sym2.eq_swap (a := v), Multiset.cons_add]
termination_by S.card

/-- Insert an edge in the presence of a full collection of spare starts.
The other ends are unchanged as a multiset. -/
theorem insert_step {u v : V} (h : G.Adj u v) (D : Multiset (Part G)) (M : Multiset V)
    (hs : starts D = u ::ₘ M) (hM : ∀ x, x ∈ M) (hn : (s(u,v) ::ₘ edges D).Nodup) :
    ∃ D' : Multiset (Part G), edges D' = s(u,v) ::ₘ edges D ∧
      starts D' = v ::ₘ M ∧ ends D' = ends D := by
  have hu : u ∈ starts D := hs ▸ Multiset.mem_cons_self ..
  obtain ⟨A, ha, hau⟩ := Multiset.mem_map.mp hu
  obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem ha
  subst u
  rw [starts_cons] at hs
  rw [edges_cons] at hn
  have hm : starts S = M := (Multiset.cons_inj_right A.start).mp hs
  simpa only [edges_cons, ends_cons, hm] using
    exchange A S h hn fun w _ ↦ hm ▸ hM w

end EG184Work.PathPartition
