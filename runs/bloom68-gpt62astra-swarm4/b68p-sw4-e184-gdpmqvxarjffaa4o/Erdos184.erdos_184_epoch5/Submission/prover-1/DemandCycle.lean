import Submission.DemandLinks

/-! Concatenating the requested data paths with the paths through the reservoir. -/
open SimpleGraph Finset
namespace Erdos184.Highmin
open scoped Classical
variable {V ι : Type*} {G : SimpleGraph V}

private lemma tail_ne {u v x : V} {p : G.Walk u v} (hp : p.IsPath)
    (hx : x ∈ p.support.tail) : x ≠ u := by
  rintro rfl
  have hn := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at hn
  exact hn.1 hx

private lemma path_join {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (hi : ∀ x, x ∈ p.support → x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
  exact ⟨hp.support_nodup,hq.support_nodup.tail,fun x hx hy =>
    tail_ne hq hy (hi x hx (List.mem_of_mem_tail hy))⟩

private lemma close_paths {u v : V} {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hi : ∀ x, x ∈ p.support → x ∈ q.support → x = u ∨ x = v)
    (hl : 1 < q.length) : (p.append q.reverse).IsCycle := by
  apply hp.isCycle_append hq.reverse _ (Or.inr (by simpa using hl))
  intro x hx hy
  have hp' : x ∈ p.support := List.mem_of_mem_tail hx
  have hq' : x ∈ q.support := by simpa using (List.mem_of_mem_tail hy : x ∈ q.reverse.support)
  exact (hi x hp' hq').elim (tail_ne hp hx) (tail_ne hq.reverse hy)

private lemma double_assemble (p q : Stroke G) {U : Finset V} (hdisj : Disjoint p.vert q.vert)
    (hpU : Disjoint p.vert U) (hqU : Disjoint q.vert U)
    (P : G.Walk p.s q.s) (Q : G.Walk p.t q.t) (hp : P.IsPath) (hq : Q.IsPath)
    (hPs : ∀ x ∈ P.support, x = p.s ∨ x = q.s ∨ x ∈ U)
    (hQs : ∀ x ∈ Q.support, x = p.t ∨ x = q.t ∨ x ∈ U)
    (hPQ : ∀ x ∈ U, x ∈ P.support → x ∈ Q.support → False) :
    ∃ (v : V) (z : G.Walk v v), z.IsCycle ∧
      z.edges.toFinset = p.edges ∪ q.edges ∪ P.edges.toFinset ∪ Q.edges.toFinset := by
  classical
  have hpv {x} (h : x ∈ p.walk.support) : x ∈ p.vert := List.mem_toFinset.mpr h
  have hqv {x} (h : x ∈ q.walk.support) : x ∈ q.vert := List.mem_toFinset.mpr h
  have diff : ∀ x ∈ p.vert, x ∈ q.vert → False := fun _ ha => Finset.disjoint_left.mp hdisj ha
  have dp : ∀ x ∈ p.vert, x ∈ U → False := fun _ ha => Finset.disjoint_left.mp hpU ha
  have dq : ∀ x ∈ q.vert, x ∈ U → False := fun _ ha => Finset.disjoint_left.mp hqU ha
  have h1 : ∀ x, x ∈ P.support → x ∈ q.walk.support → x = q.s := by
    intro x hx hxq
    rcases hPs x hx with rfl|rfl|hU
    · exact False.elim (diff p.s p.s_mem_vert (hqv hxq))
    · rfl
    · exact False.elim (dq x (hqv hxq) hU)
  let pq := P.append q.walk
  have hpq : pq.IsPath := path_join hp q.path h1
  have hsQ : ∀ x, x ∈ pq.support → x ∈ Q.reverse.support → x = q.t := by
    intro x hx hy
    have hx' := (Walk.mem_support_append_iff ..).mp (show x ∈ (P.append q.walk).support from hx)
    have hy' : x ∈ Q.support := by simpa using hy
    rcases hQs x hy' with he | he | hU
    · subst x
      rcases hx' with hP|hq'
      · rcases hPs p.t hP with he | he | hU
        · exact (p.ne he.symm).elim
        · exact (diff p.t p.t_mem_vert (he ▸ q.s_mem_vert)).elim
        · exact (dp p.t p.t_mem_vert hU).elim
      · exact (diff p.t p.t_mem_vert (hqv hq')).elim
    · exact he
    · rcases hx' with hP|hq'
      · exact (hPQ x hU hP hy').elim
      · exact (dq x (hqv hq') hU).elim
  let alt := pq.append Q.reverse
  have halt : alt.IsPath := path_join hpq hq.reverse hsQ
  have hmeet : ∀ x, x ∈ p.walk.support → x ∈ alt.support → x = p.s ∨ x = p.t := by
    intro x hxp hx
    obtain hpq'|hq' := (Walk.mem_support_append_iff ..).mp (show x ∈ (pq.append Q.reverse).support from hx)
    · obtain hP | hq' := (Walk.mem_support_append_iff ..).mp (show x ∈ (P.append q.walk).support from hpq')
      · rcases hPs _ hP with he|he|hu
        · exact Or.inl he
        · exact (diff x (hpv hxp) (he ▸ q.s_mem_vert)).elim
        · exact (dp x (hpv hxp) hu).elim
      · exact (diff x (hpv hxp) (hqv hq')).elim
    · rcases hQs x (by simpa using hq') with he|he|hu
      · exact Or.inr he
      · exact (diff x (hpv hxp) (he ▸ q.t_mem_vert)).elim
      · exact (dp x (hpv hxp) hu).elim
  have hPne : p.s ≠ q.s := fun he => diff p.s p.s_mem_vert (he ▸ q.s_mem_vert)
  have hpLen := (Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := P) hPne))
  have hqLen := (Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (p := q.walk) q.ne))
  have hLen : 1 < alt.length := by simp only [alt,pq,Walk.length_append,Walk.length_reverse]; omega
  refine ⟨p.s,p.walk.append alt.reverse,close_paths p.path halt hmeet hLen,?_⟩
  ext x
  simp [alt,pq,Stroke.edges,or_assoc,or_comm,or_left_comm]

/-- For a data request the two links go from `a` to `b`, and `e` to `f` (the second
is trivial for a single). Every internal vertex of each is reserved, none of the data
vertices are reserved, and the mate paths have disjoint reserved supports. -/
theorem Req.graft {r : Req G} {U : Finset V} {c : V → ι} (hr : r.ok c)
    (hd : Disjoint r.verts U)
    (P : G.Walk r.a r.b) (Q : G.Walk r.e r.f) (hp : P.IsPath) (hq : Q.IsPath)
    (hPs : ∀ x ∈ P.support, x = r.a ∨ x = r.b ∨ x ∈ U)
    (hQs : ∀ x ∈ Q.support, x = r.e ∨ x = r.f ∨ x ∈ U)
    (hPQ : ∀ x ∈ U, x ∈ P.support → x ∈ Q.support → False) (hl : 1 < P.length) :
    ∃ (v : V) (z : G.Walk v v), z.IsCycle ∧
      z.edges.toFinset = r.edges ∪ P.edges.toFinset ∪ Q.edges.toFinset := by
  cases r with
  | single p =>
    change G.Walk p.s p.t at P
    change G.Walk p.s p.s at Q
    have hnil : Q.Nil := Walk.isPath_iff_nil.mp hq
    have heq : Q.edges = [] := by simp [hnil.eq_nil]
    refine ⟨p.s,p.walk.append P.reverse,close_paths p.path hp ?_ hl,?_⟩
    · intro x hxp hxP
      rcases hPs x hxP with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact (Finset.disjoint_left.mp hd (List.mem_toFinset.mpr hxp) h).elim
    · change (p.walk.append P.reverse).edges.toFinset = p.walk.edges.toFinset ∪ P.edges.toFinset ∪ Q.edges.toFinset
      rw [Walk.edges_append, Walk.edges_reverse, heq]
      simp
  | double p q =>
    exact double_assemble p q hr.2.2 (hd.mono_left subset_union_left)
      (hd.mono_left subset_union_right) P Q hp hq hPs hQs hPQ

end Erdos184.Highmin
