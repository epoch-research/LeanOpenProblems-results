import Submission.EG.ProxyEdges
import Submission.EG.ClosePacketWords

/-! Cut a simple cycle at its aggregate proxy, independently of the start
chosen in the atom. The two seams of concatenation are tracked explicitly. -/
namespace EG.Proxy
open Route

private theorem ring_close {l : List ℕ} {a b : ℕ} (hf : l.head? = some a)
    (hl : l.getLast? = some b) : ring l = line l ++ [s(b,a)] := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hf
  change line ((a :: t) ++ [a]) = _
  rw [CyclicWord.line_append hl (show [a].head? = some a from rfl)]
  simp [line]

/-- Two nonempty blocks make a ring from their two lines and two seams. -/
theorem ring_seams {u v : List ℕ} {a b c d : ℕ} (uf : u.head? = some a) (ul : u.getLast? = some b)
    (vf : v.head? = some c) (vl : v.getLast? = some d) :
    (ring (u ++ v)).toFinset = pathEdges u ∪ pathEdges v ∪ {s(b,c), s(d,a)} := by
  have un : u ≠ [] := by rintro rfl; simp at uf
  have vn : v ≠ [] := by rintro rfl; simp at vf
  rw [ring_close ((List.head?_append_of_ne_nil u un).trans uf)
    ((List.getLast?_append_of_ne_nil u vn).trans vl), CyclicWord.line_append ul vf]
  ext e
  simp only [pathEdges, List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem ring_append_comm (u v : List ℕ) : (ring (u ++ v)).toFinset = (ring (v ++ u)).toFinset := by
  by_cases hu : u = []; · simp [hu]
  by_cases hv : v = []; · simp [hv]
  have uf := List.head?_eq_some_head hu
  have ul := List.getLast?_eq_some_getLast hu
  have vf := List.head?_eq_some_head hv
  have vl := List.getLast?_eq_some_getLast hv
  rw [ring_seams uf ul vf vl, ring_seams vf vl uf ul]
  ext e
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem vertex_in_line {e : Edge} {z : ℕ} (hz : z ∈ e) : ∀ {l : List ℕ}, e ∈ line l → z ∈ l
  | [], he => by simp [line] at he
  | [_], he => by simp [line] at he
  | a :: b :: bs, he => by
    rcases List.mem_cons.mp he with rfl | ht
    · simp only [List.mem_cons]; exact (Sym2.mem_iff.mp hz).imp_right Or.inl
    · exact List.mem_cons_of_mem _ (vertex_in_line hz ht)

private theorem vertex_in_ring {e : Edge} {z : ℕ} {l : List ℕ} (hz : z ∈ e) (he : e ∈ ring l) : z ∈ l := by
  cases l with
  | nil => simp [ring] at he
  | cons a as =>
    rcases List.mem_append.mp (vertex_in_line hz he) with h | h
    · exact h
    · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))

private theorem head_edge (v : ℕ) (t : List ℕ) : ∃ e ∈ (ring (v :: t)).toFinset, v ∈ e := by
  cases t with
  | nil => exact ⟨s(v,v), List.mem_toFinset.mpr (.head _), Sym2.mem_mk_left ..⟩
  | cons x xs => exact ⟨s(v,x), List.mem_toFinset.mpr (.head _), Sym2.mem_mk_left ..⟩

theorem vertex_on_ring {v : ℕ} {l : List ℕ} (hv : v ∈ l) : ∃ e ∈ (ring l).toFinset, v ∈ e := by
  obtain ⟨u, t, rfl⟩ := List.append_of_mem hv
  rw [ring_append_comm]
  exact head_edge v (t ++ u)

/-- A cycle cut at `p`; its body goes from `x` to `y` and omits `p`. -/
structure Visit (p : ℕ) (A : Edges) where
  body : List ℕ
  x : ℕ
  y : ℕ
  first : body.head? = some x
  last : body.getLast? = some y
  simple : body.Nodup
  long : 2 ≤ body.length
  miss : p ∉ body
  ring_eq : A = (ring (p :: body)).toFinset

theorem cut {p : ℕ} {l : List ℕ} (hn : l.Nodup) (hl : 3 ≤ l.length) (hp : p ∈ l) :
    Nonempty (Visit p (ring l).toFinset) := by
  obtain ⟨u, t, rfl⟩ := List.append_of_mem hp
  have nd := List.nodup_append_comm.mp hn
  change (p :: (t ++ u)).Nodup at nd
  have hlen : 2 ≤ (t ++ u).length := by simp only [List.length_append, List.length_cons] at hl ⊢; omega
  have hne : t ++ u ≠ [] := List.length_pos_iff.mp (by omega)
  exact ⟨⟨t ++ u, _, _, List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne,
    (List.nodup_cons.mp nd).2, hlen, (List.nodup_cons.mp nd).1, ring_append_comm u (p :: t)⟩⟩

variable {p : ℕ} {A : Edges}

theorem Visit.x_mem (c : Visit p A) : c.x ∈ c.body := by
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp c.first; simp [ht]

theorem Visit.y_mem (c : Visit p A) : c.y ∈ c.body := by
  obtain ⟨t, ht⟩ := List.getLast?_eq_some_iff.mp c.last; simp [ht]

theorem Visit.distinct (c : Visit p A) : c.x ≠ c.y := by
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp c.first
  have htne : t ≠ [] := by rintro rfl; have := c.long; simp [ht] at this
  have hlast : t.getLast? = some c.y := by simpa only [ht, List.getLast?_cons_of_ne_nil htne] using c.last
  obtain ⟨u, hu⟩ := List.getLast?_eq_some_iff.mp hlast
  have hn : (c.x :: t).Nodup := ht ▸ c.simple
  intro he
  exact (List.nodup_cons.mp hn).1 (by rw [he, hu]; simp)

theorem Visit.spokes (c : Visit p A) : A = pathEdges c.body ∪ {s(c.x,p), s(c.y,p)} := by
  refine c.ring_eq.trans ?_
  rw [show p :: c.body = [p] ++ c.body from rfl,
    ring_seams (show [p].head? = some p from rfl) (show [p].getLast? = some p from rfl) c.first c.last,
    Sym2.eq_swap (a := p) (b := c.x)]
  simp [pathEdges, line]

theorem Visit.x_edge (c : Visit p A) : s(c.x,p) ∈ A :=
  (congrArg (s(c.x,p) ∈ ·) c.spokes).mpr (by simp)

theorem Visit.y_edge (c : Visit p A) : s(c.y,p) ∈ A :=
  (congrArg (s(c.y,p) ∈ ·) c.spokes).mpr (by simp)

/-- Internal quotient-body edges are decoded identically. -/
theorem decode_line (port : ℕ → ℕ) {l : List ℕ} (hp : p ∉ l) :
    (pathEdges l).image (decode p port) = pathEdges l := by
  refine (Finset.image_congr (g := id) fun e he => decode_fixed port (fun h => hp ?_)).trans Finset.image_id
  exact vertex_in_line h (List.mem_toFinset.mp he)

theorem decode_ring (port : ℕ → ℕ) {l : List ℕ} (hp : p ∉ l) :
    (ring l).toFinset.image (decode p port) = (ring l).toFinset := by
  refine (Finset.image_congr (g := id) fun e he => decode_fixed port (fun h => hp ?_)).trans Finset.image_id
  exact vertex_in_ring h (List.mem_toFinset.mp he)

end EG.Proxy
