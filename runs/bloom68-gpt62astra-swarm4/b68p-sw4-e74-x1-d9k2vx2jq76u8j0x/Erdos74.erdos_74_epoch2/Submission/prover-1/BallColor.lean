import FormalConjecturesUtil

/-! # Coloring a finite union of graph balls -/

namespace Erdos74
open SimpleGraph

private theorem expandWalk {A V : Type*} {K : SimpleGraph A} {H : SimpleGraph V}
    (f : A → V) (s : ℕ)
    (h : ∀ {a b}, K.Adj a b → ∃ w : H.Walk (f a) (f b), w.length ≤ s)
    {a b} (p : K.Walk a b) : ∃ q : H.Walk (f a) (f b), q.length ≤ s * p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons e p ih =>
    obtain ⟨u, hu⟩ := h e
    obtain ⟨w, hw⟩ := ih
    exact ⟨u.append w, by simp only [Walk.length_append, Walk.length_cons, Nat.mul_add]; omega⟩

/-- Parity of distance from a root colors the part visible from that root,
provided that short closed walks are even. -/
private theorem parity_dist_ne {V : Type*} {H : SimpleGraph V} {d L : ℕ} {a x y : V}
    (hs : 2*d+1 ≤ L) (heven : ∀ (t : V) (w : H.Walk t t), w.length ≤ L → Even w.length)
    (hx : ∃ p : H.Walk a x, p.length ≤ d) (hy : ∃ p : H.Walk a y, p.length ≤ d)
    (h : H.Adj x y) : H.dist a x % 2 ≠ H.dist a y % 2 := by
  obtain ⟨p, hp⟩ := hx
  obtain ⟨q, hq⟩ := hy
  obtain ⟨s, hs'⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨t, ht⟩ := q.reachable.exists_walk_length_eq_dist
  have sx := (dist_le p).trans hp
  have sy := (dist_le q).trans hq
  have wl : ((s.concat h).append t.reverse).length = H.dist a x + 1 + H.dist a y := by
    simp [hs', ht]
  obtain ⟨k, hk⟩ := heven a ((s.concat h).append t.reverse) (by omega)
  omega

/-- A collection of balls around a finite set of centers can be colored with
 two colors if all sufficiently short closed walks in the ambient graph are even. -/
theorem ballColor {V : Type*} (H : SimpleGraph V) (T : Finset V) (r L : ℕ)
    (hsize : 2 * ((2*r+1)*T.card+r)+1 ≤ L)
    (hcycles : ∀ (v : V) (w : H.Walk v v), w.length ≤ L → Even w.length) :
    ∃ c : V → Fin 2, ∀ {x y : V}, (∃ t ∈ T, ∃ w : H.Walk t x, w.length ≤ r) →
      (∃ t ∈ T, ∃ w : H.Walk t y, w.length ≤ r) → H.Adj x y → c x ≠ c y := by
  classical
  let s := 2*r+1
  let K : SimpleGraph T := {
    Adj := fun a b ↦ a ≠ b ∧ ∃ p : H.Walk a.val b.val, p.length ≤ s
    symm := ⟨fun {a b} ⟨hab,p,hp⟩ ↦ ⟨hab.symm, p.reverse, by simpa using hp⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let near (x : V) : Prop := ∃ t ∈ T, ∃ w : H.Walk t x, w.length ≤ r
  let ctr (x : {v // near v}) : T := ⟨x.prop.choose, x.prop.choose_spec.1⟩
  have hc (x : {v // near v}) : ∃ w : H.Walk (ctr x).val x.val, w.length ≤ r :=
    x.prop.choose_spec.2
  let rep (C : K.ConnectedComponent) : T := C.exists_rep.choose
  have hrep (a : T) : K.Reachable (rep (K.connectedComponentMk a)) a :=
    ConnectedComponent.exact (K.connectedComponentMk a).exists_rep.choose_spec
  let root (x : {v // near v}) : T := rep (K.connectedComponentMk (ctr x))
  have hshort (x : {v // near v}) : ∃ w : H.Walk (root x).val x.val, w.length ≤ s * T.card + r := by
    obtain ⟨p, hp⟩ := (hrep (ctr x)).exists_isPath
    obtain ⟨q, hq⟩ := expandWalk Subtype.val s (fun {a b} (e : K.Adj a b) ↦ e.2) p
    obtain ⟨u, hu⟩ := hc x
    have hn : p.length ≤ T.card := by simpa using hp.length_lt.le
    exact ⟨q.append u, by simp only [Walk.length_append]; exact Nat.add_le_add (hq.trans (Nat.mul_le_mul_left s hn)) hu⟩
  have hang {x y : {v // near v}} (h : H.Adj x.val y.val) : root x = root y := by
    dsimp only [root]
    apply congrArg rep
    by_cases he : ctr x = ctr y
    · rw [he]
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    obtain ⟨p, hp⟩ := hc x
    obtain ⟨q, hq⟩ := hc y
    exact ⟨he, (p.concat h).append q.reverse, by simp [s]; omega⟩
  let c (x : V) : Fin 2 := if hx : near x then
    ⟨H.dist (root ⟨x,hx⟩).val x % 2, Nat.mod_lt _ (by decide)⟩ else 0
  refine ⟨c, ?_⟩
  intro x y hx hy h heq
  let X : {v // near v} := ⟨x,hx⟩
  let Y : {v // near v} := ⟨y,hy⟩
  have he : root X = root Y := hang h
  have h1 := hshort X
  rw [he] at h1
  have hh := parity_dist_ne hsize hcycles h1 (hshort Y) h
  have hc' := congrArg Fin.val heq
  simp only [c, dif_pos (show near x from hx), dif_pos (show near y from hy)] at hc'
  change H.dist (root X).val X.val % 2 = H.dist (root Y).val Y.val % 2 at hc'
  exact hh (he ▸ hc')

end Erdos74
