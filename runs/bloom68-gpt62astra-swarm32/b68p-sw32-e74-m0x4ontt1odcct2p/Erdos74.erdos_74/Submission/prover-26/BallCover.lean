import FormalConjecturesUtil

/-! # Bipartiteness for a bounded union of balls in a graph without short odd walks -/

namespace Erdos74.Disproof

open SimpleGraph

universe u v

private theorem lift_short_steps {V : Type u} {W : Type v} {G : SimpleGraph V}
    {K : SimpleGraph W} {f : W → V} {d : ℕ}
    (h : ∀ {a b}, K.Adj a b → ∃ q : G.Walk (f a) (f b), q.length ≤ d)
    {a b} (p : K.Walk a b) : ∃ q : G.Walk (f a) (f b), q.length ≤ p.length * d := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons e p ih =>
    obtain ⟨q, hq⟩ := h e
    obtain ⟨s, hs⟩ := ih
    refine ⟨q.append s, ?_⟩
    simpa [Nat.add_mul, Nat.add_comm] using Nat.add_le_add hq hs

set_option maxHeartbeats 800000 in
/-- Each point of `S` lies within `r` steps of a member of `F`. Adjacent points therefore
have centers at most `2*r+1` apart. Shorten paths in the auxiliary graph of centers to
obtain a uniform distance bound to a common root within each component. Color a point by
the parity of its distance to the root: a conflict yields a short odd closed walk. -/
theorem cover_bipartite {V : Type u} {G : SimpleGraph V} {S : Set V} {F : Finset V} {r : ℕ}
    (cov : ∀ x : S, ∃ c : F, ∃ p : G.Walk c.val x.val, p.length ≤ r)
    (heven : ∀ x (w : G.Walk x x), w.length ≤ (2*r+1)*(2*F.card+1) → Even w.length) :
    (G.induce S).IsBipartite := by
  classical
  choose c near hnear using cov
  let d := 2*r+1
  let K : SimpleGraph F := {
    Adj a b := a ≠ b ∧ ∃ w : G.Walk a.val b.val, w.length ≤ d
    symm := by
      constructor
      rintro a b ⟨hab, w, hw⟩
      exact ⟨hab.symm, w.reverse, by simpa using hw⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let root (T : K.ConnectedComponent) : F := Quot.out T
  let base (x : S) := root (K.connectedComponentMk (c x))
  have short (x : S) : ∃ p : G.Walk (base x).val x.val,
      p.length = G.dist (base x).val x.val ∧ p.length ≤ F.card*d+r := by
    have hr : K.Reachable (base x) (c x) := ConnectedComponent.exact (Quot.out_eq _)
    obtain ⟨p, hp, _⟩ := hr.exists_path_of_dist
    have hs : p.length ≤ F.card := Nat.le_of_lt (by simpa using hp.length_lt)
    obtain ⟨q, hq⟩ := lift_short_steps (f := Subtype.val) (d := d)
      (fun {a b} (e : K.Adj a b) => e.2) p
    let t := q.append (near x)
    obtain ⟨w, hw⟩ := t.reachable.exists_walk_length_eq_dist
    refine ⟨w, hw, hw.trans_le ((dist_le t).trans ?_)⟩
    simpa only [t, Walk.length_append] using Nat.add_le_add
      (hq.trans (Nat.mul_le_mul_right d hs)) (hnear x)
  have same {x y : S} (hxy : G.Adj x.val y.val) : base x = base y := by
    apply congrArg root
    apply ConnectedComponent.sound
    by_cases h : c x = c y
    · rw [h]
    · apply Adj.reachable
      refine ⟨h, (near x).append (hxy.toWalk.append (near y).reverse), ?_⟩
      simp [d]
      have := hnear x
      have := hnear y
      omega
  refine ⟨Coloring.mk (fun x : S => ⟨G.dist (base x).val x.val % 2, by omega⟩) ?_⟩
  intro x y e h
  have hd := same e
  obtain ⟨p, hp, hpb⟩ := short x
  have hy := short y
  rw [← hd] at hy
  obtain ⟨q, hq, hqb⟩ := hy
  have hxy : G.Adj x.val y.val := e
  let t := p.append (hxy.toWalk.append q.reverse)
  have ht : t.length = p.length + (1+q.length) := by simp [t]; omega
  have hb : t.length ≤ (2*r+1)*(2*F.card+1) := by
    rw [ht]
    calc p.length + (1 + q.length) ≤ (F.card*d+r) + (1+(F.card*d+r)) := by omega
         _ = _ := by dsimp [d]; ring
  obtain ⟨k, hk⟩ := heven _ t hb
  have h' := congrArg Fin.val h
  change G.dist (base x).val x.val % 2 = G.dist (base y).val y.val % 2 at h'
  rw [← hd, ← hp, ← hq] at h'
  omega

end Erdos74.Disproof
