import FormalConjecturesUtil

/-! # A set covered by a finite family of small balls is locally bipartite

The graph of centers links them at distance at most `2*r+1`. Thus within a
component the center-to-center distance can be bounded in terms of the number
of centers instead of the ambient size of the graph.
-/

open SimpleGraph

namespace Erdos74.Disproof

variable {V W A : Type*}

private theorem bounded_walk_lift {K : SimpleGraph A} {H : SimpleGraph V}
    (f : A → V) (t : ℕ) (liftStep : ∀ {i j}, K.Adj i j → ∃ p : H.Walk (f i) (f j), p.length ≤ t)
    {a b : A} (q : K.Walk a b) : ∃ p : H.Walk (f a) (f b), p.length ≤ t * q.length := by
  induction q with
  | nil => exact ⟨.nil, by simp⟩
  | cons h q ih =>
    obtain ⟨first, hfirst⟩ := liftStep h
    obtain ⟨rest, hrest⟩ := ih
    exact ⟨first.append rest, by simpa only [Walk.length_append, Walk.length_cons, Nat.mul_add, Nat.mul_one, Nat.add_comm (t*q.length) t] using add_le_add hfirst hrest⟩

private theorem lifted_diam [Fintype A] {K : SimpleGraph A} {H : SimpleGraph V}
    (f : A → V) (t : ℕ) (liftStep : ∀ {i j}, K.Adj i j → ∃ p : H.Walk (f i) (f j), p.length ≤ t)
    {a b : A} (h : K.Reachable a b) : ∃ p : H.Walk (f a) (f b), p.length ≤ t * Fintype.card A := by
  classical
  obtain ⟨q⟩ := h
  obtain ⟨p, hp⟩ := bounded_walk_lift f t liftStep (q.toPath : K.Walk a b)
  exact ⟨p, hp.trans (Nat.mul_le_mul_left t q.toPath.isPath.length_lt.le)⟩

/-- An ambient graph of sufficiently large odd girth is bipartite on a set
    covered by a specified number of balls of a fixed radius. -/
theorem bip_covered (H : SimpleGraph V) (S : Set V) (F : Finset V) (r : ℕ)
    (cov : ∀ x : S, ∃ c : F, ∃ p : H.Walk c.val x.val, p.length ≤ r)
    (evenWalk : ∀ x (p : H.Walk x x), p.length ≤ (4*r+4)*(F.card+1) → Even p.length) :
    (H.induce S).Colorable 2 := by
  classical
  let J := H.induce S
  choose center path hpath using cov
  let t := 2*r+1
  let K : SimpleGraph F := .fromRel (fun a b : F => ∃ p : H.Walk a.val b.val, p.length ≤ t)
  have hstep {a b : F} (h : K.Adj a b) : ∃ p : H.Walk a.val b.val, p.length ≤ t := by
    rcases h.2 with hp|⟨q, hq⟩
    · exact hp
    · exact ⟨q.reverse, by simpa using hq⟩
  have hlink {x y : S} (h : J.Adj x y) : K.Reachable (center x) (center y) := by
    by_cases eq : center x = center y
    · rw [eq]
    · have ht : H.Adj x.val y.val := h
      apply Adj.reachable
      refine ⟨eq, Or.inl ⟨((path x).concat ht).append (path y).reverse, ?_⟩⟩
      simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
      have := hpath x
      have := hpath y
      omega
  have hconn {x y : S} (h : J.Reachable x y) : K.Reachable (center x) (center y) := by
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (hlink h).trans ih
  apply colorable_iff_forall_connectedComponent.mpr
  intro c
  obtain ⟨x, hx⟩ := c.nonempty_supp
  have findP : ∀ y : c, ∃ p : H.Walk (center x).val y.val.val, p.length ≤ t*F.card+r := by
    intro y
    have hxy : J.Reachable x y.val := ConnectedComponent.eq.mp (hx.trans y.prop.symm)
    obtain ⟨p, hp⟩ := lifted_diam Subtype.val t hstep (hconn hxy)
    use p.append (path y.val)
    simpa only [Fintype.card_coe, Walk.length_append] using add_le_add hp (hpath y.val)
  choose p hp using findP
  let color : c → Fin 2 := fun y => ⟨(p y).length%2, Nat.mod_lt _ (by decide)⟩
  refine ⟨Coloring.mk color ?_⟩
  intro y z hyz eq
  have he : H.Adj y.val.val z.val.val := hyz
  let loop := ((p y).concat he).append (p z).reverse
  have hlen : loop.length = (p y).length + 1 + (p z).length := by simp [loop]
  have hbound : loop.length ≤ (4*r+4)*(F.card+1) := by
    calc loop.length ≤ (t*F.card+r) + 1 + (t*F.card+r) := by have := hp y; have := hp z; omega
         _ ≤ _ := by dsimp [t]; ring_nf; omega
  obtain ⟨b, hb⟩ := evenWalk _ loop hbound
  have hc := congrArg Fin.val eq
  change (p y).length % 2 = (p z).length % 2 at hc
  omega

end Erdos74.Disproof
