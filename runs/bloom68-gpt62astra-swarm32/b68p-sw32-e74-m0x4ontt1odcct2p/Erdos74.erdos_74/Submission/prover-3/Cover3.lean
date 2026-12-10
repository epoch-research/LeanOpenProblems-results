import FormalConjecturesUtil

/-! # Bipartiteness of covers of small diameter -/

open SimpleGraph

namespace E74Work

variable {V : Type*}

/-- A walk in a graph whose edges expand to bounded walks can be expanded with
at most the same multiplicative loss in length. -/
private lemma expandWalk {W : Type*} (H : SimpleGraph V) (K : SimpleGraph W)
    (c : W → V) (b : ℕ)
    (box : ∀ {u v}, K.Adj u v → ∃ q : H.Walk (c u) (c v), q.length ≤ b)
    {u v : W} (p : K.Walk u v) : ∃ q : H.Walk (c u) (c v), q.length ≤ b * p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons huv w ih =>
    obtain ⟨q, hq⟩ := box huv
    obtain ⟨s, hs⟩ := ih
    exact ⟨q.append s, by simpa [Nat.mul_add, Nat.add_comm] using Nat.add_le_add hq hs⟩

/-- A subset covered by few small balls is bipartite in a graph without short
odd closed walks, regardless of the sizes of the individual balls. -/
theorem covered_bipartite (H : SimpleGraph V) (S : Set V) (T : Finset V) (r L : ℕ)
    (cover : ∀ x ∈ S, ∃ c ∈ T, ∃ p : H.Walk c x, p.length ≤ r)
    (hlen : (4*r+4)*(T.card+1) ≤ L)
    (noOdd : ∀ (v : V) (p : H.Walk v v), p.length ≤ L → ¬ Odd p.length) :
    (H.induce S).IsBipartite := by
  classical
  let K : SimpleGraph T := {
    Adj := fun a b => a ≠ b ∧ ∃ p : H.Walk a.val b.val, p.length ≤ 2*r+1
    symm := ⟨by
      rintro a b ⟨hne, p, hp⟩
      exact ⟨hne.symm, p.reverse, by simpa using hp⟩⟩
    loopless := ⟨by intro a; simp⟩ }
  have hc (x : S) : ∃ a : T, ∃ p : H.Walk a.val x.val, p.length ≤ r := by
    obtain ⟨a, ha, p, hp⟩ := cover x x.property
    exact ⟨⟨a, ha⟩, p, hp⟩
  choose a p hp using hc
  have conn {x y : S} (hxy : (H.induce S).Adj x y) : K.Reachable (a x) (a y) := by
    by_cases heq : a x = a y
    · rw [heq]
    · change H.Adj x.val y.val at hxy
      apply Adj.reachable (G := K)
      refine ⟨heq, (p x).append (.cons hxy (p y).reverse), ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Walk.length_reverse]
      have := hp x
      have := hp y
      omega
  have rootEx (C : K.ConnectedComponent) : ∃ t : T, K.connectedComponentMk t = C := by
    induction C using ConnectedComponent.ind with | h t => exact ⟨t, rfl⟩
  choose rt hrt using rootEx
  let root (x : S) : V := (rt (K.connectedComponentMk (a x))).val
  have root_congr {x y : S} (hxy : (H.induce S).Adj x y) : root x = root y := by
    dsimp only [root]
    rw [ConnectedComponent.sound (conn hxy)]
  have pathEx (x : S) : ∃ q : H.Walk (root x) x.val, q.length ≤ (2*r+1)*T.card+r := by
    have hreach := ConnectedComponent.exact (hrt (K.connectedComponentMk (a x)))
    obtain ⟨w, hw⟩ := hreach.exists_isPath
    have hwlen : w.length ≤ T.card := by simpa using hw.length_lt.le
    obtain ⟨v, hv⟩ := expandWalk H K Subtype.val (2*r+1) (fun h => h.2) w
    refine ⟨v.append (p x), ?_⟩
    rw [Walk.length_append]
    exact Nat.add_le_add (hv.trans (Nat.mul_le_mul_left _ hwlen)) (hp x)
  let f (x : S) : Fin 2 := ⟨H.dist (root x) x.val % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy hbad
  have h := congrArg Fin.val hbad
  change H.dist (root x) x.val % 2 = H.dist (root y) y.val % 2 at h
  obtain ⟨qx, hx⟩ := pathEx x
  obtain ⟨qy, hy⟩ := pathEx y
  have px := qx.reachable.exists_walk_length_eq_dist
  have py := qy.reachable.exists_walk_length_eq_dist
  have hx' := (dist_le qx).trans hx
  have hy' := (dist_le qy).trans hy
  clear qx hx qy hy
  rw [← root_congr hxy] at py hy' h
  obtain ⟨vx, hvx⟩ := px
  obtain ⟨vy, hvy⟩ := py
  change H.Adj x.val y.val at hxy
  let loop := vx.append (.cons hxy vy.reverse)
  have hloop : loop.length = H.dist (root x) x.val + 1 + H.dist (root x) y.val := by
    simp [loop, hvx, hvy, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  apply noOdd (root x) loop
  · rw [hloop]
    nlinarith
  · rw [hloop, Nat.odd_iff]; omega

end E74Work
