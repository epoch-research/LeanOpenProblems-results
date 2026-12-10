import FormalConjecturesUtil

/-! # Bipartite unions of metric balls -/

open SimpleGraph

namespace Erdos74

/-- A finite union of balls can be tested for bipartiteness using only short
closed walks, even if these balls are in a graph of unbounded degree. -/
theorem balls_bipartite {V : Type*} (H : SimpleGraph V) (S : Set V) (C : Finset V) (d L : ℕ)
    (hcov : ∀ x ∈ S, ∃ c ∈ C, ∃ p : H.Walk c x, p.length ≤ d)
    (hL : 2 * ((2 * d + 1) * C.card + d) + 1 ≤ L)
    (hodd : ∀ x (p : H.Walk x x), p.length ≤ L → Even p.length) :
    (H.induce S).IsBipartite := by
  classical
  choose c cmem cp cple using fun x : S => hcov x x.property
  let cen (x : S) : C := ⟨c x, cmem x⟩
  let Q : SimpleGraph C := {
    Adj a b := a ≠ b ∧ ∃ p : H.Walk a.1 b.1, p.length ≤ 2 * d + 1
    symm := ⟨fun _ _ h => ⟨h.1.symm, by
      obtain ⟨p, hp⟩ := h.2
      exact ⟨p.reverse, by simpa using hp⟩⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have linked {x y : S} (h : (H.induce S).Adj x y) : Q.Reachable (cen x) (cen y) := by
    by_cases he : cen x = cen y
    · rw [he]
    · apply Adj.reachable (G := Q)
      have hxy : H.Adj x.val y.val := h
      refine ⟨he, ((cp x).concat hxy).append (cp y).reverse, ?_⟩
      simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
      have := cple x
      have := cple y
      omega
  have liftwalk {a b : C} (q : Q.Walk a b) :
      ∃ p : H.Walk a.val b.val, p.length ≤ (2 * d + 1) * q.length := by
    induction q with
    | nil => exact ⟨.nil, by simp⟩
    | cons h _ ih =>
      obtain ⟨u, hu⟩ := h.2
      obtain ⟨v, hv⟩ := ih
      refine ⟨u.append v, ?_⟩
      simp only [Walk.length_append, Walk.length_cons, Nat.mul_add, Nat.mul_one]
      omega
  let root (x : S) : C := (Q.connectedComponentMk (cen x)).out
  have hroot (x : S) : Q.Reachable (root x) (cen x) :=
    ConnectedComponent.exact (Quot.out_eq _)
  have root_eq {x y : S} (h : (H.induce S).Adj x y) : root x = root y :=
    congrArg Quot.out (ConnectedComponent.sound (linked h))
  have rootPath (x : S) : ∃ p : H.Walk (root x).val x.val,
      p.length ≤ (2 * d + 1) * C.card + d := by
    obtain ⟨q, hq⟩ := (hroot x).exists_isPath
    have hql : q.length ≤ C.card := by simpa using hq.length_lt.le
    obtain ⟨p, hp⟩ := liftwalk q
    refine ⟨p.append (cp x), ?_⟩
    exact Walk.length_append .. ▸ Nat.add_le_add (hp.trans <| Nat.mul_le_mul_left _ hql) (cple x)
  have distBound (x : S) : H.dist (root x).val x.val ≤ (2 * d + 1) * C.card + d := by
    obtain ⟨p, hp⟩ := rootPath x
    exact (H.dist_le p).trans hp
  refine ⟨Coloring.mk (fun x => (⟨H.dist (root x).val x.val % 2, by omega⟩ : Fin 2)) ?_⟩
  intro x y h he
  have eqmod := congrArg Fin.val he
  change H.dist (root x).val x.val % 2 = H.dist (root y).val y.val % 2 at eqmod
  obtain ⟨px, hpx⟩ := rootPath x
  obtain ⟨py, hpy⟩ := rootPath y
  obtain ⟨wx, hwx⟩ := px.reachable.exists_walk_length_eq_dist
  have hy : H.Reachable (root x).val y.val := by rw [root_eq h]; exact py.reachable
  obtain ⟨wy, hwy⟩ := hy.exists_walk_length_eq_dist
  have hbx := distBound x
  have hby := distBound y
  rw [← root_eq h] at hby eqmod
  have hxy : H.Adj x.val y.val := h
  let w := (wx.concat hxy).append wy.reverse
  have wl : w.length = wx.length + 1 + wy.length := by simp [w]
  have := hodd _ w (by rw [wl, hwx, hwy]; omega)
  rw [Nat.even_iff, wl, hwx, hwy] at this
  omega

end Erdos74
