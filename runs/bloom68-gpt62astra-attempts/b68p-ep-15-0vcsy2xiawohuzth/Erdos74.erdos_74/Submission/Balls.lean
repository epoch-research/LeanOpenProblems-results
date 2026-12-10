import Submission.Local

/-! # Two-coloring a bounded union of balls -/

namespace E74

/-- A sufficient closed-walk length bound for `m` balls of radius `r`. -/
def ballBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, r => max (2 * r + 1) (ballBound m (3 * r + 1))

variable {V : Type*} {G : SimpleGraph V}

private def walkBall (G : SimpleGraph V) (a : V) (r : ℕ) : Set V :=
  {v | ∃ p : G.Walk a v, p.length ≤ r}

/-- Color by distance parity. Shortest walks to adjacent vertices close up across their edge. -/
private theorem bipOn_walkBall {a : V} {r L : ℕ} (hr : 2 * r + 1 ≤ L) (h : ShortEven G L) :
    BipOn G (walkBall G a r) := by
  refine ⟨fun v => ⟨G.dist a v % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rintro x y ⟨p, hp⟩ ⟨q, hq⟩ hxy heq
  have hx := (SimpleGraph.dist_le p).trans hp
  have hy := (SimpleGraph.dist_le q).trans hq
  obtain ⟨u, hu⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨v, hv⟩ := q.reachable.exists_walk_length_eq_dist
  let w := (u.concat hxy).append v.reverse
  have hw : w.length = G.dist a x + 1 + G.dist a y := by simp [w, hu, hv]
  have even := Nat.even_iff.mp (h a w (by omega))
  have same : G.dist a x % 2 = G.dist a y % 2 := congrArg Fin.val heq
  omega

private theorem bipOn_of_subset {s t : Set V} (ht : BipOn G t) (hst : s ⊆ t) : BipOn G s := by
  obtain ⟨c, hc⟩ := ht
  exact ⟨c, fun _ _ hx hy hxy => hc (hst hx) (hst hy) hxy⟩

private theorem bipOn_union_of_no_adj {s t : Set V} (hs : BipOn G s) (ht : BipOn G t)
    (hn : ∀ ⦃x y⦄, x ∈ s → y ∈ t → ¬G.Adj x y) : BipOn G (s ∪ t) := by
  classical
  obtain ⟨c, hc⟩ := hs
  obtain ⟨d, hd⟩ := ht
  refine ⟨fun x => if x ∈ s then c x else d x, ?_⟩
  intro x y hx hy hxy
  change x ∈ s ∨ x ∈ t at hx
  change y ∈ s ∨ y ∈ t at hy
  dsimp only
  split_ifs with hxs hys hys
  · exact hc hxs hys hxy
  · exact (hn hxs (hy.resolve_left hys) hxy).elim
  · exact (hn hys (hx.resolve_left hxs) hxy.symm).elim
  · exact hd (hx.resolve_left hxs) (hy.resolve_left hys) hxy

/-- Either the new ball fits in an enlarged old ball, or there are no edges from the new
ball to the old balls at their original radius. -/
private theorem bipOn_ball_union_near {S : Finset V} {a : V} {r : ℕ}
    (ha : BipOn G (walkBall G a r)) (hs : BipOn G (Near G S (3 * r + 1))) :
    BipOn G (walkBall G a r ∪ Near G S r) := by
  have hsub : Near G S r ⊆ Near G S (3 * r + 1) := by
    rintro x ⟨b, hb, p, hp⟩
    exact ⟨b, hb, p, by omega⟩
  by_cases hclose : a ∈ Near G S (2 * r + 1)
  · obtain ⟨b, hb, q, hq⟩ := hclose
    refine bipOn_of_subset hs (Set.union_subset ?_ hsub)
    rintro x ⟨p, hp⟩
    refine ⟨b, hb, q.append p, ?_⟩
    rw [SimpleGraph.Walk.length_append]
    omega
  · apply bipOn_union_of_no_adj ha (bipOn_of_subset hs hsub)
    rintro x y ⟨p, hp⟩ ⟨b, hb, q, hq⟩ hxy
    apply hclose
    refine ⟨b, hb, (q.concat hxy.symm).append p.reverse, ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_reverse]
    omega

/-- If all sufficiently short closed walks are even, the union of the balls about `S`
admits a proper two-coloring. -/
theorem bipOn_near {V : Type*} {G : SimpleGraph V} {S : Finset V} {m r L : ℕ}
    (hc : S.card ≤ m) (hb : ballBound m r ≤ L) (h : ShortEven G L) : BipOn G (Near G S r) := by
  classical
  induction S using Finset.induction_on generalizing m r with
  | empty => exact ⟨fun _ => 0, by simp [Near]⟩
  | insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hc
    cases m with
    | zero => omega
    | succ m =>
      simp only [ballBound, max_le_iff] at hb
      have hrest : BipOn G (Near G S (3 * r + 1)) := ih (m := m) (by omega) hb.2
      have hsplit : Near G (insert a S) r = walkBall G a r ∪ Near G S r :=
        Set.ext fun x => Finset.exists_mem_insert a S (fun b => x ∈ walkBall G b r)
      rw [hsplit]
      exact bipOn_ball_union_near (bipOn_walkBall hb.1 h) hrest

end E74
