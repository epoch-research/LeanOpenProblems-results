import FormalConjecturesUtil

/-! # Bipartite unions of balls in graphs of large odd girth -/
open SimpleGraph

namespace Erdos74

variable {V : Type*}

/-- With no short odd closed walks, the radius-`r` neighborhood of one vertex is
2-colorable: color it by the parity of the distance from the vertex. -/
private theorem color_one_ball (G : SimpleGraph V) (a : V) (r : ℕ)
    (h : ∀ (x : V) (p : G.Walk x x), p.length ≤ 2*r+1 → Even p.length) :
    ∃ c : V → Fin 2, ∀ {x y}, (∃ p : G.Walk a x, p.length ≤ r) →
      (∃ p : G.Walk a y, p.length ≤ r) → G.Adj x y → c x ≠ c y := by
  refine ⟨fun x ↦ ⟨G.dist a x % 2, by omega⟩, ?_⟩
  rintro x y ⟨p, hp⟩ ⟨q, hq⟩ e heq
  obtain ⟨p', hlenp⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨q', hlenq⟩ := q.reachable.exists_walk_length_eq_dist
  have hd1 := G.dist_le p
  have hd2 := G.dist_le q
  have hh := h a ((p'.concat e).append q'.reverse) (by
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, hlenp, hlenq]
    omega)
  rcases hh with ⟨m, hm⟩
  simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse, hlenp, hlenq] at hm
  have hEq := congrArg Fin.val heq
  change G.dist a x % 2 = G.dist a y % 2 at hEq
  omega

/-- A union of bounded-radius balls around finitely many centers can be properly
2-colored if the graph has no short odd closed walk. If two centers are near,
absorb one into an enlarged ball around the other; otherwise color separately. -/
theorem color_union_balls (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (h : ∀ (x : V) (p : G.Walk x x), p.length ≤ (2*r+1)*3^S.card → Even p.length) :
    ∃ c : V → Fin 2, ∀ {x y}, (∃ a ∈ S, ∃ p : G.Walk a x, p.length ≤ r) →
      (∃ a ∈ S, ∃ p : G.Walk a y, p.length ≤ r) → G.Adj x y → c x ≠ c y := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    by_cases hclose : ∃ b ∈ S, ∃ p : G.Walk b a, p.length ≤ 2*r+1
    · obtain ⟨b, hb, p, hp⟩ := hclose
      have hbound : (2*(3*r+1)+1)*3^S.card = (2*r+1)*3^(S.card+1) := by
        rw [pow_succ]; ring
      obtain ⟨c, hc⟩ := ih (3*r+1) (by rw [hbound]; exact h)
      have hsub : ∀ {x : V}, (∃ v ∈ insert a S, ∃ q : G.Walk v x, q.length ≤ r) →
          ∃ v ∈ S, ∃ q : G.Walk v x, q.length ≤ 3*r+1 := by
        rintro x ⟨v, hv, q, hq⟩
        rcases Finset.mem_insert.mp hv with rfl | hs
        · exact ⟨b, hb, p.append q, by rw [Walk.length_append]; omega⟩
        · exact ⟨v, hs, q, by omega⟩
      exact ⟨c, fun hx hy ↦ hc (hsub hx) (hsub hy)⟩
    · have hsmall : 2*r+1 ≤ (2*r+1)*3^(S.card+1) := Nat.le_mul_of_pos_right _ (by positivity)
      obtain ⟨d, hd⟩ := color_one_ball G a r (fun x p hp ↦ h x p (hp.trans hsmall))
      obtain ⟨c, hc⟩ := ih r (fun x p hp ↦ h x p (hp.trans (by rw [pow_succ]; nlinarith)))
      let A (x : V) : Prop := ∃ p : G.Walk a x, p.length ≤ r
      let B (x : V) : Prop := ∃ b ∈ S, ∃ p : G.Walk b x, p.length ≤ r
      have hmem : ∀ {x}, (∃ v ∈ insert a S, ∃ p : G.Walk v x, p.length ≤ r) → A x ∨ B x := by
        rintro x ⟨v, hv, q, hq⟩
        rcases Finset.mem_insert.mp hv with rfl | hs
        · exact Or.inl ⟨q, hq⟩
        · exact Or.inr ⟨v, hs, q, hq⟩
      have hsep : ∀ {x y}, A x → B y → ¬ G.Adj x y := by
        rintro x y ⟨q, hq⟩ ⟨b, hb, p, hp⟩ e
        exact hclose ⟨b, hb, (p.concat e.symm).append q.reverse, by simp; omega⟩
      refine ⟨fun x ↦ if A x then d x else c x, ?_⟩
      intro x y hx hy e
      dsimp only
      split_ifs with hxA hyA hyA
      · exact hd hxA hyA e
      · exact (hsep hxA ((hmem hy).resolve_left hyA) e).elim
      · exact (hsep hyA ((hmem hx).resolve_left hxA) e.symm).elim
      · exact hc ((hmem hx).resolve_left hxA) ((hmem hy).resolve_left hyA) e

end Erdos74
