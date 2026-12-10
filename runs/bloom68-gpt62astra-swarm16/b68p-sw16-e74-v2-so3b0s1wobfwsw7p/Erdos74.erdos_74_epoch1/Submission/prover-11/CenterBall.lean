import FormalConjecturesUtil

/-! # Coloring finite unions of small balls from absence of short odd closed walks -/

open SimpleGraph
namespace Erdos74

private def centerGraph {V : Type*} (G : SimpleGraph V) (S : Finset V) (d : ℕ) :
    SimpleGraph S where
  Adj a b := a ≠ b ∧ ∃ p : G.Walk (a : V) b, p.length ≤ d
  symm := by
    constructor
    rintro a b ⟨hne, p, hp⟩
    exact ⟨hne.symm, p.reverse, by simpa using hp⟩
  loopless := ⟨fun x hx => hx.1 rfl⟩

private lemma centerWalk {V : Type*} {G : SimpleGraph V} {S : Finset V} {d : ℕ}
    {u v : S} (p : (centerGraph G S d).Walk u v) :
    ∃ q : G.Walk (u : V) v, q.length ≤ d * p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons e p ih =>
    obtain ⟨a, ha⟩ := e.2
    obtain ⟨b, hb⟩ := ih
    exact ⟨a.append b, by simpa [Nat.mul_add, Nat.add_comm] using Nat.add_le_add ha hb⟩

private lemma radius_linear (t : ℕ) : 2*t+1 ≤ 3^t := by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ]; omega

/-- If short closed walks are even, the bounded-radius neighborhood of a finite set
can be two-colored. Its pieces have roots given by the components of an auxiliary
graph on the centers; each vertex is close to its root, and neighbors share a root. -/
theorem color_union_balls_linear {V : Type*} (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (h : ∀ (x : V) (p : G.Walk x x), p.length ≤ (2*r+1)*(2*S.card+1) → Even p.length) :
    ∃ c : V → Fin 2, ∀ {x y}, (∃ a ∈ S, ∃ p : G.Walk a x, p.length ≤ r) →
      (∃ a ∈ S, ∃ p : G.Walk a y, p.length ≤ r) → G.Adj x y → c x ≠ c y := by
  classical
  let d := 2*r+1
  let H := centerGraph G S d
  let R (a : S) : S := (H.connectedComponentMk a).out
  have hr (a : S) : H.Reachable (R a) a :=
    ConnectedComponent.exact (H.connectedComponentMk a).out_eq
  have toRoot (a : S) : ∃ q : G.Walk (R a).val a, q.length ≤ d*S.card := by
    obtain ⟨p, hpath, -⟩ := (hr a).exists_path_of_dist
    obtain ⟨q, hq⟩ := centerWalk p
    refine ⟨q, le_trans hq (Nat.mul_le_mul_left d ?_)⟩
    simpa using hpath.length_lt.le
  let P (x : V) := ∃ a : S, ∃ p : G.Walk (a : V) x, p.length ≤ r
  let A (x : V) (hx : P x) : S := Classical.choose hx
  have near (x : V) (hx : P x) : ∃ p : G.Walk (A x hx).val x, p.length ≤ r :=
    Classical.choose_spec hx
  have small (x : V) (hx : P x) : ∃ p : G.Walk (R (A x hx)).val x,
      p.length = G.dist (R (A x hx)).val x ∧ p.length ≤ d*S.card+r := by
    obtain ⟨p, hp⟩ := toRoot (A x hx)
    obtain ⟨q, hq⟩ := near x hx
    obtain ⟨t, ht⟩ := (p.append q).reachable.exists_walk_length_eq_dist
    exact ⟨t, ht, ht.trans_le ((G.dist_le (p.append q)).trans (by
      simpa using Nat.add_le_add hp hq))⟩
  let c (x : V) : Fin 2 := if hx : P x then
    ⟨G.dist (R (A x hx)).val x % 2, Nat.mod_lt _ (by decide)⟩ else 0
  refine ⟨c, ?_⟩
  rintro x y ⟨ax, hax, hx⟩ ⟨ay, hay, hy⟩ hxy heq
  have hX : P x := ⟨⟨ax, hax⟩, hx⟩
  have hY : P y := ⟨⟨ay, hay⟩, hy⟩
  have common : R (A x hX) = R (A y hY) := by
    apply congrArg Quot.out
    apply ConnectedComponent.sound
    by_cases hc : A x hX = A y hY
    · exact hc ▸ Reachable.rfl
    · apply Adj.reachable
      obtain ⟨p, hp⟩ := near x hX
      obtain ⟨q, hq⟩ := near y hY
      exact ⟨hc, (p.append hxy.toWalk).append q.reverse, by simp [d]; omega⟩
  obtain ⟨p, hp, hp'⟩ := small x hX
  obtain ⟨q, hq, hq'⟩ := small y hY
  have smallY : ∃ q : G.Walk (R (A x hX)).val y,
      q.length = G.dist (R (A y hY)).val y ∧ q.length ≤ d*S.card+r := by
    rw [common]; exact ⟨q,hq,hq'⟩
  obtain ⟨q', hq'₁, hq'₂⟩ := smallY
  have ev := h _ ((p.append hxy.toWalk).append q'.reverse) (by
    simp only [Walk.length_append, Adj.length_toWalk, Walk.length_reverse]
    calc
      p.length + 1 + q'.length ≤ (d*S.card+r)+1+(d*S.card+r) := by omega
      _ = (2*r+1)*(2*S.card+1) := by dsimp [d]; ring)
  simp only [Walk.length_append, Adj.length_toWalk, Walk.length_reverse] at ev
  have hmod := congrArg Fin.val heq
  simp only [c, dif_pos hX, dif_pos hY] at hmod
  rw [← hp, ← hq'₁] at hmod
  obtain ⟨z,hz⟩ := ev
  omega

/-- The geometric estimate with the uniform exponential bound in scale arithmetic. -/
theorem color_union_balls_backup {V : Type*} (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (h : ∀ (x : V) (p : G.Walk x x), p.length ≤ (2*r+1)*3^S.card → Even p.length) :
    ∃ c : V → Fin 2, ∀ {x y}, (∃ a ∈ S, ∃ p : G.Walk a x, p.length ≤ r) →
      (∃ a ∈ S, ∃ p : G.Walk a y, p.length ≤ r) → G.Adj x y → c x ≠ c y :=
  color_union_balls_linear G S r fun x p hp => h x p <| hp.trans <| Nat.mul_le_mul_left _ <| radius_linear _
end Erdos74
