import FormalConjecturesUtil

/-! A collection of small balls in a graph with no short odd closed walks admits a
common bipartition whenever the radii times the number of balls are sufficiently small. -/

namespace E74

open SimpleGraph

universe u v

/-- Replace each edge of a walk by an associated walk of bounded length. -/
private lemma lift_bounded_walk {A : Type v} {V : Type u} (H : SimpleGraph A)
    (G : SimpleGraph V) (g : A → V) (k : ℕ)
    (h : ∀ {x y}, H.Adj x y → ∃ w : G.Walk (g x) (g y), w.length ≤ k)
    {x y : A} (p : H.Walk x y) :
    ∃ w : G.Walk (g x) (g y), w.length ≤ k * p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons hadj _ ih =>
    obtain ⟨s, hs⟩ := h hadj
    obtain ⟨t, ht⟩ := ih
    exact ⟨s.append t, by simp [Nat.mul_add]; omega⟩

/-- An edge whose endpoints are sufficiently close to the same root goes between the
    two parities of distance to the root. -/
private lemma dist_parity_ne {V : Type u} {G : SimpleGraph V} {L : ℕ}
    (h : ∀ a (w : G.Walk a a), w.length ≤ L → Even w.length)
    {root x y : V} (adj : G.Adj x y) (rx : G.Reachable root x) (ry : G.Reachable root y)
    (small : G.dist root x + 1 + G.dist root y ≤ L) :
    G.dist root x % 2 ≠ G.dist root y % 2 := by
  obtain ⟨p, hp⟩ := rx.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := ry.exists_walk_length_eq_dist
  let w := p.append (.cons adj q.reverse)
  have hw : w.length = G.dist root x + 1 + G.dist root y := by simp [w, hp, hq]; omega
  have ev := Nat.even_iff.mp (h _ w (hw ▸ small))
  rw [hw] at ev
  omega

/-- Bipartition a union of `C.card` closed balls of radius `r`, using the absence
of short odd walks. Vertices outside the union receive an arbitrary color. -/
lemma color_ballUnion {V : Type u} (G : SimpleGraph V) (C : Finset V) (r L : ℕ)
    (h : ∀ a (w : G.Walk a a), w.length ≤ L → Even w.length)
    (hL : (2*r+1)*(2*C.card+1) ≤ L) :
    ∃ col : V → Fin 2, ∀ {x y}, G.Adj x y →
      (∃ c ∈ C, ∃ w : G.Walk c x, w.length ≤ r) →
      (∃ c ∈ C, ∃ w : G.Walk c y, w.length ≤ r) → col x ≠ col y := by
  classical
  -- Relate centers whenever a pair of their balls meet or are adjacent.
  let k := 2 * r + 1
  let H : SimpleGraph ↥C := {
    Adj := fun c d ↦ c ≠ d ∧ ∃ w : G.Walk c.1 d.1, w.length ≤ k
    symm := ⟨by rintro c d ⟨hcd, w, hw⟩; exact ⟨hcd.symm, w.reverse, by simpa using hw⟩⟩
    loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  -- Pick one root per component of the auxiliary center graph.
  let rep := fun (K : H.ConnectedComponent) ↦ K.exists_rep.choose
  let root := fun (c : ↥C) ↦ rep (H.connectedComponentMk c)
  have bounded (c : ↥C) : ∃ w : G.Walk (root c).1 c.1, w.length ≤ k * C.card := by
    have reach : H.Reachable (root c) c :=
      ConnectedComponent.exact (H.connectedComponentMk c).exists_rep.choose_spec
    obtain ⟨p, hp⟩ := reach.exists_isPath
    obtain ⟨w, hw⟩ := lift_bounded_walk H G (Subtype.val) k (fun a ↦ a.2) p
    exact ⟨w, hw.trans <| Nat.mul_le_mul_left _ (by simpa using hp.length_lt.le)⟩
  -- A vertex in the union chooses any ball covering it.
  let U := fun x ↦ ∃ c ∈ C, ∃ w : G.Walk c x, w.length ≤ r
  let center := fun x : Subtype U ↦ (⟨x.2.choose, x.2.choose_spec.1⟩ : ↥C)
  have toVertex (x : Subtype U) : ∃ w : G.Walk (center x).1 x.1, w.length ≤ r :=
    x.2.choose_spec.2
  have nearRoot (x : Subtype U) : ∃ w : G.Walk (root (center x)).1 x.1,
      w.length ≤ k * C.card + r := by
    obtain ⟨p, hp⟩ := bounded (center x)
    obtain ⟨q, hq⟩ := toVertex x
    exact ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩
  let col (x : Subtype U) : Fin 2 := ⟨G.dist (root (center x)).1 x.1 % 2, by omega⟩
  have valid (x y : Subtype U) (adj : G.Adj x.1 y.1) : col x ≠ col y := by
    have hr : root (center x) = root (center y) := by
      by_cases hxy : center x = center y
      · rw [hxy]
      have edge : H.Adj (center x) (center y) := by
        obtain ⟨p, hp⟩ := toVertex x
        obtain ⟨q, hq⟩ := toVertex y
        refine ⟨hxy, p.append (.cons adj q.reverse), ?_⟩
        simp [k]; omega
      exact congrArg rep (ConnectedComponent.sound edge.reachable)
    obtain ⟨p, hp⟩ := nearRoot x
    obtain ⟨q, hq⟩ : ∃ q : G.Walk (root (center x)).1 y.1, q.length ≤ k * C.card + r := by
      rw [hr]; exact nearRoot y
    have dx := G.dist_le p
    have dy := G.dist_le q
    apply Fin.ne_of_val_ne
    dsimp only [col]
    rw [← hr]
    apply dist_parity_ne h adj p.reachable q.reachable
    have Lbound : 2*(k * C.card+r)+1 ≤ L := calc
      _ = (2*r+1)*(2*C.card+1) := by dsimp [k]; ring
      _ ≤ L := hL
    omega
  refine ⟨fun x ↦ if hx : U x then col ⟨x, hx⟩ else 0, ?_⟩
  intro x y adj hx hy
  simpa only [dif_pos (show U x from hx), dif_pos (show U y from hy)] using
    valid ⟨x, hx⟩ ⟨y, hy⟩ adj

end E74
