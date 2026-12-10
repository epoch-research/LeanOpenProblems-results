import FormalConjecturesUtil

/-!
# Two-coloring near finitely many centers

Join distinct centers whenever a short walk connects them. A simple path in this finite
center graph lifts to a bounded walk in the original graph. Within each center component
we color by the parity of walk length from a common root.
-/

namespace E74Proof

open SimpleGraph

/-- Bound for the loop formed by two root-to-vertex walks and one edge. -/
def ballLength (m r : ℕ) : ℕ := 2 * (m * (2 * r + 1) + r) + 1

variable {V : Type*}

private def centerGraph (K : SimpleGraph V) (C : Finset V) (d : ℕ) : SimpleGraph C where
  Adj a b := a ≠ b ∧ ∃ p : K.Walk a.val b.val, p.length ≤ d
  symm := ⟨by
    rintro a b ⟨hne, p, hp⟩
    exact ⟨hne.symm, p.reverse, by simpa only [Walk.length_reverse] using hp⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Replace each step between centers by its witnessing walk. -/
private theorem liftCenterWalk (K : SimpleGraph V) (C : Finset V) (d : ℕ) {a b : C}
    (p : (centerGraph K C d).Walk a b) : ∃ q : K.Walk a.val b.val, q.length ≤ p.length * d := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons h w ih =>
    obtain ⟨q, hq⟩ := h.2
    obtain ⟨t, ht⟩ := ih
    refine ⟨q.append t, ?_⟩
    rw [Walk.length_append, Walk.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A set covered by at most `m` radius-`r` balls admits a two-coloring if all
closed walks up to `ballLength m r` in the ambient graph have even length. -/
theorem color_near_centers {V : Type*} (K : SimpleGraph V) (S : Set V) (C : Finset V) (m r : ℕ)
    (hc : C.card ≤ m)
    (hnear : ∀ x ∈ S, ∃ a ∈ C, ∃ p : K.Walk a x, p.length ≤ r)
    (heven : ∀ v (p : K.Walk v v), p.length ≤ ballLength m r → Even p.length) :
    ∃ c : V → Fin 2, ∀ {x y : V}, x ∈ S → y ∈ S → K.Adj x y → c x ≠ c y := by
  classical
  have near (x : S) : ∃ a : C, ∃ p : K.Walk a.val x.val, p.length ≤ r := by
    obtain ⟨a, ha, p, hp⟩ := hnear x x.property
    exact ⟨⟨a, ha⟩, p, hp⟩
  choose center spoke hspoke using near
  let H := centerGraph K C (2 * r + 1)
  let comp (x : S) := H.connectedComponentMk (center x)
  let root (x : S) : V := ((comp x).out : C).val
  -- A simple center path uses fewer than `C.card` steps, each of cost at most `2*r+1`.
  have rooted (x : S) : ∃ p : K.Walk (root x) x.val, p.length ≤ m * (2 * r + 1) + r := by
    have hr : H.Reachable (comp x).out (center x) := ConnectedComponent.exact (comp x).out_eq
    obtain ⟨w, hw⟩ := hr.exists_isPath
    have hm : w.length ≤ m := hw.length_lt.le.trans (by simpa only [Fintype.card_coe] using hc)
    obtain ⟨q, hq⟩ := liftCenterWalk K C (2 * r + 1) w
    refine ⟨q.append (spoke x), ?_⟩
    rw [Walk.length_append]
    exact Nat.add_le_add (hq.trans (Nat.mul_le_mul_right _ hm)) (hspoke x)
  choose path hpath using rooted
  -- An edge of `S` puts its two chosen centers in the same component.
  have sameRoot (x y : S) (hxy : K.Adj x.val y.val) : root x = root y := by
    suffices h : comp x = comp y from congrArg (fun B : H.ConnectedComponent => (B.out : C).val) h
    by_cases ha : center x = center y
    · exact congrArg H.connectedComponentMk ha
    apply ConnectedComponent.connectedComponentMk_eq_of_adj (G := H)
    refine ⟨ha, ((spoke x).concat hxy).append (spoke y).reverse, ?_⟩
    simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have := hspoke x
    have := hspoke y
    omega
  let color (x : S) : Fin 2 := ⟨(path x).length % 2, Nat.mod_lt _ (by decide)⟩
  have proper (x y : S) (hxy : K.Adj x.val y.val) : color x ≠ color y := by
    let loop := ((path x).concat hxy).append ((path y).reverse.copy rfl (sameRoot x y hxy).symm)
    have hlen : loop.length = (path x).length + 1 + (path y).length := by simp [loop]
    have hloop : loop.length ≤ ballLength m r := by
      rw [hlen, ballLength]
      have := hpath x
      have := hpath y
      omega
    obtain ⟨n, hn⟩ := heven (root x) loop hloop
    rw [hlen] at hn
    intro h
    have : (path x).length % 2 = (path y).length % 2 := congrArg Fin.val h
    omega
  refine ⟨fun x => if h : x ∈ S then color ⟨x, h⟩ else 0, ?_⟩
  intro x y hx hy hxy
  simpa only [dif_pos hx, dif_pos hy] using proper ⟨x, hx⟩ ⟨y, hy⟩ hxy

end E74Proof
