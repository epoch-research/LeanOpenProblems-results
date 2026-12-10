import Submission.ProtectedRotationPosa

/-!
# One actual cycle protects the entire rotation endpoint set

The maximum is over *every* proper closing edge of *every* path in the full
finite fixed-end rotation class. Since all paths have the same length,
maximizing suffix length is equivalently minimizing the pivot index.
Reversibility and this global minimum imply the ordered-prefix invariant.
Both endpoints and **all original neighbors** are consequently on the same
actual mathlib cycle. No induced-cycle assertion is made or needed.

Main unconditional APIs:
* `exists_protected_rotation_cycle`: any specified root; returns a longest
  rooted path, its exact full endpoint set, and the maximizing actual cycle.
* `exists_protected_cycle`: finite nonempty graphs of minimum degree at least
  two have a nonempty `R` with `Γ(R) ⊆ C.support` and `|Γ(R)| ≤ 3 |R|`.
-/

set_option autoImplicit false

namespace ProtectedRotation

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {a : V} {n : ℕ}

namespace IndexedPath

/-- A closing edge for a suffix with at least three vertices. -/
def Closing (p : IndexedPath G a n) (i : Fin (n + 1)) : Prop :=
  i.val + 2 ≤ n ∧ G.Adj (p i) p.last

/-- The actual cycle starts at the last vertex, takes the closing edge to
its pivot, then follows the original path suffix back to the last vertex. -/
def closingCycle (p : IndexedPath G a n) (i : Fin (n + 1)) (h : p.Closing i) :
    G.Walk p.last p.last :=
  Walk.cons h.2.symm ((p.suffix i).toWalk.copy rfl (p.last_suffix i))

omit [Fintype V] [DecidableEq V] in
@[simp] theorem length_closingCycle (p : IndexedPath G a n) (i : Fin (n + 1))
    (h : p.Closing i) : (p.closingCycle i h).length = n - i.val + 1 := by
  simp [closingCycle]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem support_closingCycle (p : IndexedPath G a n) (i : Fin (n + 1))
    (h : p.Closing i) : (p.closingCycle i h).support = p.last :: (p.suffix i).vertices := by
  simp [closingCycle]

omit [Fintype V] [DecidableEq V] in
set_option backward.isDefEq.respectTransparency false in
theorem isCycle_closingCycle (p : IndexedPath G a n) (i : Fin (n + 1))
    (h : p.Closing i) : (p.closingCycle i h).IsCycle := by
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · apply Walk.IsPath.mk'
    simpa only [closingCycle, Walk.tail_cons, Walk.support_copy, support_toWalk] using
      (p.suffix i).vertices_nodup
  · rw [length_closingCycle]
    have := h.1
    omega

omit [Fintype V] [DecidableEq V] in
theorem mem_suffix_vertices (p : IndexedPath G a n) (i : Fin (n + 1)) (v : V) :
    v ∈ (p.suffix i).vertices ↔ ∃ k : Fin (n + 1), i.val ≤ k.val ∧ p k = v := by
  rw [mem_vertices]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨⟨i.val + k.val, by omega⟩, by simp, hk⟩
  · rintro ⟨k, hik, hk⟩
    refine ⟨⟨k.val - i.val, by omega⟩, ?_⟩
    rw [suffix_apply]
    convert hk using 1
    congr 1
    apply Fin.ext
    dsimp only
    omega

omit [Fintype V] [DecidableEq V] in
theorem mem_closingCycle_support (p : IndexedPath G a n) (i : Fin (n + 1))
    (h : p.Closing i) (v : V) :
    v ∈ (p.closingCycle i h).support ↔ v ∈ (p.suffix i).vertices := by
  rw [support_closingCycle, List.mem_cons]
  have hlast : p.last ∈ (p.suffix i).vertices :=
    (p.mem_suffix_vertices i p.last).mpr ⟨Fin.last n, by simp; omega, rfl⟩
  constructor
  · rintro (rfl | hv)
    · exact hlast
    · exact hv
  · exact Or.inr

omit [DecidableEq V] in
/-- Original degree at least two guarantees a proper closing, using only
maximal rooted length (not an assumed cycle-existence certificate). -/
theorem exists_closing [DecidableRel G.Adj] {p : IndexedPath G a n} (hp : p.IsLongest)
    (q : IndexedPath G a n) (hdeg : 2 ≤ G.degree q.last) : ∃ i, q.Closing i := by
  classical
  by_contra hn
  have hs : G.neighborFinset q.last ⊆ {q ⟨n - 1, by omega⟩} := by
    intro v hv
    have hadj := (G.mem_neighborFinset q.last v).mp hv
    obtain ⟨i, hi⟩ := hp.neighbor_mem q hadj
    have hlt : i.val < n := by
      have hne : i ≠ Fin.last n := by
        intro heq
        exact hadj.ne (by simpa only [heq, last] using hi)
      have : i.val ≠ n := fun heq => hne (Fin.ext heq)
      omega
    have hnp : ¬i.val + 2 ≤ n := by
      intro hproper
      exact hn ⟨i, hproper, by simpa only [hi] using hadj.symm⟩
    apply Finset.mem_singleton.mpr
    rw [← hi]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  have hc := Finset.card_le_card hs
  rw [G.card_neighborFinset_eq_degree, Finset.card_singleton] at hc
  omega

/-- Every possible proper closing of every reachable path. -/
noncomputable def closings (p : IndexedPath G a n) :
    Finset (IndexedPath G a n × Fin (n + 1)) := by
  classical
  exact (p.rotationClass ×ˢ Finset.univ).filter (fun t => t.1.Closing t.2)

omit [DecidableEq V] in
@[simp] theorem mem_closings (p q : IndexedPath G a n) (i : Fin (n + 1)) :
    (q, i) ∈ p.closings ↔ p.Reachable q ∧ q.Closing i := by
  classical
  simp [closings]

/-- A maximum-length closable suffix over the entire class. `minimal` is
exactly equivalent to maximal suffix length because the common length is `n`. -/
structure MaximalClosing (p q : IndexedPath G a n) (i : Fin (n + 1)) : Prop where
  reachable : p.Reachable q
  closing : q.Closing i
  minimal : ∀ (r : IndexedPath G a n) (j : Fin (n + 1)),
    p.Reachable r → r.Closing j → i.val ≤ j.val

omit [DecidableEq V] in
/-- Finite maximization; no rotation-closed collection or protected cycle is
supplied by the caller. -/
theorem exists_maximalClosing [DecidableRel G.Adj] {p : IndexedPath G a n}
    (hp : p.IsLongest) (hdeg : 2 ≤ G.degree p.last) :
    ∃ (q : IndexedPath G a n) (i : Fin (n + 1)), MaximalClosing p q i := by
  classical
  obtain ⟨i, hi⟩ := exists_closing hp p hdeg
  have hs : p.closings.Nonempty := ⟨(p, i), (p.mem_closings p i).mpr ⟨Reachable.refl p, hi⟩⟩
  obtain ⟨⟨q, j⟩, hqj, hmin⟩ := p.closings.exists_min_image (fun t => t.2.val) hs
  obtain ⟨hq, hj⟩ := (p.mem_closings q j).mp hqj
  refine ⟨q, j, hq, hj, ?_⟩
  intro r k hr hk
  exact hmin (r, k) ((p.mem_closings r k).mpr ⟨hr, hk⟩)

omit [Fintype V] [DecidableEq V] in
theorem MaximalClosing.longest_cycle {p q : IndexedPath G a n} {i : Fin (n + 1)}
    (h : MaximalClosing p q i) {r : IndexedPath G a n} {j : Fin (n + 1)}
    (hr : p.Reachable r) (hj : r.Closing j) :
    (r.closingCycle j hj).length ≤ (q.closingCycle i h.closing).length := by
  simp only [length_closingCycle]
  have := h.minimal r j hr hj
  omega

omit [Fintype V] [DecidableEq V] in
/-- No rotation in the full class can cross the maximizing suffix's prefix.
Reversibility is essential: induction starts at the maximizing path `q`,
not at an arbitrary initial representative. -/
theorem MaximalClosing.prefix_eq {p q : IndexedPath G a n} {i : Fin (n + 1)}
    (h : MaximalClosing p q i) {r : IndexedPath G a n} (hr : p.Reachable r) :
    ∀ k : Fin (n + 1), k.val < i.val → r k = q k := by
  have hqr : q.Reachable r := h.reachable.symm.trans hr
  induction hqr with
  | refl => intro k _; rfl
  | @tail r s hqr hrs ih =>
    obtain ⟨j, hj, hc, rfl⟩ := hrs
    have hpr : p.Reachable r := h.reachable.trans hqr
    have hij : i.val ≤ j.val := h.minimal r j hpr ⟨hj, hc⟩
    intro k hk
    rw [rotate_apply, rotationIndex_of_le j k (by omega)]
    exact ih hpr k hk

omit [Fintype V] [DecidableEq V] in
/-- Equal ordered prefixes and equal vertex sets force equal suffix sets.
The injectivity proof excludes a suffix vertex from reappearing in the prefix. -/
theorem suffix_mem_of_prefix {p q : IndexedPath G a n} (i : Fin (n + 1))
    (hset : Set.range q.vertex = Set.range p.vertex)
    (hprefix : ∀ k : Fin (n + 1), k.val < i.val → q k = p k) {v : V}
    (hv : v ∈ (q.suffix i).vertices) : v ∈ (p.suffix i).vertices := by
  obtain ⟨k, hik, hk⟩ := (q.mem_suffix_vertices i v).mp hv
  have hvr : v ∈ Set.range p.vertex := hset ▸ (show v ∈ Set.range q.vertex from ⟨k, hk⟩)
  obtain ⟨j, hj⟩ := hvr
  apply (p.mem_suffix_vertices i v).mpr
  refine ⟨j, ?_, hj⟩
  by_contra hn
  have hji : j.val < i.val := by omega
  have hqj : q j = q k := (hprefix j hji).trans (hj.trans hk.symm)
  have := congrArg Fin.val (q.injective hqj)
  omega

omit [Fintype V] in
/-- The whole class has the same suffix vertex set as the chosen actual cycle. -/
theorem MaximalClosing.suffix_vertices_eq {p q : IndexedPath G a n} {i : Fin (n + 1)}
    (h : MaximalClosing p q i) {r : IndexedPath G a n} (hr : p.Reachable r) :
    (r.suffix i).vertices.toFinset = (q.suffix i).vertices.toFinset := by
  have hset := hr.range_eq.trans h.reachable.range_eq.symm
  have hprefix := h.prefix_eq hr
  ext v
  simp only [List.mem_toFinset]
  exact ⟨suffix_mem_of_prefix i hset hprefix,
    suffix_mem_of_prefix i hset.symm (fun k hk => (hprefix k hk).symm)⟩

/-- Every reachable endpoint, and every one of its original ambient neighbors,
is on the same maximizing actual cycle. -/
theorem MaximalClosing.protects {p q : IndexedPath G a n} {i : Fin (n + 1)}
    (h : MaximalClosing p q i) (hp : p.IsLongest) :
    closedNeighborhood G p.endpoints ⊆ (q.closingCycle i h.closing).support.toFinset := by
  have hsuffix {r : IndexedPath G a n} (hr : p.Reachable r) {v : V}
      (hv : v ∈ (r.suffix i).vertices) :
      v ∈ (q.closingCycle i h.closing).support.toFinset := by
    rw [List.mem_toFinset, q.mem_closingCycle_support i h.closing]
    have := h.suffix_vertices_eq hr
    exact List.mem_toFinset.mp (this ▸ List.mem_toFinset.mpr hv)
  intro v hv
  rcases (mem_closedNeighborhood G p.endpoints v).mp hv with hv | ⟨x, hx, hxv⟩
  · obtain ⟨r, hr, rfl⟩ := (p.mem_endpoints v).mp hv
    apply hsuffix hr
    exact (r.mem_suffix_vertices i r.last).mpr ⟨Fin.last n, by simp; omega, rfl⟩
  · obtain ⟨r, hr, rfl⟩ := (p.mem_endpoints x).mp hx
    obtain ⟨j, hj⟩ := hp.neighbor_mem r hxv
    have hij : i.val ≤ j.val := by
      by_contra hn
      have hjproper : j.val + 2 ≤ n := by have := h.closing.1; omega
      have hjclosing : r.Closing j := ⟨hjproper, by simpa only [hj] using hxv.symm⟩
      have := h.minimal r j hr hjclosing
      omega
    exact hsuffix hr ((r.mem_suffix_vertices i v).mpr ⟨j, hij, hj⟩)

end IndexedPath

/-- Complete structural theorem at any specified root. The returned pool is
*definitionally* all endpoints of the full class of a longest rooted path.
The cycle is the actual longest closable suffix over that class. -/
theorem exists_protected_rotation_cycle [DecidableRel G.Adj] (a : V)
    (hdeg : ∀ v, 2 ≤ G.degree v) :
    ∃ (n : ℕ) (p q : IndexedPath G a n) (i : Fin (n + 1)),
      p.IsLongest ∧ ∃ h : IndexedPath.MaximalClosing p q i,
        (q.closingCycle i h.closing).IsCycle ∧ p.endpoints.Nonempty ∧
        closedNeighborhood G p.endpoints ⊆ (q.closingCycle i h.closing).support.toFinset ∧
        (closedNeighborhood G p.endpoints).card ≤ 3 * p.endpoints.card := by
  obtain ⟨n, p, hp⟩ := IndexedPath.exists_longest G a
  obtain ⟨q, i, h⟩ := IndexedPath.exists_maximalClosing hp (hdeg p.last)
  exact ⟨n, p, q, i, hp, h, q.isCycle_closingCycle i h.closing,
    p.endpoints_nonempty, h.protects hp, IndexedPath.card_closedNeighborhood_endpoints_le hp⟩

/-- Every finite nonempty simple graph of minimum degree at least two has an
actual simple cycle containing the complete original closed neighborhood of
a nonempty set, with closed-neighborhood/mark ratio at most three. -/
theorem exists_protected_cycle [Nonempty V] [DecidableRel G.Adj]
    (hδ : 2 ≤ G.minDegree) :
    ∃ (u : V) (C : G.Walk u u) (R : Finset V),
      C.IsCycle ∧ R.Nonempty ∧ closedNeighborhood G R ⊆ C.support.toFinset ∧
      (closedNeighborhood G R).card ≤ 3 * R.card := by
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨n, p, q, i, hp, h, hC, hR, hsub, hcard⟩ :=
    exists_protected_rotation_cycle a (fun v => hδ.trans (G.minDegree_le_degree v))
  exact ⟨q.last, q.closingCycle i h.closing, p.endpoints, hC, hR, hsub, hcard⟩

/-- List-support version of the same unconditional theorem. -/
theorem exists_protected_cycle_support [Nonempty V] [DecidableRel G.Adj]
    (hδ : 2 ≤ G.minDegree) :
    ∃ (u : V) (C : G.Walk u u) (R : Finset V),
      C.IsCycle ∧ R.Nonempty ∧ (∀ v ∈ closedNeighborhood G R, v ∈ C.support) ∧
      (closedNeighborhood G R).card ≤ 3 * R.card := by
  obtain ⟨u, C, R, hC, hR, hsub, hc⟩ := exists_protected_cycle hδ
  exact ⟨u, C, R, hC, hR, fun v hv => List.mem_toFinset.mp (hsub hv), hc⟩

/-- Direct ambient-edge API: every original edge incident to a marked label
has both ends on the actual cycle, even if that edge is a chord. -/
theorem original_edge_endpoints_mem_support {u : V} {C : G.Walk u u} {R : Finset V}
    (hsub : closedNeighborhood G R ⊆ C.support.toFinset) {x y : V}
    (hx : x ∈ R) (hxy : G.Adj x y) : x ∈ C.support ∧ y ∈ C.support := by
  constructor
  · exact List.mem_toFinset.mp (hsub (subset_closedNeighborhood G R hx))
  · exact List.mem_toFinset.mp (hsub ((mem_closedNeighborhood G R y).mpr (.inr ⟨x, hx, hxy⟩)))

/-- Nonnegative vertex prices may be transferred from the actual cycle to the
entire original star support, counting shared neighbors just once. -/
theorem sum_closedNeighborhood_le_cycle {u : V} {C : G.Walk u u} {R : Finset V}
    (hsub : closedNeighborhood G R ⊆ C.support.toFinset) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) :
    ∑ v ∈ closedNeighborhood G R, w v ≤ ∑ v ∈ C.support.toFinset, w v :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)

end ProtectedRotation
