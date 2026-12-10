import Submission.Common

/-!
# Bipartiteness of a neighborhood of finitely many roots

Join two distinct roots when there is an ambient walk of length at most `2 * r + 1`
between them. Every edge of the induced neighborhood joins vertices whose chosen roots
are in the same component of this finite auxiliary graph. A simple path in that graph
lifts to a bounded ambient walk. Choosing one root per auxiliary component therefore
gives uniformly short walks to the vertices of the neighborhood, with a common starting
point across each edge. The parity of these walks is a two-coloring: a monochromatic
edge would give a short odd closed walk.

Only the root set is finite; the ambient vertex type is arbitrary.
-/

namespace Erdos74Proof

open SimpleGraph

universe u

/-- Membership in an iterated closed neighborhood supplies a bounded walk from a root. -/
theorem exists_root_walk_of_mem_iterNeighborhood {V : Type u} (G : SimpleGraph V)
    (S : Set V) (r : ℕ) {v : V} (hv : v ∈ iterNeighborhood G S r) :
    ∃ a ∈ S, ∃ p : G.Walk a v, p.length ≤ r := by
  induction r generalizing v with
  | zero => exact ⟨v, hv, .nil, by simp⟩
  | succ r ih =>
    rcases hv with hv | ⟨w, hw, hwv⟩
    · obtain ⟨a, ha, p, hp⟩ := ih hv
      exact ⟨a, ha, p, hp.trans (Nat.le_succ r)⟩
    · obtain ⟨a, ha, p, hp⟩ := ih hw
      refine ⟨a, ha, p.concat hwv, ?_⟩
      simpa only [Walk.length_concat] using Nat.add_le_add_right hp 1

/-- A finite graph recording the existence of short ambient walks between roots.
Loops can be discarded because only reachability, not parity, is used here. -/
private def rootWalkGraph {V : Type u} (G : SimpleGraph V) (S : Finset V) (k : ℕ) :
    SimpleGraph S where
  Adj a b := a ≠ b ∧ ∃ p : G.Walk a.val b.val, p.length ≤ k
  symm := ⟨by
    rintro a b ⟨hab, p, hp⟩
    exact ⟨hab.symm, p.reverse, by simpa only [Walk.length_reverse] using hp⟩⟩
  loopless := ⟨by
    intro a ha
    exact ha.1 rfl⟩

/-- Each auxiliary edge can be replaced by an ambient walk of length at most `k`. -/
private theorem rootWalkGraph_lift {V : Type u} (G : SimpleGraph V) (S : Finset V)
    (k : ℕ) {a b : S} (q : (rootWalkGraph G S k).Walk a b) :
    ∃ p : G.Walk a.val b.val, p.length ≤ k * q.length := by
  induction q with
  | nil => exact ⟨.nil, by simp⟩
  | @cons a b c hab q ih =>
    obtain ⟨p, hp⟩ := hab.2
    obtain ⟨p', hp'⟩ := ih
    refine ⟨p.append p', ?_⟩
    simp only [Walk.length_append, Walk.length_cons]
    calc
      p.length + p'.length ≤ k + k * q.length := Nat.add_le_add hp hp'
      _ = k * (q.length + 1) := by ring

/-- Finite auxiliary connectivity has a bounded ambient witness. -/
private theorem rootWalkGraph_short_walk {V : Type u} (G : SimpleGraph V) (S : Finset V)
    (k : ℕ) {a b : S} (hab : (rootWalkGraph G S k).Reachable a b) :
    ∃ p : G.Walk a.val b.val, p.length ≤ k * S.card := by
  classical
  obtain ⟨q, hq⟩ := hab.exists_isPath
  obtain ⟨p, hp⟩ := rootWalkGraph_lift G S k q
  refine ⟨p, hp.trans (Nat.mul_le_mul_left k ?_)⟩
  exact (by simpa only [Fintype.card_coe] using hq.length_lt.le)

/-- If there is no short odd closed walk, the radius-`r` neighborhood of a finite root
set is bipartite. No finiteness assumption on the ambient vertex type is needed. -/
theorem ball_colorable {V : Type u} (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (h : ShortOddFree G (ballBound r S.card)) :
    (G.induce (iterNeighborhood G (S : Set V) r)).Colorable 2 := by
  classical
  let B : Set V := iterNeighborhood G (S : Set V) r
  let K := rootWalkGraph G S (2 * r + 1)
  have hroot (v : B) : ∃ a : S, ∃ p : G.Walk a.val v.val, p.length ≤ r := by
    obtain ⟨a, ha, p, hp⟩ := exists_root_walk_of_mem_iterNeighborhood G (S : Set V) r v.property
    exact ⟨⟨a, ha⟩, p, hp⟩
  choose a P hP using hroot
  let rep (c : K.ConnectedComponent) : S := c.exists_rep.choose
  have hrep (c : K.ConnectedComponent) : K.connectedComponentMk (rep c) = c :=
    c.exists_rep.choose_spec
  have hwalk (v : B) :
      ∃ p : G.Walk (rep (K.connectedComponentMk (a v))).val v.val,
        p.length ≤ (2 * r + 1) * S.card + r := by
    have hr : K.Reachable (rep (K.connectedComponentMk (a v))) (a v) :=
      ConnectedComponent.exact (hrep _)
    obtain ⟨q, hq⟩ := rootWalkGraph_short_walk G S (2 * r + 1) hr
    refine ⟨q.append (P v), ?_⟩
    simpa only [Walk.length_append] using Nat.add_le_add hq (hP v)
  choose Q hQ using hwalk
  refine ⟨Coloring.mk (fun v : B => (⟨(Q v).length % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ?_⟩
  intro v w hvw heq
  change G.Adj v.val w.val at hvw
  have hab : K.Reachable (a v) (a w) := by
    by_cases he : a v = a w
    · rw [he]
    · apply Adj.reachable
      refine ⟨he, ((P v).concat hvw).append (P w).reverse, ?_⟩
      simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
      have hv := hP v
      have hw := hP w
      omega
  have hstart : (rep (K.connectedComponentMk (a v))).val =
      (rep (K.connectedComponentMk (a w))).val :=
    congrArg (fun c => (rep c).val) (ConnectedComponent.sound hab)
  let q := ((Q v).concat hvw).append ((Q w).reverse.copy rfl hstart.symm)
  have hlen : q.length = (Q v).length + 1 + (Q w).length := by
    simp only [q, Walk.length_append, Walk.length_concat, Walk.length_copy, Walk.length_reverse]
  have heven : Even q.length := h _ q (by
    rw [hlen]
    have hv := hQ v
    have hw := hQ w
    dsimp [ballBound]
    nlinarith)
  have hmod : (Q v).length % 2 = (Q w).length % 2 := congrArg Fin.val heq
  rw [Nat.even_iff, hlen] at heven
  omega

end Erdos74Proof
