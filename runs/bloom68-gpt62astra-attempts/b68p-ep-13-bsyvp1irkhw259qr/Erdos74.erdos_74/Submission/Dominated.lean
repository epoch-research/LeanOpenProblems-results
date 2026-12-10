import FormalConjecturesUtil

/-! # Two-coloring a set dominated by finitely many centers -/

namespace Erdos74

open SimpleGraph

variable {V : Type*}

/-- Distinct centers are linked when a short walk in the ambient graph joins them. -/
private def centerGraph (H : SimpleGraph V) (C : Finset V) (L : ℕ) : SimpleGraph C where
  Adj a b := a ≠ b ∧ ∃ p : H.Walk a.val b.val, p.length ≤ L
  symm := ⟨fun _ _ ⟨hne, p, hp⟩ ↦ ⟨hne.symm, p.reverse, by simpa using hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Replace each center-graph link by one of its witnessing walks. -/
private lemma expand_center_walk {H : SimpleGraph V} {C : Finset V} {L : ℕ} {a b : C}
    (p : (centerGraph H C L).Walk a b) : ∃ q : H.Walk a.val b.val, q.length ≤ p.length * L := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons hab p ih =>
    obtain ⟨e, he⟩ := hab.2
    obtain ⟨q, hq⟩ := ih
    refine ⟨e.append q, ?_⟩
    rw [Walk.length_append, Walk.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Vertices in one induced component can be joined by a bounded *ambient* walk:
compress the sequence of centers to a path, then add the two endpoint walks. -/
private lemma bounded_walk_of_reachable {H : SimpleGraph V} {S : Set V} {C : Finset V} {r : ℕ}
    (center : S → C) (spoke : ∀ v : S, H.Walk v.val (center v).val)
    (hspoke : ∀ v, (spoke v).length ≤ r) {x y : S} (hxy : (H.induce S).Reachable x y) :
    ∃ q : H.Walk x.val y.val, q.length ≤ (C.card + 1) * (2 * r + 1) := by
  have link {v w : S} (h : (H.induce S).Adj v w) :
      (centerGraph H C (2 * r + 1)).Reachable (center v) (center w) := by
    by_cases heq : center v = center w
    · exact heq ▸ Reachable.rfl
    · apply Adj.reachable
      refine ⟨heq, ((spoke v).reverse.concat (show H.Adj v.val w.val from h)).append (spoke w), ?_⟩
      rw [Walk.length_append, Walk.length_concat, Walk.length_reverse]
      have := hspoke v
      have := hspoke w
      omega
  have hr : (centerGraph H C (2 * r + 1)).Reachable (center x) (center y) := by
    obtain ⟨p⟩ := hxy
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (link h).trans ih
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hlen : p.length ≤ C.card := by simpa using hp.length_lt.le
  obtain ⟨q, hq⟩ := expand_center_walk p
  refine ⟨((spoke x).append q).append (spoke y).reverse, ?_⟩
  simp only [Walk.length_append, Walk.length_reverse, Nat.add_mul, Nat.one_mul]
  have hbound := hq.trans (Nat.mul_le_mul_right (2 * r + 1) hlen)
  have := hspoke x
  have := hspoke y
  omega

/-- A set covered by radius-`r` walks to finitely many centers induces a bipartite graph
if every sufficiently short closed walk in the ambient graph has even length. -/
theorem dominated_bipartite {V : Type*} (H : SimpleGraph V) (S : Set V) (C : Finset V) (r : ℕ)
    (hdom : ∀ v ∈ S, ∃ c ∈ C, ∃ p : H.Walk v c, p.length ≤ r)
    (hshort : ∀ (v : V) (p : H.Walk v v),
      p.length ≤ 2 * (C.card + 1) * (2 * r + 1) + 1 → Even p.length) :
    (H.induce S).Colorable 2 := by
  classical
  have hcenter (v : S) : ∃ c : C, ∃ p : H.Walk v.val c.val, p.length ≤ r := by
    obtain ⟨c, hc, p, hp⟩ := hdom v.val v.property
    exact ⟨⟨c, hc⟩, p, hp⟩
  choose center spoke hspoke using hcenter
  apply colorable_iff_forall_connectedComponent.2
  intro K
  obtain ⟨x, hx⟩ := K.nonempty_supp
  have hroot (a : K) : ∃ p : H.Walk x.val a.val.val, p.length ≤ (C.card + 1) * (2 * r + 1) :=
    bounded_walk_of_reachable center spoke hspoke (K.reachable_of_mem_supp hx a.property)
  choose path hpath using hroot
  refine ⟨Coloring.mk (fun a ↦ ⟨(path a).length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro a b hab heq
  have hmod : (path a).length % 2 = (path b).length % 2 := congrArg Fin.val heq
  let loop := ((path a).concat (show H.Adj a.val.val b.val.val from hab)).append (path b).reverse
  have hlen : loop.length = (path a).length + 1 + (path b).length := by simp [loop]
  have hle : loop.length ≤ 2 * (C.card + 1) * (2 * r + 1) + 1 := by
    rw [hlen, Nat.mul_assoc]
    have := hpath a
    have := hpath b
    omega
  have heven := Nat.even_iff.mp (hshort x.val loop hle)
  rw [hlen] at heven
  omega

end Erdos74
