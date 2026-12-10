import FormalConjecturesUtil

/-!
# Two-coloring a set covered by ambient balls

Join two distinct centers when an ambient walk of length at most `2 * r + 1`
connects them. Labels of adjacent covered vertices belong to the same center
component. Taking one root per center component, we only need a simple path of
centers to reach any given label, even if the covered set is infinite.
-/

namespace E74

open SimpleGraph

variable {V : Type*}

/-- Length budget for an odd-loop obstruction to two-coloring the covered set. -/
def coverBound (q r : ℕ) : ℕ := 2 * (q * (2 * r + 1) + r) + 1

private def centerGraph (G : SimpleGraph V) (X : Finset V) (L : ℕ) : SimpleGraph X where
  Adj i j := i ≠ j ∧ ∃ p : G.Walk i.val j.val, p.length ≤ L
  symm := ⟨fun _ _ ⟨hne, p, hp⟩ ↦ ⟨hne.symm, p.reverse, by simpa using hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Replace each hop of a center walk by an ambient walk witnessing that hop. -/
private theorem expand_center_walk {G : SimpleGraph V} {X : Finset V} {L : ℕ} {i j : X}
    (w : (centerGraph G X L).Walk i j) :
    ∃ p : G.Walk i.val j.val, p.length ≤ w.length * L := by
  induction w with
  | nil => exact ⟨.nil, by simp⟩
  | cons h w ih =>
    obtain ⟨a, ha⟩ := h.2
    obtain ⟨b, hb⟩ := ih
    refine ⟨a.append b, ?_⟩
    rw [Walk.length_append, Walk.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Adjacent vertices share a root, and every vertex has a short ambient walk
from its root. The roots can be chosen among the centers themselves. -/
private theorem cover_roots (G : SimpleGraph V) (s : Set V) (X : Finset V) (q r : ℕ)
    (hx : X.card ≤ q) (hc : ∀ x ∈ s, ∃ z ∈ X, ∃ p : G.Walk x z, p.length ≤ r) :
    ∃ root : s → V, (∀ ⦃x y : s⦄, (G.induce s).Adj x y → root x = root y) ∧
      ∀ x : s, ∃ p : G.Walk (root x) x.val, p.length ≤ q * (2 * r + 1) + r := by
  classical
  have covered (x : s) : ∃ i : X, ∃ p : G.Walk x.val i.val, p.length ≤ r := by
    obtain ⟨z, hz, p, hp⟩ := hc x x.property
    exact ⟨⟨z, hz⟩, p, hp⟩
  choose label leg hleg using covered
  let H := centerGraph G X (2 * r + 1)
  let comp (x : s) := H.connectedComponentMk (label x)
  refine ⟨fun x ↦ ((comp x).out : V), ?_, ?_⟩
  · intro x y hxy
    apply congrArg (fun C : H.ConnectedComponent ↦ (C.out : V))
    by_cases heq : label x = label y
    · exact congrArg H.connectedComponentMk heq
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    refine ⟨heq, ((leg x).reverse.concat (induce_adj.mp hxy)).append (leg y), ?_⟩
    rw [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    have := hleg x
    have := hleg y
    omega
  · intro x
    have hr : H.Reachable (comp x).out (label x) := ConnectedComponent.exact (comp x).out_eq
    obtain ⟨w, hw⟩ := hr.exists_isPath
    have hwX : w.length ≤ X.card := by simpa using hw.length_lt.le
    obtain ⟨p, hp⟩ := expand_center_walk w
    refine ⟨p.append (leg x).reverse, ?_⟩
    rw [Walk.length_append, Walk.length_reverse]
    exact add_le_add (hp.trans (Nat.mul_le_mul_right _ (hwX.trans hx))) (hleg x)

/-- A set covered by `q` ambient radius-`r` balls is two-colorable if all
ambient closed walks up to `coverBound q r` have even length. -/
theorem colorable_of_cover (G : SimpleGraph V) (s : Set V) (X : Finset V) (q r : ℕ)
    (hx : X.card ≤ q) (hc : ∀ x ∈ s, ∃ z ∈ X, ∃ p : G.Walk x z, p.length ≤ r)
    (heven : ∀ x (p : G.Walk x x), p.length ≤ coverBound q r → Even p.length) :
    (G.induce s).Colorable 2 := by
  classical
  obtain ⟨root, root_eq, hwalk⟩ := cover_roots G s X q r hx hc
  choose path hpath using hwalk
  refine ⟨Coloring.mk (fun x ↦ Fin.ofNat 2 (path x).length) ?_⟩
  intro x y hxy heq
  let loop := ((path x).concat (induce_adj.mp hxy)).append
    ((path y).reverse.copy rfl (root_eq hxy).symm)
  have hlen : loop.length = (path x).length + 1 + (path y).length := by simp [loop]
  have hshort : loop.length ≤ coverBound q r := by
    rw [hlen, coverBound]
    have := hpath x
    have := hpath y
    omega
  have hmod := Nat.even_iff.mp (heven (root x) loop hshort)
  rw [hlen] at hmod
  have heq' : (path x).length % 2 = (path y).length % 2 := by
    simpa using congrArg Fin.val heq
  omega

end E74
