import Submission.GraphTools

/-!
# Bipartiteness of a bounded-radius neighborhood after deleting root edges

A graph covered by short walks from a finite set of roots has a small certificate
of nonbipartiteness: for each assignment of two colors to the roots, retain the
two short walks to the endpoints of an edge on which that assignment fails.
-/

open SimpleGraph Fin.NatCast

namespace Erdos74Proof

universe u
variable {V : Type u}

private lemma fin_two_eq_add_one {a b : Fin 2} (h : a ≠ b) : b = a + 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- Along a walk, a proper two-coloring is determined by its initial color. -/
private lemma color_along_walk {H : SimpleGraph V} {u v : V} (p : H.Walk u v)
    (c : V → Fin 2)
    (hc : ∀ {x y}, x ∈ p.support → y ∈ p.support → H.Adj x y → c x ≠ c y) :
    c v = c u + (p.length : Fin 2) := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
      have hcw : c w = c u + 1 := fin_two_eq_add_one
        (hc (by simp) (by simp [p.start_mem_support]) h)
      have hcp : c v = c w + (p.length : Fin 2) := ih (by
        intro x y hx hy hxy
        exact hc (by simp [hx]) (by simp [hy]) hxy)
      simpa [Walk.length_cons, Nat.cast_add, hcw, add_assoc, add_comm,
        add_left_comm] using hcp

/-- Local bipartiteness suffices when every nonisolated vertex has a short walk
from a root. Isolated vertices require no root and can be assigned color zero. -/
theorem isBipartite_of_bounded_root_cover (H : SimpleGraph V) (Z : Finset V) (r : ℕ)
    (hcover : ∀ v, (∃ w, H.Adj v w) →
      ∃ z ∈ Z, ∃ p : H.Walk z v, p.length ≤ r)
    (hlocal : LocallyBipartite H (radiusBound Z.card r)) : H.IsBipartite := by
  classical
  let N := {v : V // ∃ w, H.Adj v w}
  have hwalk : ∀ v : N, ∃ z : Z, ∃ p : H.Walk (z : V) (v : V), p.length ≤ r := by
    intro v
    obtain ⟨z, hz, p, hp⟩ := hcover v v.property
    exact ⟨⟨z, hz⟩, p, hp⟩
  choose root p hp using hwalk
  let A := Z → Fin 2
  by_contra hnot
  have hbad : ∀ a : A, ∃ u v : N, H.Adj (u : V) (v : V) ∧
      a (root u) + ((p u).length : Fin 2) =
        a (root v) + ((p v).length : Fin 2) := by
    intro a
    by_contra! hgood
    apply hnot
    refine ⟨Coloring.mk (fun v => if hv : ∃ w, H.Adj v w then
      a (root ⟨v, hv⟩) + ((p ⟨v, hv⟩).length : Fin 2) else 0) ?_⟩
    intro u v huv
    have hu : ∃ w, H.Adj u w := ⟨v, huv⟩
    have hv : ∃ w, H.Adj v w := ⟨u, huv.symm⟩
    simpa only [dif_pos hu, dif_pos hv] using hgood ⟨u, hu⟩ ⟨v, hv⟩ huv
  choose left right hedge hsame using hbad
  let S : A → Finset V := fun a =>
    (p (left a)).support.toFinset ∪ (p (right a)).support.toFinset
  let U : Finset V := Z ∪ Finset.univ.biUnion S
  have hS_card (a : A) : (S a).card ≤ 2 * (r + 1) := by
    have hl := List.toFinset_card_le (p (left a)).support
    have hr := List.toFinset_card_le (p (right a)).support
    rw [Walk.length_support] at hl hr
    have hpl := hp (left a)
    have hpr := hp (right a)
    have hu := Finset.card_union_le (p (left a)).support.toFinset
      (p (right a)).support.toFinset
    dsimp [S]
    omega
  have hA_card : Fintype.card A = 2 ^ Z.card := by
    simp [A]
  have hU_card : U.card ≤ radiusBound Z.card r := by
    calc
      U.card ≤ Z.card + (Finset.univ.biUnion S).card := Finset.card_union_le _ _
      _ ≤ Z.card + ∑ a : A, (S a).card :=
        Nat.add_le_add_left (Finset.card_biUnion_le) _
      _ ≤ Z.card + ∑ _a : A, 2 * (r + 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum fun a _ => hS_card a) _
      _ = radiusBound Z.card r := by simp [radiusBound, hA_card]
  obtain ⟨c⟩ := hlocal U hU_card
  let a : A := fun z => c (z : V)
  have hleft : ∀ x ∈ (p (left a)).support, x ∈ U := by
    intro x hx
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    exact ⟨a, Finset.mem_univ _, Finset.mem_union_left _ (List.mem_toFinset.mpr hx)⟩
  have hright : ∀ x ∈ (p (right a)).support, x ∈ U := by
    intro x hx
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    exact ⟨a, Finset.mem_univ _, Finset.mem_union_right _ (List.mem_toFinset.mpr hx)⟩
  have hcl : c (left a : V) =
      a (root (left a)) + ((p (left a)).length : Fin 2) := by
    apply color_along_walk
    intro x y hx hy hxy
    exact c.valid ⟨hxy, hleft x hx, hleft y hy⟩
  have hcr : c (right a : V) =
      a (root (right a)) + ((p (right a)).length : Fin 2) := by
    apply color_along_walk
    intro x y hx hy hxy
    exact c.valid ⟨hxy, hright x hx, hright y hy⟩
  exact c.valid ⟨hedge a, hleft _ (p (left a)).end_mem_support,
    hright _ (p (right a)).end_mem_support⟩ (hcl.trans ((hsame a).trans hcr.symm))

/-- A walk from a root stays in the radius neighborhood up to its own length. -/
private lemma support_subset_nbhd (G : SimpleGraph V) (Z : Finset V) (r : ℕ)
    {z v : V} (p : G.Walk z v) (hz : z ∈ Z) (hp : p.length ≤ r) :
    ∀ x ∈ p.support, x ∈ nbhd G Z r := by
  classical
  intro x hx
  exact ⟨z, hz, p.takeUntil x hx, (p.length_takeUntil_le_length hx).trans hp⟩

/-- Deleting edges whose endpoints are roots does not increase the distance
from the root set. At a deleted edge, restart the walk at its final endpoint. -/
private lemma walk_delete_reset (G : SimpleGraph V) (D : Finset (Sym2 V))
    (Z : Finset V) (S : Set V) (hD : endpoints D ⊆ Z)
    {z v : V} (p : G.Walk z v) :
    z ∈ Z → (∀ x ∈ p.support, x ∈ S) →
      ∃ w ∈ Z, ∃ q : (onSet (G.deleteEdges (D : Set (Sym2 V))) S).Walk w v,
        q.length ≤ p.length := by
  classical
  induction p using Walk.concatRec with
  | Hnil =>
      intro hz _
      exact ⟨_, hz, Walk.nil, le_rfl⟩
  | @Hconcat u v w p hadj ih =>
      intro hz hs
      by_cases hd : s(v, w) ∈ D
      · have hw : w ∈ Z := hD (by
          apply Finset.mem_biUnion.mpr
          exact ⟨s(v, w), hd, by simp⟩)
        exact ⟨w, hw, Walk.nil, Nat.zero_le _⟩
      · obtain ⟨z', hz', q, hq⟩ := ih hz (fun x hx =>
          hs x (p.support_subset_support_concat hadj hx))
        have hvS : v ∈ S := hs v
          (p.support_subset_support_concat hadj p.end_mem_support)
        have hwS : w ∈ S := hs w (p.concat hadj).end_mem_support
        let h : (onSet (G.deleteEdges (D : Set (Sym2 V))) S).Adj v w :=
          ⟨deleteEdges_adj.mpr ⟨hadj, hd⟩, hvS, hwS⟩
        refine ⟨z', hz', q.concat h, ?_⟩
        simpa only [Walk.length_concat] using Nat.add_le_add_right hq 1

/-- If the deleted edges have endpoints among the roots, local bipartiteness
on the finite consistency bound forces their entire radius neighborhood to be
bipartite. The neighborhood is measured in the original graph. -/
theorem neighborhood_delete_bipartite [Fintype V] (G : SimpleGraph V)
    (D : Finset (Sym2 V)) (Z : Finset V) (r : ℕ) (hD : endpoints D ⊆ Z)
    (hlocal : LocallyBipartite (G.deleteEdges (D : Set (Sym2 V)))
      (radiusBound Z.card r)) :
    (onSet (G.deleteEdges (D : Set (Sym2 V))) (nbhd G Z r)).IsBipartite := by
  classical
  apply isBipartite_of_bounded_root_cover _ Z r
  · intro v hv
    obtain ⟨w, hvw⟩ := hv
    obtain ⟨z, hz, p, hp⟩ := hvw.2.1
    obtain ⟨z', hz', q, hq⟩ := walk_delete_reset G D Z (nbhd G Z r) hD p hz
      (support_subset_nbhd G Z r p hz hp)
    exact ⟨z', hz', q, hq.trans hp⟩
  · intro S hS
    exact Colorable.mono_left (onSet_mono (onSet_le _ _) (Set.Subset.refl _))
      (hlocal S hS)

end Erdos74Proof
