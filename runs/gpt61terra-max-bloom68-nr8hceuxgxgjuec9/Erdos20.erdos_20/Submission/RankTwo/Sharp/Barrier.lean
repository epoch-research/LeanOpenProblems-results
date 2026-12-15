import Submission.RankTwo.Sharp.GraphModel

/-!
# Tutte barrier from a bounded matching number

Adjoin `n - (2ν+2)` universal vertices.  A perfect matching would yield
more than `ν` original edges.  Tutte's theorem gives a violating set.  The
order of the extension is even; consequently a violation has at least two
odd components.  A surviving universal vertex would make the deletion
connected, so the violating set contains all adjoined vertices.
-/

namespace Erdos20SharpRankTwo

open Finset Set Erdos20FiniteLemma Erdos20RankTwoAll

/-- Obtain a Tutte-violating set containing all universal vertices. -/
theorem extension_has_barrier {α : Type} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (ν : ℕ)
    (hmatching : ∀ P ⊆ F, DisjointPacking P → P.card ≤ ν)
    (hn : 2 * ν + 2 ≤ Fintype.card α) :
    ∃ U : Set (α ⊕ Fin (Fintype.card α - (2 * ν + 2))),
      (universalExtension F _).IsTutteViolator U ∧
      ∀ j : Fin (Fintype.card α - (2 * ν + 2)), Sum.inr j ∈ U := by
  classical
  let m := Fintype.card α - (2 * ν + 2)
  let H := universalExtension F m
  change ∃ U : Set (α ⊕ Fin m), H.IsTutteViolator U ∧ ∀ j : Fin m, Sum.inr j ∈ U
  have hm : m + (2 * ν + 2) = Fintype.card α := by dsimp [m]; omega
  have heven : Even (Nat.card (α ⊕ Fin m)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Nat.even_iff]
    omega
  have hno : ¬ ∃ M : H.Subgraph, M.IsPerfectMatching := by
    rintro ⟨M, hM⟩
    have hn' : 2 * ν + m < Fintype.card α := by omega
    exact extension_no_perfect_matching F m ν hmatching hn' M hM
  have hviol : ∃ U : Set (α ⊕ Fin m), H.IsTutteViolator U := by
    by_contra h
    apply hno
    apply (SimpleGraph.tutte (G := H)).mpr
    intro U hU
    exact h ⟨U, hU⟩
  obtain ⟨U, hU⟩ := hviol
  refine ⟨U, hU, ?_⟩
  intro j
  by_contra hj
  let D : H.Subgraph := (⊤ : H.Subgraph).deleteVerts U
  let W := D.verts
  let Q : SimpleGraph W := D.coe
  have hU' : U.ncard < Q.oddComponents.ncard := hU
  let w : W := ⟨Sum.inr j, by
    change Sum.inr j ∈ ((⊤ : H.Subgraph).deleteVerts U).verts
    exact ⟨by trivial, hj⟩⟩
  have hadj (v : W) (hne : v ≠ w) : Q.Adj v w := by
    have hne' : (v : α ⊕ Fin m) ≠ Sum.inr j := by
      intro hv
      apply hne
      apply Subtype.ext
      exact hv
    change D.Adj (v : α ⊕ Fin m) (w : α ⊕ Fin m)
    apply SimpleGraph.Subgraph.deleteVerts_adj.mpr
    exact ⟨by simp, v.property.2, by simp, hj, extension_inr_adj F m v j hne'⟩
  have hpre : Q.Preconnected := by
    intro v z
    have hv : Q.Reachable v w := by
      by_cases h : v = w
      · subst v; exact SimpleGraph.Reachable.refl w
      · exact (hadj v h).reachable
    have hz : Q.Reachable w z := by
      by_cases h : z = w
      · subst z; exact SimpleGraph.Reachable.refl w
      · exact (hadj z h).symm.reachable
    exact hv.trans hz
  let : Subsingleton Q.ConnectedComponent := hpre.subsingleton_connectedComponent
  have hqle : Q.oddComponents.ncard ≤ 1 := by
    apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
    intro a b ha hb
    exact Subsingleton.elim a b
  have hUzero : U.ncard = 0 := by omega
  have hempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hUzero
  have hqone : Q.oddComponents.ncard = 1 := by omega
  have hoddW : Odd (Nat.card W) := Q.odd_ncard_oddComponents.mp (by rw [hqone]; decide)
  have hcardW : Nat.card W = Nat.card (α ⊕ Fin m) := by
    change Nat.card ((⊤ : H.Subgraph).deleteVerts U).verts = _
    rw [Nat.card_coe_set_eq, SimpleGraph.Subgraph.deleteVerts_verts,
      SimpleGraph.Subgraph.verts_top, hempty]
    simp
  rw [hcardW] at hoddW
  exact (Nat.not_odd_iff_even.mpr heven) hoddW

end Erdos20SharpRankTwo
