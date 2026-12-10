import Submission.P15Fault
import Submission.Cover
import Submission.P9ShellColor
import Submission.Layers

/-! # Bipartite shells from a slow sparse profile

Choose a few edge faults at each scale. Expand the cumulative endpoints to balls
of radius the scale index. Inside the difference of successive expanded sets, the
preceding faults are absent. This shell is covered by a bounded number of balls in
the fault-deleted graph, allowing its global bipartition to be read from the test.
-/

open SimpleGraph
namespace E74

def shellL (i : ℕ) : ℕ := i + coverBound (i+1) (2*(i+2)^2)

theorem colorable_of_sparse_scales {V : Type*} (G : SimpleGraph V) (h : ∀ i : ℕ,
    ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ W : Finset V, W.card ≤ shellL i →
    ∃ c : V → Bool, ∀ ⦃x y : V⦄, x ∈ W → y ∈ W →
      (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y) : G.Colorable 4 := by
  classical
  choose E hsize hcolor using h
  let T (i : ℕ) := endpoints (E i)
  let C (i : ℕ) := prefixCenters T i
  let U (i : ℕ) : Set V := {x | ∃ s ∈ C i, ∃ p : G.Walk x s, p.length ≤ i}
  have hT (i : ℕ) : (T i).card ≤ 2*i :=
    (card_endpoints_le _).trans (Nat.mul_le_mul_left _ (hsize i))
  have hc (i : ℕ) : (C i).card ≤ 2*(i+1)^2 := prefixCenters_card T hT i
  have centers {i : ℕ} {v : V} (hv : v ∈ T i) : v ∈ U i :=
    ⟨v, subset_prefixCenters T (j := i) (i := i) le_rfl hv, .nil, Nat.zero_le _⟩
  have inc : Monotone U := by
    rintro i j hij v ⟨s,hs,p,hp⟩
    exact ⟨s, prefixCenters_mono T hij hs, p, hp.trans hij⟩
  apply layers_colorable U inc
  · rintro i x y ⟨s, hs, p, hp⟩ hxy
    exact ⟨s, prefixCenters_mono T (Nat.le_succ _) hs, .cons hxy.symm p, Nat.succ_le_succ hp⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨s, hs, p, hp⟩
    have ⟨j,hj,hs⟩ := (mem_prefixCenters_iff T).mp hs
    have : (T j).card = 0 := by have := hT j; omega
    simp [Finset.card_eq_zero.mp this] at hs
  · intro i
    let H := G.deleteEdges (E i : Set _)
    let S := U (i+1) \ U i
    have cov : ∀ x ∈ S, ∃ t ∈ C (i+1), ∃ p : H.Walk x t, p.length ≤ i+1 := by
      intro x hx
      obtain ⟨s,hs,p,hp⟩ := hx.1
      obtain ⟨t, ht, q, hq⟩ := lastFault (E i) (C (i+1)) hs p hp
      exact ⟨t, ht.elim id (fun h => subset_prefixCenters T (Nat.le_succ i) h), q, hq⟩
    have prob (W : Finset V) (hw : W.card ≤ coverBound (i+1) (C (i+1)).card) :
        ∃ c : V → Bool, ∀ x ∈ W, ∀ y ∈ W, H.Adj x y → c x ≠ c y := by
      have hnum := hc (i+1)
      have hbb : coverBound (i+1) (C (i+1)).card ≤ coverBound (i+1) (2*(i+2)^2) := by
        unfold coverBound; gcongr; decide
      obtain ⟨c,hh⟩ := hcolor i W (hw.trans (hbb.trans (Nat.le_add_left _ _)))
      exact ⟨c, fun x hx y hy hadj ↦ hh hx hy hadj⟩
    obtain ⟨c,hh⟩ := coverColor H S (C (i+1)) (i+1) cov prob
    exact ⟨c, fun x y hx hy hadj ↦ hh x hx y hy
        (deleteEdges_adj.mpr ⟨hadj, fun hbad => hx.2 (centers (endpoints_left hbad))⟩)⟩
  · intro W
    obtain ⟨c,hh⟩ := hcolor W.card W (Nat.le_add_right _ _)
    exact ⟨W.card, c, fun x y hx hy hxout _ hxy ↦ hh hx hy
      (deleteEdges_adj.mpr ⟨hxy, fun hbad => hxout (centers (endpoints_left hbad))⟩)⟩
end E74
