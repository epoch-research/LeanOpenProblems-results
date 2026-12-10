import Submission.P9ShellColor
import Submission.Cover
import Submission.Layers
import Submission.P15Fault

/-! # Four-coloring from small edge sets repairing each scale -/
namespace E74
open SimpleGraph

def shellL (i : ℕ) := i + coverBound (i+1) (2*(i+2)^2)

/-- If a budget of `i` deletions suffices globally to deal with all small vertex sets at scale
`shellL i`, then the shells about the cumulative fault endpoints are bipartite. -/
theorem colorable_of_sparse_scales {V : Type*} (G : SimpleGraph V) (h : ∀ i : ℕ,
    ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ W : Finset V, W.card ≤ shellL i →
    ∃ c : V → Bool, ∀ ⦃x y⦄, x∈W → y∈W → (G.deleteEdges (E:Set _)).Adj x y → c x≠c y) :
    G.Colorable 4 := by
  classical
  choose E hE hsmall using h
  let T := fun i => endpoints (E i)
  let C := prefixCenters T
  have hT j : (T j).card ≤ 2*j := (card_endpoints_le _).trans (Nat.mul_le_mul_left _ (hE _))
  have incC : Monotone C := prefixCenters_mono T
  let U (i : ℕ) : Set V := {x | ∃ z∈C i, ∃ p : G.Walk x z, p.length ≤ i}
  have center {i x} (hx : x ∈ T i) : x ∈ U i := ⟨x, subset_prefixCenters T (le_refl _) hx, .nil, Nat.zero_le _⟩
  have mono : Monotone U := by
    intro i j hij x hx
    obtain ⟨z, hz, p, hp⟩ := hx
    exact ⟨z, incC hij hz, p, hp.trans hij⟩
  have nb {i x y} (hx : x ∈ U i) (hxy : G.Adj x y) : y ∈ U (i+1) := by
    obtain ⟨z, hz, p, hp⟩ := hx
    exact ⟨z, incC (Nat.le_succ _) hz, .cons hxy.symm p, Nat.succ_le_succ hp⟩
  have empty : U 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rcases hx with ⟨z, hz, _⟩
    rcases (mem_prefixCenters_iff T).mp hz with ⟨j,hj,hz⟩
    have h0 : (T j).card = 0 := by have := hT j; omega
    simp [Finset.card_eq_zero.mp h0] at hz
  apply layers_colorable U mono nb empty
  · intro i
    let H := G.deleteEdges (E i : Set _)
    have hcov : ∀ x∈U (i+1) \ U i, ∃ z∈C (i+1), ∃ p : H.Walk x z, p.length ≤ i+1 := by
      intro x hx
      obtain ⟨z, hz, p, hp⟩ := hx.1
      obtain ⟨w, hw, q, hq⟩ := lastFault (E i) (C (i+1)) hz p hp
      exact ⟨w, hw.elim id (fun h => subset_prefixCenters T (Nat.le_succ i) h), q, hq⟩
    have hcub : coverBound (i+1) (C (i+1)).card ≤ shellL i := by
      have hcard := prefixCenters_card T hT (i+1)
      change (C (i+1)).card ≤ 2*(i+2)^2 at hcard
      dsimp [shellL, coverBound]
      apply (le_trans ?_ (Nat.le_add_left _ i))
      gcongr
      omega
    obtain ⟨c, hc⟩ := coverColor H (U (i+1) \ U i) (C (i+1)) (i+1) hcov (fun W hW => by
      obtain ⟨c, hc⟩ := hsmall i W (hW.trans hcub)
      exact ⟨c, fun _ hx _ hy hxy => hc hx hy hxy⟩)
    refine ⟨c, fun x y hx hy hxy => hc x hx y hy (deleteEdges_adj.mpr ⟨hxy, ?_⟩)⟩
    exact fun he => hx.2 (center (endpoints_left he))
  · intro W
    let N := W.card
    obtain ⟨c, hc⟩ := hsmall N W (Nat.le_add_right _ _)
    refine ⟨N, c, fun x y hx hy hxout _ hxy => hc hx hy (deleteEdges_adj.mpr ⟨hxy, ?_⟩)⟩
    exact fun he => hxout (center (endpoints_left he))
end E74
