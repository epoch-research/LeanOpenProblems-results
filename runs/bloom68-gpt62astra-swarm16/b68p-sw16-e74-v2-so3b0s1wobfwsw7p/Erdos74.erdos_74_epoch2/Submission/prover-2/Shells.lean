import Submission.Cover
import Submission.Prefix
import Submission.ShellColor
import Submission.P15Fault

/-! # From simultaneous fault sets at each size scale to four colors -/
open SimpleGraph
namespace E74

/-- Required size of the local two-color tests at scale `i`. -/
def shellL (i : ℕ) := i + coverBound (i+1) (2*(i+2)^2)

/-- Accumulate the endpoints of the exceptional edges through stage `i`. The
radius `i` neighborhood of this cumulative set is padded by the next one.
The intervening shell misses the stage `i` faults but is covered by the
stage `i+1` balls even in the graph with the stage `i` faults removed. -/
theorem colorable_of_sparse_scales {V : Type*} (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ W : Finset V, W.card ≤ shellL i →
      ∃ c : V → Bool, ∀ ⦃x y⦄, x ∈ W → y ∈ W → (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y) :
    G.Colorable 4 := by
  classical
  choose E hE hcol using h
  let T i := endpoints (E i)
  have hT i : (T i).card ≤ 2*i := (card_endpoints_le _).trans (Nat.mul_le_mul_left _ (hE i))
  let C := prefixCenters T
  have hC i : (C i).card ≤ 2*(i+1)^2 := prefixCenters_card T hT i
  have hmono : Monotone C := prefixCenters_mono T
  have hTC {j i : ℕ} (hji : j ≤ i) : T j ⊆ C i := subset_prefixCenters T hji
  let U (i : ℕ) : Set V := {v | ∃ z ∈ C i, ∃ p : G.Walk v z, p.length ≤ i}
  have hTU {i : ℕ} {x : V} (hx : x ∈ T i) : x ∈ U i := ⟨x, hTC le_rfl hx, .nil, Nat.zero_le _⟩
  apply layers_colorable U
  · intro i j hij x hx
    obtain ⟨z,hz,p,hp⟩ := hx
    exact ⟨z, hmono hij hz, p, hp.trans hij⟩
  · intro i x y hx hxy
    obtain ⟨z,hz,p,hp⟩ := hx
    exact ⟨z, hmono i.le_succ hz, .cons hxy.symm p, Nat.succ_le_succ hp⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨z,hz,-⟩
    obtain ⟨j, hj, hz⟩ := (mem_prefixCenters_iff T).mp hz
    have hj0 : j = 0 := by omega
    subst j
    have ht0 : T 0 = ∅ := Finset.card_eq_zero.mp (by simpa using hT 0)
    simpa [ht0] using hz
  · intro i
    let H := G.deleteEdges (E i : Set _)
    have hcov : ∀ x ∈ U (i+1), ∃ z ∈ C (i+1), ∃ q : H.Walk x z, q.length ≤ i+1 := by
      rintro x ⟨z,hz,p,hp⟩
      obtain ⟨w, hw, q, hq⟩ := lastFault (E i) (C (i+1)) hz p hp
      exact ⟨w, hw.elim id (fun hw ↦ hTC i.le_succ hw), q, hq⟩
    obtain ⟨c,hc⟩ := coverColor H (U (i+1)) (C (i+1)) (i+1) hcov (by
      intro W hw
      have hw' : coverBound (i+1) (C (i+1)).card ≤ shellL i := by
        apply le_trans _ (Nat.le_add_left _ i)
        unfold coverBound
        gcongr <;> first | exact hC (i+1) | decide
      obtain ⟨c,hc⟩ := hcol i W (hw.trans hw')
      exact ⟨c, fun _ hx _ hy hxy => hc hx hy hxy⟩)
    refine ⟨c, fun x y hx hy hxy ↦ hc x hx.1 y hy.1 ?_⟩
    apply deleteEdges_adj.mpr
    exact ⟨hxy, fun he ↦ hx.2 (hTU (endpoints_left he))⟩
  · intro W
    let i := W.card
    obtain ⟨c,hc⟩ := hcol i W (Nat.le_add_right ..)
    exact ⟨i, c, fun _ _ hx hy hx' _ hxy => hc hx hy <| deleteEdges_adj.mpr ⟨hxy, fun he ↦ hx' (hTU (endpoints_left he))⟩⟩

end E74
