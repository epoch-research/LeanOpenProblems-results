import Submission.Cover
import Submission.P9ShellColor
import Submission.P15Fault
import Submission.Layers

/-! # From uniform sparse edge deletions at each scale to four colors

The regions are radius-`i` neighborhoods (in the entire graph) about the endpoints of all
edge sets up through index `i`. The shell between consecutive regions avoids its own fault
set and remains covered by bounded-radius balls after its deletion: follow any original
walk to a center and stop just before the first fault, at another center.
-/
open SimpleGraph
namespace E74

def shellL (i : ℕ) : ℕ := i + coverBound (i+1) (2*(i+2)^2)

theorem colorable_of_sparse_scales {V : Type*} (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ W : Finset V,
      W.card ≤ shellL i → ∃ c : V → Bool,
      ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y) :
    G.Colorable 4 := by
  classical
  choose E hE hs using h
  let T i := endpoints (E i)
  let P i := prefixCenters T i
  have hT (i) : (T i).card ≤ 2*i := (card_endpoints_le _).trans (by gcongr; exact hE i)
  have hP (i) : (P i).card ≤ 2*(i+1)^2 := prefixCenters_card T hT i
  have hsub (i j : ℕ) (hij : i ≤ j) : P i ⊆ P j := by
    intro v hv
    obtain ⟨k, hk, hv⟩ := (mem_prefixCenters_iff T).mp hv
    exact (mem_prefixCenters_iff T).mpr ⟨k, hk.trans hij, hv⟩
  have hin (i j : ℕ) (hij : i ≤ j) : T i ⊆ P j :=
    fun _ hv => (mem_prefixCenters_iff T).mpr ⟨_, hij, hv⟩
  let U (i : ℕ) : Set V := {x | ∃ z ∈ P i, ∃ p : G.Walk x z, p.length ≤ i}
  have hU (i) : ↑(T i) ⊆ U i := fun x hx => ⟨x, hin i i le_rfl hx, .nil, Nat.zero_le _⟩
  have hmono : Monotone U := by
    rintro i j hij x ⟨z,hz,p,hp⟩
    exact ⟨z, hsub i j hij hz, p, hp.trans hij⟩
  apply layers_colorable U hmono
  · rintro i x y ⟨z,hz,p,hp⟩ hxy
    exact ⟨z, hsub i (i+1) (Nat.le_succ _) hz, p.cons hxy.symm, Nat.succ_le_succ hp⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨z,hz,-⟩
    obtain ⟨j,hj,hz⟩ := (mem_prefixCenters_iff T).mp hz
    have hj' : j = 0 := by omega
    subst j
    have ht0 : T 0 = ∅ := Finset.card_eq_zero.mp (by have := hT 0; omega)
    simpa [ht0] using hz
  · intro i
    let H := G.deleteEdges (E i : Set _)
    let A := U (i+1) \ U i
    have hcov : ∀ x ∈ A, ∃ z ∈ P (i+1), ∃ p : H.Walk x z, p.length ≤ i+1 := by
      intro x hx
      obtain ⟨z,hz,p,hp⟩ := hx.1
      obtain ⟨w,hw,q,hq⟩ := lastFault (E i) (P (i+1)) hz p hp
      exact ⟨w, hw.elim id (fun he => hin i (i+1) (Nat.le_succ _) he), q, hq⟩
    obtain ⟨c,hc⟩ := coverColor H A (P (i+1)) (i+1) hcov (by
      intro W hw
      have hlen : W.card ≤ shellL i := by
        apply hw.trans
        apply le_add_of_le_right
        unfold coverBound
        gcongr <;> first | decide | exact hP (i+1)
      obtain ⟨c,hc⟩ := hs i W hlen
      exact ⟨c, fun _ hx _ hy ha => hc hx hy ha⟩)
    refine ⟨c, fun x y hx hy hxy => hc x hx y hy (deleteEdges_adj.mpr ⟨hxy, ?_⟩)⟩
    intro hmem
    exact hx.2 (hU i (endpoints_left hmem))
  · intro W
    let i := W.card
    obtain ⟨c,hc⟩ := hs i W (Nat.le_add_right _ _)
    refine ⟨i,c,fun x y hx hy hnx _ hxy => hc hx hy (deleteEdges_adj.mpr ⟨hxy, ?_⟩)⟩
    intro hmem
    exact hnx (hU i (endpoints_left hmem))

end E74
