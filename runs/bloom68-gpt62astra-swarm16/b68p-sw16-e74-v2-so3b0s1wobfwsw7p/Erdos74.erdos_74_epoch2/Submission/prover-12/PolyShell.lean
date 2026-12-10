import Submission.SparseData
import Submission.CoverPoly
import Submission.Layers
import Submission.GlobalHit

/-! # Sparse short-obstruction transversals imply four-colorability

At scale `i`, let `U i` be the radius-`i` neighborhood of all endpoints seen
through scale `i`. It contains the neighbors of the previous region. Each
shell misses the preceding exceptional pairs, and after their deletion it
still lies close to finitely many centers. The local bipartitions in the
deleted graph therefore give a bipartition of the entire shell.
-/
namespace E74
open SimpleGraph
variable {V : Type*}

def shellSize (i : ℕ) := i + coverPolyBound (i+1) (2*(i+2)^2)

theorem colorable_of_sparse_scales (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ W : Finset V,
      W.card ≤ shellSize i → ∃ c : V → Bool, ∀ ⦃x y⦄, x ∈ W → y ∈ W →
        (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y) : G.Colorable 4 := by
  classical
  choose E ecard ecol using h
  let T (i : ℕ) := prefixCenters (fun j => endpoints (E j)) i
  have Tdef {i : ℕ} {x : V} : x ∈ T i ↔ ∃ j ≤ i, x ∈ endpoints (E j) := mem_prefixCenters_iff _
  have Tle {i j : ℕ} (hij : i ≤ j) : T i ⊆ T j := by
    intro x hx; obtain ⟨k,hk,hx⟩ := Tdef.mp hx; exact Tdef.mpr ⟨k,hk.trans hij,hx⟩
  have Tcard (i : ℕ) : (T i).card ≤ 2*(i+1)^2 := by
    apply prefixCenters_card
    intro j
    exact (card_endpoints_le _).trans (Nat.mul_le_mul_left 2 (ecard j))
  let U (i : ℕ) : Set V := {x | ∃ t ∈ T i, ∃ p : G.Walk x t, p.length ≤ i}
  have epmem {i : ℕ} {x : V} (hx : x ∈ endpoints (E i)) : x ∈ U i :=
    ⟨x, Tdef.mpr ⟨i, le_rfl,hx⟩, Walk.nil, Nat.zero_le i⟩
  have goodedge {i : ℕ} {x y : V} (hx : x ∉ U i) (adj : G.Adj x y) :
      (G.deleteEdges (E i : Set _)).Adj x y :=
    deleteEdges_adj.mpr ⟨adj, fun hxy => hx (epmem (endpoints_left hxy))⟩
  apply layers_colorable U
  · intro i x y hx hxy
    rcases hx with ⟨w,hw,p,hp⟩
    exact ⟨w,Tle (Nat.le_succ i) hw,.cons hxy.symm p, Nat.succ_le_succ hp⟩
  · have he : E 0 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (ecard 0))
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨w,hw,_⟩
    obtain ⟨j,hj,hz⟩ := Tdef.mp hw
    have : j = 0 := by omega
    simpa [this,he] using hz
  · intro i
    let H := G.deleteEdges (E i : Set _)
    have hcov : ∀ x ∈ U (i+1), ∃ z ∈ T (i+1), ∃ p : H.Walk x z, p.length ≤ i+1 := by
      rintro x ⟨t,ht,p,hp⟩
      obtain ⟨z,hz,q,hq⟩ := fault_prefix (E i) p
      rcases hz with rfl | hz
      · exact ⟨_,ht,q,hq.trans hp⟩
      · exact ⟨z,Tdef.mpr ⟨i,Nat.le_succ i,hz⟩,q,hq.trans hp⟩
    have hn : coverPolyBound (i+1) (T (i+1)).card ≤ shellSize i := by
      have ht := Tcard (i+1)
      calc
        _ ≤ coverPolyBound (i+1) (2*(i+2)^2) := by unfold coverPolyBound; gcongr
        _ ≤ _ := Nat.le_add_left _ _
    obtain ⟨c,hc⟩ := coverColorPoly H (U (i+1)) (T (i+1)) (i+1) hcov (by
      intro W hW; obtain ⟨c,hc⟩ := ecol i W (hW.trans hn)
      exact ⟨c, fun _ hx _ hy hxy => hc hx hy hxy⟩)
    exact ⟨c,fun x y hx hy hxy => hc _ hx.1 _ hy.1 (goodedge hx.2 hxy)⟩
  · intro W
    obtain ⟨c,hc⟩ := ecol W.card W (Nat.le_add_right ..)
    exact ⟨W.card,c,fun _ _ hx hy hnx _ hxy => hc hx hy (goodedge hnx hxy)⟩
end E74
