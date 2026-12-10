import Submission.Layers
import Submission.Cover
import Submission.P9ShellColor
import Submission.P15Fault

/-! # Separate bipartite shells from sparse globally chosen edge sets

Consider the increasing radius-`i` neighborhoods of the endpoints of the exceptional edges from
stages `0,...,i`.  The shell added at step `i+1` avoids the exceptional edges at step `i`. Even in
the graph with those edges deleted it still has a cover by a bounded number of balls: just stop a
walk to a center immediately before its first deleted edge. A fixed test on finite vertex sets
can therefore certify bipartiteness of the whole shell. -/

open SimpleGraph
namespace E74

/-- Test range in vertices after deletion of at most `i` exceptional edges. -/
def shellL (i : ℕ) := i + coverBound (i+1) (2*(i+2)^2)

theorem colorable_of_sparse_scales {V : Type*} (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ W : Finset V, W.card ≤ shellL i →
      ∃ c : V → Bool, ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y) :
    G.Colorable 4 := by
  classical
  choose E hE hcolor using h
  let T (i : ℕ) := endpoints (E i)
  let B := prefixCenters T
  have hT (i : ℕ) : (T i).card ≤ 2*i := (card_endpoints_le _).trans (Nat.mul_le_mul_left _ (hE i))
  have hB (i : ℕ) : (B i).card ≤ 2*(i+1)^2 := prefixCenters_card _ hT _
  have Tsub {i j : ℕ} (hij : i ≤ j) : T i ⊆ B j := subset_prefixCenters T hij
  have Bmono : Monotone B := prefixCenters_mono _
  let U (i : ℕ) : Set V := {v | ∃ z ∈ B i, ∃ p : G.Walk v z, p.length ≤ i}
  have hcenter {i x} (ht : x ∈ T i) : x ∈ U i := ⟨x, Tsub le_rfl ht, .nil, Nat.zero_le _⟩
  have Umono : Monotone U := by
    intro i j hij x hx
    obtain ⟨z, hz, p, hlen⟩ := hx
    exact ⟨z, Bmono hij hz, p, hlen.trans hij⟩
  apply layers_colorable U Umono
  · rintro i x y ⟨z,hz,p,hlen⟩ ha
    exact ⟨z, Bmono (Nat.le_succ i) hz, .cons ha.symm p, Nat.succ_le_succ hlen⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨z,hz,p,hp⟩
    obtain ⟨j, hj, hTj⟩ := (mem_prefixCenters_iff T).mp hz
    have ha := hT j
    have hb : 0 < (T j).card := Finset.card_pos.mpr ⟨z,hTj⟩
    omega
  · intro i
    let A := U (i+1) \ U i
    let H := G.deleteEdges (E i : Set _)
    have hcov (x : V) (hx : x ∈ A) : ∃ z ∈ B (i+1), ∃ p : H.Walk x z, p.length ≤ i+1 := by
      obtain ⟨y,hy,p,hp⟩ := hx.1
      obtain ⟨z, hz, q, hq⟩ := lastFault (E i) (B (i+1)) hy p hp
      exact ⟨z, hz.elim id (fun hm => Tsub (Nat.le_succ i) hm), q, hq⟩
    have hL : coverBound (i+1) (B (i+1)).card ≤ shellL i := by
      have ht := hB (i+1)
      unfold coverBound shellL
      exact le_add_self.trans' (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht))
    obtain ⟨c,hc⟩ := coverColor H A (B (i+1)) (i+1) hcov fun W hw => by
      obtain ⟨c,hc⟩ := hcolor i W (hw.trans hL)
      exact ⟨c, fun _ hx _ hy ha => hc hx hy ha⟩
    refine ⟨c, fun x y hx hy ha => hc x hx y hy (deleteEdges_adj.mpr ⟨ha, ?_⟩)⟩
    intro hxy
    exact hx.2 (hcenter (endpoints_left hxy))
  · intro W
    obtain ⟨c,hc⟩ := hcolor W.card W (Nat.le_add_right _ _)
    refine ⟨W.card,c,fun x y hx hy hout _ ha => hc hx hy (deleteEdges_adj.mpr ⟨ha, ?_⟩)⟩
    exact fun he => hout (hcenter (endpoints_left he))

end E74
