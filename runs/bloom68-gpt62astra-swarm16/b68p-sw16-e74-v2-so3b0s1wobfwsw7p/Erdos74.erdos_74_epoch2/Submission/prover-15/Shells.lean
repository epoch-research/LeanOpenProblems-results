import Submission.Cover
import Submission.P9ShellColor
import Submission.Layers
import Submission.P15Fault

/-! # Alternating sparse defect shells -/
namespace E74
open SimpleGraph

/-- The locality required of the deletion at stage `i`. -/
def shellL (i : ℕ) : ℕ := i + coverBound (i+1) (2*(i+2)^2)

/-- If one can choose small global deletion sets at successively larger local
scales, two bits suffice for a proper coloring. -/
theorem colorable_of_sparse_scales {V : Type*} (G : SimpleGraph V)
    (h : ∀ i : ℕ, ∃ E : Finset (Sym2 V), E.card ≤ i ∧ ∀ W : Finset V, W.card ≤ shellL i →
      ∃ c : V → Bool, ∀ ⦃x y : V⦄, x∈W → y∈W → (G.deleteEdges (E:Set _)).Adj x y → c x ≠ c y) :
    G.Colorable 4 := by
  classical
  choose E hE hc using h
  let T (i : ℕ) := endpoints (E i)
  let B := prefixCenters T
  let U (i : ℕ) : Set V := {v | ∃ t ∈ B i, ∃ p : G.Walk v t, p.length ≤ i}
  have hB {i : ℕ} {v : V} (hv : v ∈ B i) : v ∈ U i := ⟨v, hv, .nil, Nat.zero_le _⟩
  have hT {i : ℕ} {v : V} (hv : v ∈ T i) : v ∈ U i := hB (subset_prefixCenters T le_rfl hv)
  have hcard (i : ℕ) : (T i).card ≤ 2*i :=
    (card_endpoints_le _).trans (Nat.mul_le_mul_left _ (hE i))
  have hUmono : Monotone U := by
    rintro i j hij x ⟨t, ht, p, hp⟩
    exact ⟨t, prefixCenters_mono T hij ht, p, hp.trans hij⟩
  have hnext {i : ℕ} {x y : V} (hx : x ∈ U i) (ha : G.Adj x y) : y ∈ U (i+1) := by
    obtain ⟨t, ht, p, hp⟩ := hx
    exact ⟨t, prefixCenters_mono T i.le_succ ht, .cons ha.symm p, Nat.succ_le_succ hp⟩
  apply layers_colorable U hUmono hnext
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨y, hy, p, hp⟩
    obtain ⟨j, hj, hy⟩ := (mem_prefixCenters_iff T).mp hy
    have hz : (T j).card = 0 := by have := hcard j; omega
    simp [Finset.card_eq_zero.mp hz] at hy
  · intro i
    let H := G.deleteEdges ((E i) : Set _)
    have hcov : ∀ x ∈ U (i+1), ∃ y ∈ B (i+1), ∃ p : H.Walk x y, p.length ≤ i+1 := by
      rintro x ⟨t, ht, p, hp⟩
      obtain ⟨z, hz, q, hq⟩ := lastFault (E i) _ ht p hp
      exact ⟨z, hz.elim id (fun he => subset_prefixCenters T i.le_succ he), q, hq⟩
    have hbound : coverBound (i+1) (B (i+1)).card ≤ shellL i := by
      unfold shellL
      apply le_trans _ (Nat.le_add_left ..)
      simp only [coverBound]
      have hm : (B (i+1)).card ≤ 2*(i+2)^2 := prefixCenters_card T hcard _
      gcongr <;> norm_num
    obtain ⟨c, hcol⟩ := coverColor H (U (i+1)) (B (i+1)) (i+1) hcov (by
      intro W hW
      obtain ⟨c, hc⟩ := hc i W (hW.trans hbound)
      exact ⟨c, fun x hx y hy h => hc hx hy h⟩)
    refine ⟨c, fun {x y} hx hy hxy => hcol x hx.1 y hy.1 (deleteEdges_adj.mpr ⟨hxy, ?_⟩)⟩
    exact fun he => hx.2 (hT (i := i) (endpoints_left he))
  · intro W
    have hw : W.card ≤ shellL W.card := Nat.le_add_right ..
    obtain ⟨c, hcol⟩ := hc W.card W hw
    exact ⟨W.card, c, fun x y hx hy hxo _ hxy => hcol hx hy (deleteEdges_adj.mpr
      ⟨hxy, fun he => hxo (hT (i := W.card) (endpoints_left he))⟩)⟩

end E74
