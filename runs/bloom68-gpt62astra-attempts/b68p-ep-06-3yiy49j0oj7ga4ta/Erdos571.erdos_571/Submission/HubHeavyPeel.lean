import Submission.HubHeavyPin
import Submission.HubHeavyStars

/-! Peeling on the actual last edges. We peel at a slightly higher degree and
remove the fixed vertices afterwards: either side can lose at most `B.card`
neighbors, and neither peeled side can be exhausted by `B`. -/
namespace Hub.Heavy
open Finset SimpleGraph
variable {V : Type}

private theorem filter_cut [DecidableEq V] (S B : Finset V) (p : V → Prop) [DecidablePred p] :
    (S.filter p).card ≤ ((S \ B).filter p).card + B.card := by
  calc
    (S.filter p).card ≤ (S.filter p \ B).card + B.card := card_le_card_sdiff_add_card
    _ = _ := by
      have he : S.filter p \ B = (S \ B).filter p := by ext; simp; tauto
      rw [he]

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

open scoped Classical in
/-- The spare row `x` supports a large original fiber to every column `z` in
`Z`. Its penultimate reachability layer and the column layer have order at
most `Δ^n` each. Only simple host adjacencies are counted in the peel. -/
theorem peel_spare {F : Family V} (hv : Valid F G) (hh : Hered F)
    {n L M T R Δ : ℕ} (hn : 0 < n) (hb : Bounded F (n+1) L)
    (hdeg : ∀ v, G.degree v ≤ Δ) (hbip : G.IsBipartite) (x w : V) (hx : G.Adj w x)
    (Z B : Finset V) (hZ : Z ⊆ reach G n w) (hsize : Δ^n < T*Z.card)
    (hrich : ∀ z ∈ Z, M < (fiber F (n+1) x z).card)
    (hM : (2*T*(R+B.card+1))*L ≤ M) :
    ∃ U ⊆ reach G n x \ B, ∃ W ⊆ Z \ B, U.Nonempty ∧ W.Nonempty ∧ Disjoint U W ∧
      (∀ u ∈ U, R ≤ (W.filter (G.Adj u)).card) ∧
      (∀ z ∈ W, R ≤ (U.filter (G.Adj z)).card) := by
  classical
  let H := R+B.card+1
  let X := reach G n x
  have hZdeg (z : V) (hz : z ∈ Z) : 2*T*H ≤ (X.bipartiteBelow G.Adj z).card := by
    exact (Nat.lt_of_mul_lt_mul_right ((hM.trans_lt (hrich z hz)).trans_le
      (last_neighbors G hv hh hn hb x z))).le
  have ho := Nat.add_le_add (card_reach G hdeg n x) ((card_le_card hZ).trans (card_reach G hdeg n w))
  have budget : H*(X.card+Z.card) < ∑ u ∈ X, (Z.bipartiteAbove G.Adj u).card := calc
    _ ≤ H*(Δ^n+Δ^n) := Nat.mul_le_mul_left H ho
    _ = (2*H)*Δ^n := by ring
    _ < (2*H)*(T*Z.card) := Nat.mul_lt_mul_of_pos_left hsize (by dsimp [H]; positivity)
    _ = Z.card*(2*T*H) := by ring
    _ ≤ ∑ z ∈ Z, (X.bipartiteBelow G.Adj z).card := Z.card_nsmul_le_sum _ _ hZdeg
    _ = _ := (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj).symm
  obtain ⟨U,hU,W,hW,hU₀,hW₀,du,dz⟩ := last_edge_peel G.Adj H X Z budget
  have hNon (S : Finset V) (hS : H ≤ S.card) : (S \ B).Nonempty := by
    apply card_pos.mp
    have cut := card_le_card_sdiff_add_card (s := S) (t := B)
    dsimp [H] at hS
    omega
  obtain ⟨u,hu⟩ := hU₀
  obtain ⟨z,hz⟩ := hW₀
  obtain ⟨c⟩ := hbip
  have hd : Disjoint X (reach G n w) := disjoint_reach G c n (c.valid hx.symm)
  refine ⟨U \ B,sdiff_subset_sdiff_left B hU,W \ B,sdiff_subset_sdiff_left B hW,
    hNon U ((dz z hz).trans (card_filter_le ..)),hNon W ((du u hu).trans (card_filter_le ..)),
    hd.mono (sdiff_subset.trans hU) (sdiff_subset.trans (hW.trans hZ)),?_,?_⟩
  · intro a ha
    have h := du a (sdiff_subset ha)
    change R+B.card+1 ≤ (W.filter (G.Adj a)).card at h
    have := filter_cut W B (G.Adj a)
    omega
  · intro a ha
    have h := dz a (sdiff_subset ha)
    change R+B.card+1 ≤ (U.filter (fun v => G.Adj v a)).card at h
    rw [filter_congr (fun v _ => G.adj_comm v a)] at h
    have := filter_cut U B (G.Adj a)
    omega

end Hub.Heavy
