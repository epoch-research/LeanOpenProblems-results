import Submission.PosaCore
import Submission.PosaWeighted
import Submission.Scale
import Submission.PackCost
import Submission.PackRestrict
import Submission.Retire

/-!
# Combining neighborhood absorption with light endpoint sets

Heavy cycles pay out of the degree potential. In the other steps, a single
bipartite graph accounts for all remaining edges incident to the retired set.
The number of active vertices pays for these steps, since a vertex is retired
at most once.
-/

namespace Erdos184Aux
open SimpleGraph
universe u

/-- The linear bound restricted to bipartite inputs. -/
def BipBound (b : ℕ) : Prop := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
  G.IsBipartite → HasPack G (b * Fintype.card V)

open scoped Classical in
/-- The local absorption statement. All edges internal to the selected set
are consumed by a disjoint family; no obligation is placed on edges off the set. -/
def LocalBound (q₀ a c : ℕ) : Prop := ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S U : Finset V) (q : ℕ), q₀ ≤ q → S ⊆ U →
    (∀ v ∈ S, ∀ u, G.Adj v u → u ∈ U) → q ^ 100 ≤ U.card → U.card ≤ q ^ 101 →
    U.card ≤ 6 * (S.filter fun x ↦ q ^ 99 ≤ G.degree x).card →
    ∃ (A : Finset V) (D : Finset G.Subgraph), A ⊆ S ∧ U.card ≤ a * A.card ∧
      (∀ H ∈ D, GoodPiece H) ∧ Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet) ∧
      (∀ e ∈ G.edgeSet, e ∈ A.sym2 → ∃ H ∈ D, e ∈ H.edgeSet) ∧ D.card ≤ c * U.card

variable {V : Type u} [Fintype V]

/-- Accounting relation for an edge-decreasing step. -/
private def Charged (K : ℕ) (G H : SimpleGraph V) : Prop := H < G ∧
  (packNum G : ℝ) + potential H + K * (alive H : ℝ) ≤ packNum H + potential G + K * (alive G : ℝ)

private theorem charge_heavy {G : SimpleGraph V} [DecidableEq V] (K : ℕ)
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) (hw : 1 ≤ ∑ x ∈ p.support.toFinset, degWeight G x) :
    ∃ H, Charged K G H := by
  classical
  let H := G.deleteEdges {e | e ∈ p.edges}
  have hHG : H ≤ G := G.deleteEdges_le _
  have hl : 1 ≤ potential G - potential H := hw.trans (cycle_weight_le_potential_sub_deleteEdges p hp)
  have hs : H < G := lt_of_le_of_ne hHG (fun he => by rw [he] at hl; linarith)
  have hn : (packNum G : ℝ) ≤ 1 + (packNum H : ℝ) := by exact_mod_cast packNum_delete_cycle p hp
  have ha : (K : ℝ) * alive H ≤ (K : ℝ) * alive G := by
    exact_mod_cast Nat.mul_le_mul_left K (alive_mono hHG)
  exact ⟨H, hs, by linarith⟩

private theorem charge_retirement {H G : SimpleGraph V} (K k : ℕ) (hHG : H ≤ G)
    (A : Finset V) (hA : A.Nonempty) (hact : ∀ x ∈ A, ∃ y, G.Adj x y)
    (hpack : packNum G ≤ k + packNum H) (hcost : k + packNum (touching H A) ≤ K * A.card) :
    ∃ R, Charged K G R := by
  classical
  let R := H \ touching H A
  have hRG : R ≤ G := sdiff_le.trans hHG
  have hal : alive R + A.card ≤ alive G := alive_retire hHG A hact
  have hlt : R < G := lt_of_le_of_ne hRG (ne_of_apply_ne alive
    ((Nat.lt_add_of_pos_right (Finset.card_pos.mpr hA)).trans_le hal).ne)
  have hpart : packNum H ≤ packNum (touching H A) + packNum R :=
    packNum_sdiff H _ (touching_le H A)
  have hm := Nat.mul_le_mul_left K hal
  rw [Nat.mul_add] at hm
  have hcharge : packNum G + K * alive R ≤ packNum R + K * alive G := by omega
  have hreal : (packNum G : ℝ) + (K : ℝ) * alive R ≤ packNum R + (K : ℝ) * alive G := by
    exact_mod_cast hcharge
  have := potential_mono hRG
  exact ⟨R, hlt, by linarith⟩

private theorem uniform_steps {b q₀ a c : ℕ} (hb : BipBound.{u} b) (hloc : LocalBound.{u} q₀ a c) :
    ∃ K : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G ≠ ⊥ → ∃ H, Charged K G H := by
  classical
  obtain ⟨M, hM⟩ := exists_scaled_terminal_bound.{u} q₀
  let K := max (M ^ 2) ((c + b) * a)
  use K
  intro V _ _ G hG
  rcases posa_weighted G (posa_ends G) hG (degWeight G) (degWeight_nonneg G) (degWeight_le_one G)
    with ⟨v, p, hp, hw⟩ | ⟨S, U, hSn, hSU, hN, hsize, hsum, hactive⟩
  · exact charge_heavy K p hp hw
  by_cases hM' : M ≤ U.card
  · obtain ⟨q, hq, hlo, hhi, hh⟩ := hM G S U hSU hsize hsum hM'
    obtain ⟨A, D, hAS, hlarge, hg, hd, hcover, hcount⟩ :=
      hloc G S U q hq hSU hN hlo hhi hh
    let E := ⋃ P ∈ D, P.edgeSet
    let H := G.deleteEdges E
    have hHG : H ≤ G := G.deleteEdges_le _
    have hno : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨P, hP, he⟩ := hcover s(x,y) (hHG hxy) (Finset.mk_mem_sym2_iff.mpr ⟨hx,hy⟩)
      exact (deleteEdges_adj.mp hxy).2 (Set.mem_iUnion₂_of_mem hP he)
    have hsup := touching_support_subset H A U (hAS.trans hSU)
      (fun v hv y h => hN v (hAS hv) y (hHG h))
    have hbc : packNum (touching H A) ≤ b * U.card :=
      packNum_le_of_hasPack (hasPack_bip_on_of_bip _ U hsup (touching_isBipartite H A hno) hb)
    have hUn : 0 < U.card := Finset.card_pos.mpr (hSn.mono hSU)
    have hAn : A.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hUn.trans_le hlarge))
    apply charge_retirement K D.card hHG A hAn (fun x hx => hactive x (hAS hx))
      (packNum_delete_family G D hg hd)
    calc
      D.card + packNum (touching H A) ≤ c * U.card + b * U.card := Nat.add_le_add hcount hbc
      _ = (c + b) * U.card := (Nat.add_mul ..).symm
      _ ≤ (c+b) * (a*A.card) := Nat.mul_le_mul_left _ hlarge
      _ = ((c+b)*a)*A.card := (Nat.mul_assoc ..).symm
      _ ≤ K*A.card := Nat.mul_le_mul_right _ (le_max_right ..)
  · have hsup := touching_support_subset G S U hSU hN
    have hcost := (packNum_le_edges _).trans (edgeFinset_card_le_sq_of_support _ U hsup)
    have hm : U.card ^ 2 ≤ K := (Nat.pow_le_pow_left (by omega : U.card ≤ M) 2).trans (le_max_left ..)
    apply charge_retirement K 0 le_rfl S hSn hactive (by simp)
    simpa using (hcost.trans hm).trans (Nat.le_mul_of_pos_right K (Finset.card_pos.mpr hSn))

private theorem charge_induct (K : ℕ) [DecidableEq V]
    (step : ∀ G : SimpleGraph V, G ≠ ⊥ → ∃ H, Charged K G H) (G : SimpleGraph V) :
    (packNum G : ℝ) ≤ potential G + K * (alive G : ℝ) := by
  classical
  induction h : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hbot : G = ⊥
    · subst G
      have hz : packNum (⊥ : SimpleGraph V) ≤ 0 := by
        simpa only [edgeFinset_card, Set.fintypeCard_eq_ncard, edgeSet_bot, Set.ncard_empty] using
          packNum_le_edges (⊥ : SimpleGraph V)
      rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero]
      exact add_nonneg (potential_nonneg _) (by positivity)
    · obtain ⟨H, hHG, hc⟩ := step G hbot
      have hlt := Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono hHG)
      have hH := ih H.edgeFinset.card (by simpa [← h] using hlt) H rfl
      linarith

/-- Linear packing bound on all finite graphs from the two local ingredients. -/
theorem linear_bound {b q₀ a c : ℕ} (hb : BipBound.{u} b) (hloc : LocalBound.{u} q₀ a c) :
    ∃ C : ℝ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (packNum G : ℝ) ≤ C * Fintype.card V := by
  obtain ⟨K, hK⟩ := uniform_steps hb hloc
  use potentialConst + (K : ℝ)
  intro V _ _ G
  have hp := potential_le_const_mul_card G
  have ha : (K : ℝ) * alive G ≤ (K : ℝ) * Fintype.card V := by
    exact_mod_cast Nat.mul_le_mul_left K (alive_le_card G)
  have hi := charge_induct K hK G
  linarith

open Filter in
/-- Asymptotic formulation of `linear_bound`. -/
theorem packing_bigO {b q₀ a c : ℕ} (hb : BipBound.{u} b) (hloc : LocalBound.{u} q₀ a c) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, GoodPiece H) ∧ IsDecomposition G D ∧
      (D.card : ℝ) ≤ f (Fintype.card V) := by
  obtain ⟨C, hC⟩ := linear_bound hb hloc
  refine ⟨fun n ↦ C * n, Asymptotics.isBigO_const_mul_self C _ _, ?_⟩
  intro V _ _ G
  obtain ⟨D, hg, hd, hc⟩ := packNum_spec G
  exact ⟨D, hg, hd, (by exact_mod_cast hc : (D.card : ℝ) ≤ packNum G).trans (hC G)⟩

end Erdos184Aux
