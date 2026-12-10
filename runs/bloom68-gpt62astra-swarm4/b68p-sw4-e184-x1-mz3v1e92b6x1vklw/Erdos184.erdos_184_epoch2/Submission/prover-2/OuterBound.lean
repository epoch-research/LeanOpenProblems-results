import Submission.ScaleSpec
import Submission.KCore
import Submission.PosaLocal
import Submission.PeelGlue
import Submission.ScaleWeight
import Submission.WeightedBudget

/-!
# The outer induction for the linear cycle-and-edge bound

At a light cycle given by Pósa localization, the actual degrees on its retired side are
still large inside the local graph. A core of this graph has large minimum degree and
retains enough eligible vertices for the minority operation. Only the selected minority
is permanently retired. It is essential that the recursive graph has lost any donor edges
already used in the operation. Heavy cycles instead spend the bounded degree potential.
-/

namespace Erdos184.Retirement

open SimpleGraph Finset Packing WeightedBudget
open scoped Classical
universe u

noncomputable abbrev partsCost : GraphCost.{u} := fun {_} [_] G ↦ (P G : ℝ)

private theorem large_peel (minor : MinorityAtScale.{u}) (hb : BipartitePBound.{u} 2)
    {V : Type u} [Fintype V] (G : SimpleGraph V) (S T : Finset V)
    (hnS : S.Nonempty) (hST : S ⊆ T) (hsmall : T.card ≤ 3*S.card)
    (hN : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ T) (L : ℕ)
    (hL : 10000 ≤ L) (hLt : 6 * L^10000 ≤ T.card) (htL : T.card ≤ L^10001)
    (hlow : 12 * (S.filter fun x ↦ G.degree x ≤ 24 * L^9999).card ≤ T.card) :
    CheapPeel (@partsCost) 3840 G := by
  let J := G.induce (T : Set V)
  let B := KCore.eligible S T
  have nT : Fintype.card (T : Set V) = T.card := Fintype.card_coe _
  have hB : B.card = S.card := by
    rw [KCore.eligible_card S T, inter_eq_left.mpr hST]
  have deg_on_B (x : (T : Set V)) (hx : x ∈ B) : J.degree x = G.degree x := by
    have hh : G.neighborSet (x : V) ⊆ (T : Set V) := fun y hy ↦ hN x (KCore.mem_eligible.mp hx) y hy
    simpa only [J, ← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
      degree_induce_of_neighborSet_subset (G := G) (v := x) hh
  have lB : (B.filter fun x ↦ J.degree x ≤ 24 * L^9999).card ≤
      (S.filter fun x ↦ G.degree x ≤ 24 * L^9999).card := by
    apply card_le_card_of_injOn Subtype.val _ (Subtype.val_injective.injOn)
    intro x hx
    obtain ⟨hB, hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨KCore.mem_eligible.mp hB, deg_on_B x hB ▸ hd⟩
  obtain ⟨U, hmany, hdeg⟩ := KCore.exists_core J (L^9999) B
    (pow_pos (by omega) _) (by rw [hB, nT]; exact hsmall)
    (by rw [nT]; exact (Nat.mul_le_mul_left _ lB).trans hlow)
  let W := (U : Set (T : Set V))
  let X := KCore.eligible B U
  have hX : X.card = (B ∩ U).card := KCore.eligible_card ..
  have hUT : Fintype.card W ≤ T.card := by rw [← nT]; exact Fintype.card_subtype_le _
  have hTU : T.card ≤ 6*X.card := by rwa [hX, ← nT]
  have hXU : X.card ≤ Fintype.card W := X.card_le_univ
  have hdeg' : ∀ v, L^9999 ≤ (J.induce W).degree v := hdeg
  obtain ⟨A, Q, hAX, hXA, hQ, hcov, hcost⟩ := minor (J.induce W) L X hL
    (by omega) (hUT.trans htL) hdeg' (hUT.trans hTU)
  let e : W ↪ V := ⟨fun w ↦ w.val.val, Subtype.val_injective.comp Subtype.val_injective⟩
  have he (w) : e w ∈ T := w.val.property
  have hAN (w) (hw : w ∈ A) : e w ∈ S := KCore.mem_eligible.mp (KCore.mem_eligible.mp (hAX hw))
  obtain ⟨H, hH, hpart⟩ := exists_peel_of_local_cover hb G T e he A Q hQ hcov
    (fun w hw ↦ hN _ (hAN w hw))
  have hAt : T.card ≤ 384*A.card := by omega
  have hTpos := card_pos.mpr (hnS.mono hST)
  refine ⟨A.map e, H, (card_pos.mp (show 0 < A.card by omega)).map, hH, ?_⟩
  change (P G : ℝ) ≤ 3840 * ((A.map e).card : ℝ) + _
  rw [Finset.card_map]
  have hqt : P Q ≤ 8*T.card := hcost.trans (Nat.mul_le_mul_left _ hUT)
  have xa : (T.card : ℝ) ≤ 384*(A.card : ℝ) := by exact_mod_cast hAt
  have xq : (P Q : ℝ) ≤ 8*(T.card : ℝ) := by exact_mod_cast hqt
  linarith

/-- The two local constructive inputs imply the full linear bound. -/
theorem linearPBound_of_minority (minor : MinorityAtScale.{u}) (hb : BipartitePBound.{u} 2) :
    ∃ c : ℝ, LinearPBound.{u} c := by
  obtain ⟨N, hscale⟩ := ScaleWeight.exists_threshold
  let C : ℝ := 3840 + 3*(N:ℝ)
  have hC1 : 1 ≤ C := by dsimp [C]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hC2 : (3840:ℝ) ≤ C := by dsimp [C]; linarith only [Nat.cast_nonneg (α := ℝ) N]
  have inner {V : Type u} [Fintype V] (G : SimpleGraph V) : PaidOrPeel (@partsCost) ScaleWeight.α C G := by
    cases isEmpty_or_nonempty V with
    | inl he =>
      left
      simp [partsCost, Subsingleton.elim G ⊥, Packing.P_bot]
    | inr hn =>
      by_cases hleaf : ∃ v, G.degree v ≤ 1
      · obtain ⟨v, hv⟩ := hleaf
        right; right
        refine ⟨{v}, G, singleton_nonempty _, le_rfl, ?_⟩
        change (P G : ℝ) ≤ _
        let S : Finset V := {v}
        have hs : P (star G (S : Set V)) ≤ 1 := by
          have e : (S : Set V) = {v} := coe_singleton v
          rw [e]
          apply (P_le_edgeFinset_card _).trans
          simpa only [star_singleton_edgeFinset, card_incidenceFinset_eq_degree] using hv
        have hglue := P_le_star_add_induce_compl G (S : Set V)
        simp only [card_singleton, Nat.cast_one, mul_one, partsCost]
        exact (Nat.cast_le.mpr hglue).trans (by
          rw [Nat.cast_add]
          exact add_le_add_left ((by exact_mod_cast hs : (P (star G (S : Set V)) : ℝ) ≤ 1).trans hC1) _)
      have hd (x : V) : 2 ≤ G.degree x := by by_contra h; exact hleaf ⟨x, by omega⟩
      obtain ⟨S, a, p, hnS, hp, hcard, hcover⟩ := PosaLocal.localization_of_two_le_degree G hd
      by_cases hw : 1 ≤ ∑ x ∈ p.support.toFinset, (G.degree x : ℝ)^(-1-ScaleWeight.α)
      · apply PaidOrPeel.of_cycle_rpow p hp hw
        exact_mod_cast (P_le_cycle_add_sdiff p hp)
      let T := S ∪ PosaLocal.externalNeighbors G S
      have hST : S ⊆ T := subset_union_left
      have hT : T.card ≤ 3*S.card := by have := card_union_le S (PosaLocal.externalNeighbors G S); dsimp [T]; omega
      have hN (x) (hx : x ∈ S) (y) (hxy : G.Adj x y) : y ∈ T := by
        by_cases hy : y ∈ S
        · exact hST hy
        · exact mem_union_right _ (PosaLocal.mem_externalNeighbors.mpr ⟨hy,x,hx,hxy⟩)
      right; right
      by_cases hs : N ≤ T.card
      · obtain ⟨L, hL, hLt, htL, hcut⟩ := hscale _ hs
        have hlow := ScaleWeight.low_count (hST.trans hcover) (fun x _ ↦ by have := hd x; omega)
          (lt_of_not_ge hw) (card_pos.mpr (hnS.mono hST)) hcut
        obtain ⟨A, H, hA, hHG, hx⟩ := large_peel minor hb G S T hnS hST hT hN L hL hLt htL hlow
        exact ⟨A,H,hA,hHG,hx.trans (add_le_add_left (mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg A.card)) _)⟩
      · refine ⟨S, G, hnS, le_rfl, ?_⟩
        have hg := P_le_card_sq_add_induce_compl G S T hST hN
        have hsq : T.card ^ 2 ≤ (3*N)*S.card := by
          rw [pow_two, mul_right_comm 3]; exact (Nat.mul_le_mul hT (by omega : T.card ≤ N)).trans_eq (by ac_rfl)
        change (P G : ℝ) ≤ _
        apply (Nat.cast_le.mpr (hg.trans (Nat.add_le_add_right hsq _))).trans
        push_cast
        exact add_le_add_left (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : (3:ℝ)*N ≤ C) (Nat.cast_nonneg S.card)) _
  refine ⟨C + cap ScaleWeight.α, ?_⟩
  intro V _ _ G
  exact linear_bound_of_paid_or_peel ScaleWeight.alpha_pos (@partsCost) inner G

end Erdos184.Retirement
