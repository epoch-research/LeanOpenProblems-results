import Submission.Proof.CoreHDiagonal

/-! Weak moment of the actual retained quotient. Both H diagonals are paid;
81 ordinary injective lifts come from four distinct actual three-packets. -/
open Finset
open scoped BigOperators
set_option maxHeartbeats 0

namespace TripleCore
namespace GraphRepair
open ActualContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {J H : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- Ordered distinct-endpoint excess. -/
def Xi (B : SimpleGraph V) [DecidableRel B.Adj] : ℕ :=
  ∑ u : V, ∑ v : V, if u ≠ v then codeg B u v - 1 else 0

/-- A fixed anchor injects all other common neighbors into ordinary opposite pairs. -/
theorem codeg_sub_one_le_m (B : SimpleGraph V) [DecidableRel B.Adj] [LinearOrder V] (u v : V) :
    codeg B u v - 1 ≤ m B ⊥ u v := by
  let s := commonNeighbors B u v
  by_cases hn : s.Nonempty
  · obtain ⟨a, ha⟩ := hn
    calc
      _ = (s.erase a).card := (card_erase_of_mem ha).symm
      _ ≤ (nonHPairSet (⊥ : SimpleGraph V) s).card := by
        apply card_le_card_of_injOn (anchorPair a)
        · intro b hb
          exact anchorPair_mem ⊥ ha (mem_erase.mp hb).2 (by
            simp only [Related, SimpleGraph.bot_adj, or_false]
            exact (mem_erase.mp hb).1.symm)
        · exact (anchorPair_injective a).injOn
      _ = _ := rfl
  · have he : s = ∅ := not_nonempty_iff_eq_empty.mp hn
    change s.card - 1 ≤ _
    simp [he]

/-- Xi is at most four times the number of ordinary (not induced) squares. -/
theorem Xi_le_four_lightCount (B : SimpleGraph V) [DecidableRel B.Adj] :
    Xi B ≤ 4 * lightCount B ⊥ := by
  classical
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  rw [← ordered_light_charge B ⊥]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  by_cases h : u ≠ v
  · simpa [h] using codeg_sub_one_le_m B u v
  · simp [h]

theorem two_mul_Xi_le_orderedLight (B : SimpleGraph V) [DecidableRel B.Adj] :
    2 * Xi B ≤ orderedLight B ⊥ := by
  classical
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have h := Xi_le_four_lightCount B
  have he := lightCount_eight B ⊥
  omega

/-- Ordinary square presentations using four distinct selected packets. -/
def SelectedSquare (J : SimpleGraph V) [DecidableRel J.Adj]
    (P : Finset (Finset V)) (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (u v a b : V) : Prop :=
  Separated P u v ∧ Separated P a b ∧ (repair J P hdis).Adj u a ∧
    (repair J P hdis).Adj u b ∧ (repair J P hdis).Adj v a ∧ (repair J P hdis).Adj v b

instance (P : Finset (Finset V)) (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (u v a b : V) :
    Decidable (SelectedSquare J P hdis u v a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def selectedSquareCount (J : SimpleGraph V) [DecidableRel J.Adj]
    (P : Finset (Finset V)) (hdis : (P : Set (Finset V)).PairwiseDisjoint id) : ℕ :=
  ∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V, if SelectedSquare J P hdis u v a b then 1 else 0

omit [Fintype V] in
/-- Every selected square is light or has at least one of its two H diagonals. -/
theorem selected_square_indicator {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (u v a b : V) :
    (if SelectedSquare J P hdis u v a b then 1 else 0) ≤
      (if u ≠ v ∧ a ≠ b ∧ CrossLight J H u v a b then 1 else 0) +
      (if HDiagonal J H P hdis u v a b then 1 else 0) +
      (if HDiagonal J H P hdis a b u v then 1 else 0) := by
  by_cases hs : SelectedSquare J P hdis u v a b
  · rw [if_pos hs]
    by_cases huv : H.Adj u v
    · have hh : HDiagonal J H P hdis a b u v :=
        ⟨hs.2.2.1.symm, hs.2.2.2.1.symm, hs.2.2.2.2.1.symm, hs.2.2.2.2.2.symm, hs.1, huv⟩
      rw [if_pos hh]
      omega
    · by_cases hab : H.Adj a b
      · have hh : HDiagonal J H P hdis u v a b :=
          ⟨hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2, hs.2.1, hab⟩
        rw [if_pos hh]
        omega
      · have hl : u ≠ v ∧ a ≠ b ∧ CrossLight J H u v a b :=
          ⟨separated_ne hdis hs.1, separated_ne hdis hs.2.1,
            repair_le P hdis hs.2.2.1, repair_le P hdis hs.2.2.2.1,
            repair_le P hdis hs.2.2.2.2.1, repair_le P hdis hs.2.2.2.2.2, huv, hab⟩
        rw [if_pos hl]
        omega
  · rw [if_neg hs]
    exact Nat.zero_le _

/-- Frozen-auxiliary total charge, without assuming P₃ monotone under deletion. -/
theorem selected_square_upper (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R)
    {P : Finset (Finset V)} (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hthree : ∀ T ∈ P, T.card = 3) (hclique : ∀ T ∈ P, H.IsClique (T : Set V)) :
    selectedSquareCount J P hdis ≤ orderedLight J H + 2 * R * P3 J H := by
  have hs := sum_le_sum (s := (univ : Finset V)) (fun u _ =>
    sum_le_sum (s := (univ : Finset V)) (fun v _ =>
    sum_le_sum (s := (univ : Finset V)) (fun a _ =>
    sum_le_sum (s := (univ : Finset V)) (fun b _ => selected_square_indicator (J := J) (H := H) hdis u v a b))))
  simp only [sum_add_distrib] at hs
  have hh := hDiagonal_total_bound h hr hdis hthree hclique
  have he : (∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V,
      if HDiagonal J H P hdis a b u v then 1 else 0) =
      ∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V, if HDiagonal J H P hdis u v a b then 1 else 0 := by
    rw [sum4_swap_pairs]
  rw [he] at hs
  change selectedSquareCount J P hdis ≤ orderedLight J H + _ + _ at hs
  nlinarith

section EmbeddingSums
variable {I W : Type*} [Fintype I] [Fintype W]

/-- Nonnegative counting cannot increase under an ordinary injective vertex map. -/
theorem sum_embedding_le (e : I ↪ W) (f : W → ℕ) : (∑ i : I, f (e i)) ≤ ∑ w : W, f w := by
  classical
  calc
    _ = ∑ w ∈ univ.image e, f w := (sum_image e.injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

theorem sum4_embedding_le (e : I ↪ W) (f : W → W → W → W → ℕ) :
    (∑ u : I, ∑ v : I, ∑ a : I, ∑ b : I, f (e u) (e v) (e a) (e b)) ≤
      ∑ u : W, ∑ v : W, ∑ a : W, ∑ b : W, f u v a b := by
  have h := sum_embedding_le (e.prodMap (e.prodMap (e.prodMap e)))
    (fun p : W × W × W × W => f p.1 p.2.1 p.2.2.1 p.2.2.2)
  simpa only [Fintype.sum_prod_type, Function.Embedding.coe_prodMap, Prod.map_apply] using h

/-- Exact 3⁴ multiplicity, independently of graph structure. -/
theorem sum4_three_fibers (f : I → I → I → I → ℕ) :
    (∑ u : I × Fin 3, ∑ v : I × Fin 3, ∑ a : I × Fin 3, ∑ b : I × Fin 3,
      f u.1 v.1 a.1 b.1) = 81 * ∑ u : I, ∑ v : I, ∑ a : I, ∑ b : I, f u v a b := by
  simp only [Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum]
  ring

end EmbeddingSums

omit [Fintype V] in
theorem separated_embedding_iff {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    (A B : {T // T ∈ P}) (i j : Fin 3) :
    Separated P (packetEmbedding hdis hthree (A,i)) (packetEmbedding hdis hthree (B,j)) ↔ A ≠ B := by
  constructor
  · rintro ⟨C, hC, D, hD, hxC, hyD, hn⟩ he
    subst B
    exact hn ((packet_eq_of_mem hdis hC A.property hxC (packetEmbedding_mem hdis hthree A i)).trans
      (packet_eq_of_mem hdis hD A.property hyD (packetEmbedding_mem hdis hthree A j)).symm)
  · intro hn
    exact ⟨A.val, A.property, B.val, B.property, packetEmbedding_mem hdis hthree A i,
      packetEmbedding_mem hdis hthree B j, fun he => hn (Subtype.ext he)⟩

omit [Fintype V] in
theorem selectedSquare_embedding_iff {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3)
    (u v a b : {T // T ∈ P} × Fin 3) :
    SelectedSquare J P hdis (packetEmbedding hdis hthree u) (packetEmbedding hdis hthree v)
      (packetEmbedding hdis hthree a) (packetEmbedding hdis hthree b) ↔
      u.1 ≠ v.1 ∧ a.1 ≠ b.1 ∧ CrossLight (quotient J P) ⊥ u.1 v.1 a.1 b.1 := by
  rcases u with ⟨U,i⟩
  rcases v with ⟨V,j⟩
  rcases a with ⟨A,k⟩
  rcases b with ⟨B,l⟩
  simp only [SelectedSquare, separated_embedding_iff, ← quotient_adj_iff,
    CrossLight, SimpleGraph.bot_adj, not_false_eq_true, and_true]

/-- Each quotient square has 81 distinct ordinary actual lifts. -/
theorem quotient_square_lifts {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) (hthree : ∀ T ∈ P, T.card = 3) :
    81 * orderedLight (quotient J P) ⊥ ≤ selectedSquareCount J P hdis := by
  let e := packetEmbedding hdis hthree
  have he : (∑ u : {T // T ∈ P} × Fin 3, ∑ v : {T // T ∈ P} × Fin 3,
      ∑ a : {T // T ∈ P} × Fin 3, ∑ b : {T // T ∈ P} × Fin 3,
      if SelectedSquare J P hdis (e u) (e v) (e a) (e b) then 1 else 0) =
      81 * orderedLight (quotient J P) ⊥ := by
    calc
      _ = ∑ u : {T // T ∈ P} × Fin 3, ∑ v : {T // T ∈ P} × Fin 3,
          ∑ a : {T // T ∈ P} × Fin 3, ∑ b : {T // T ∈ P} × Fin 3,
          if u.1 ≠ v.1 ∧ a.1 ≠ b.1 ∧ CrossLight (quotient J P) ⊥ u.1 v.1 a.1 b.1 then 1 else 0 := by
        apply sum_congr rfl
        intro u _
        apply sum_congr rfl
        intro v _
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        exact if_congr (selectedSquare_embedding_iff hdis hthree u v a b) rfl rfl
      _ = _ := sum4_three_fibers (fun u v a b : {T // T ∈ P} =>
        if u ≠ v ∧ a ≠ b ∧ CrossLight (quotient J P) ⊥ u v a b then 1 else 0)
  exact he.symm.le.trans (sum4_embedding_le e
    (fun u v a b => if SelectedSquare J P hdis u v a b then 1 else 0))

/-- Exact weak quotient moment, with both ordinary light and positive-overlap bills. -/
theorem quotient_Xi_bound (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R)
    {P : Finset (Finset V)} (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hthree : ∀ T ∈ P, T.card = 3) (hclique : ∀ T ∈ P, H.IsClique (T : Set V)) :
    81 * Xi (quotient J P) ≤ 4 * lightCount J H + R * P3 J H := by
  classical
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hlow := quotient_square_lifts hdis hthree (J := J)
  have hupp := selected_square_upper h hr hdis hthree hclique
  have hxi := two_mul_Xi_le_orderedLight (quotient J P)
  have hlight := lightCount_eight J H
  nlinarith

/-- Real normalized form of the quotient bound requested by the repair interface. -/
theorem quotient_Xi_bound_real (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R)
    {P : Finset (Finset V)} (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hthree : ∀ T ∈ P, T.card = 3) (hclique : ∀ T ∈ P, H.IsClique (T : Set V)) :
    (Xi (quotient J P) : ℝ) ≤ (4 * (lightCount J H : ℝ) + R * (P3 J H : ℝ)) / 81 := by
  have hh : (81 : ℝ) * Xi (quotient J P) ≤ 4 * (lightCount J H : ℝ) + R * (P3 J H : ℝ) := by
    exact_mod_cast quotient_Xi_bound h hr hdis hthree hclique
  linarith

end GraphRepair
end TripleCore
