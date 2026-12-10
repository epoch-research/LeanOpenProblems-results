import Submission.Proof.CoreRepair
import Submission.Proof.ContextCommon
import Submission.Proof.OrdinarySquares

/-! H-diagonal quotient control, charged directly to the original positive energy.
The auxiliary is frozen. No positive-energy monotonicity assumption is used. -/
open Finset
open scoped BigOperators

namespace TripleCore
namespace GraphRepair
open ActualContext
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {J H : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- Vertices lie in different selected packets, not merely at different vertices. -/
def Separated (P : Finset (Finset V)) (x y : V) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, x ∈ A ∧ y ∈ B ∧ A ≠ B

instance (P : Finset (Finset V)) : DecidableRel (Separated P) := fun _ _ =>
  @Finset.decidableExistsAndFinset (Finset V) P _ (fun _ => Finset.decidableExistsAndFinset)

omit [Fintype V] in
theorem separated_ne {P : Finset (Finset V)} (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    {x y : V} (hxy : Separated P x y) : x ≠ y := by
  rintro rfl
  obtain ⟨A, hA, B, hB, hx, hy, hn⟩ := hxy
  exact hn (packet_eq_of_mem hdis hA hB hx hy)

omit [Fintype V] in
theorem separated_not_mem {P : Finset (Finset V)} (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    {T : Finset V} (hT : T ∈ P) {x y : V} (hx : x ∈ T) (hxy : Separated P x y) : y ∉ T := by
  intro hy
  obtain ⟨A, hA, B, hB, hxA, hyB, hn⟩ := hxy
  exact hn ((packet_eq_of_mem hdis hA hT hxA hx).trans
    (packet_eq_of_mem hdis hB hT hyB hy).symm)

theorem repair_goodIncidence {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id) {x y : V}
    (hxy : (repair J P hdis).Adj x y) : GoodIncidence J P x y ∧ GoodIncidence J P y x := by
  obtain ⟨A, hA, B, hB, hx, hy, _, hc⟩ := hxy
  constructor
  · exact ⟨A, hA, hx, fun a ha => (SimpleGraph.mem_neighborFinset _ _ _).mpr (hc a ha y hy).symm⟩
  · exact ⟨B, hB, hy, fun b hb => (SimpleGraph.mem_neighborFinset _ _ _).mpr (hc x hx b hb)⟩

/-- Ordered presentations with a specified H diagonal between different packets. -/
def HDiagonal (J H : SimpleGraph V) [DecidableRel J.Adj]
    (P : Finset (Finset V)) (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (u v a b : V) : Prop :=
  (repair J P hdis).Adj u a ∧ (repair J P hdis).Adj v a ∧
  (repair J P hdis).Adj u b ∧ (repair J P hdis).Adj v b ∧ Separated P a b ∧ H.Adj a b

instance (P : Finset (Finset V)) (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (u v a b : V) : Decidable (HDiagonal J H P hdis u v a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- A selected common-neighbor core is wholly in its original common component. -/
theorem core_subset_piece (h : LocallyClustered J H) {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hclique : ∀ T ∈ P, H.IsClique (T : Set V)) {u v a : V}
    {p : Finset V × Finset V} (hp : p ∈ pairParts J H u v) (ha : a ∈ piece p)
    {T : Finset V} (hT : T ∈ P) (haT : a ∈ T)
    (hua : (repair J P hdis).Adj u a) (hva : (repair J P hdis).Adj v a) : T ⊆ piece p := by
  have hu := (goodIncidence_iff hdis hT haT).mp (repair_goodIncidence hdis hua).2
  have hv := (goodIncidence_iff hdis hT haT).mp (repair_goodIncidence hdis hva).2
  rw [piece_eq_common_cell J H h hp ha]
  intro z hz
  refine mem_filter.mpr ⟨mem_inter.mpr ⟨hu hz, hv hz⟩, ?_⟩
  by_cases he : a = z
  · exact Or.inl he
  · exact Or.inr (hclique T hT haT hz he)

/-- Row charge in one original common component: exclude the entire three-core. -/
theorem hDiagonal_row_le (h : LocallyClustered J H) {P : Finset (Finset V)}
    (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hthree : ∀ T ∈ P, T.card = 3) (hclique : ∀ T ∈ P, H.IsClique (T : Set V))
    {u v a : V} {p : Finset V × Finset V} (hp : p ∈ pairParts J H u v) (ha : a ∈ piece p) :
    (∑ b : V, if HDiagonal J H P hdis u v a b then 1 else 0) ≤ (piece p).card - 3 := by
  by_cases hua : (repair J P hdis).Adj u a
  · by_cases hva : (repair J P hdis).Adj v a
    · obtain ⟨T, hT, haT, _⟩ := (repair_goodIncidence hdis hua).2
      have ht := core_subset_piece h hdis hclique hp ha hT haT hua hva
      rw [← card_filter]
      calc
        _ ≤ ((piece p) \ T).card := by
          apply card_le_card
          intro b hb
          have hh := (mem_filter.mp hb).2
          have hbc : b ∈ commonNeighbors J u v :=
            (mem_commonNeighbors _ _ _ _).mpr ⟨repair_le P hdis hh.2.2.1, repair_le P hdis hh.2.2.2.1⟩
          have hbp : b ∈ piece p := by
            rw [piece_eq_common_cell J H h hp ha]
            exact mem_filter.mpr ⟨hbc, Or.inr hh.2.2.2.2.2⟩
          exact mem_sdiff.mpr ⟨hbp, separated_not_mem hdis hT haT hh.2.2.2.2.1⟩
        _ = _ := by rw [card_sdiff_of_subset ht, hthree T hT]
    · simp [HDiagonal, hva]
  · simp [HDiagonal, hua]

/-- Pointwise H-diagonal charge paid by the actual common components of J. -/
theorem hDiagonal_pair_bound (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R)
    {P : Finset (Finset V)} (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hthree : ∀ T ∈ P, T.card = 3) (hclique : ∀ T ∈ P, H.IsClique (T : Set V)) (u v : V) :
    (∑ a : V, ∑ b : V, if HDiagonal J H P hdis u v a b then 1 else 0) ≤
      R * ∑ p ∈ pairParts J H u v, ((piece p).card - 3) := by
  have hrestrict : (∑ a : V, ∑ b : V, if HDiagonal J H P hdis u v a b then 1 else 0) =
      ∑ a ∈ commonNeighbors J u v, ∑ b : V, if HDiagonal J H P hdis u v a b then 1 else 0 := by
    symm
    apply sum_subset (subset_univ _)
    intro a _ hna
    apply sum_eq_zero
    intro b _
    rw [if_neg]
    intro hh
    exact hna ((mem_commonNeighbors _ _ _ _).mpr ⟨repair_le P hdis hh.1, repair_le P hdis hh.2.1⟩)
  rw [hrestrict, ← pairParts_cover J H u v, sum_biUnion (pairParts_disjoint J H h u v), mul_sum]
  apply sum_le_sum
  intro p hp
  have hcap : (piece p).card ≤ R :=
    (card_le_card inter_subset_left).trans (hr u p.1 ((mem_pairParts _ _ _ _ _).mp hp).1)
  calc
    _ ≤ ∑ _a ∈ piece p, ((piece p).card - 3) :=
      sum_le_sum (fun _ ha => hDiagonal_row_le h hdis hthree hclique hp ha)
    _ = (piece p).card * ((piece p).card - 3) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcap

/-- Actual positive energy as a root-pair sum of common-component excesses. -/
theorem P3_eq_sum_root_pieces :
    P3 J H = ∑ u : V, ∑ v : V, ∑ p ∈ pairParts J H u v, ((piece p).card - 3) := by
  have hroot : P3 J H = ∑ u : V, ∑ v : V, ∑ C ∈ parts J H u, ∑ D ∈ parts J H v,
      (overlap C D - 3) := by
    calc
      _ = ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
          ∑ u ∈ rootPool J H C, ∑ v ∈ rootPool J H D, (overlap C D - 3) := by
        apply sum_congr rfl
        intro C _
        apply sum_congr rfl
        intro D _
        simp [t]
        ring
      _ = _ := sum_context_pairs_roots J H _
  rw [hroot]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  simp only [pairParts, sum_filter, product_eq_sprod, sum_product, piece]
  apply sum_congr rfl
  intro C _
  apply sum_congr rfl
  intro D _
  change overlap C D - 3 = if 0 < overlap C D then overlap C D - 3 else 0
  by_cases hp : 0 < overlap C D
  · rw [if_pos hp]
  · have hz : overlap C D = 0 := by omega
    rw [if_neg hp, hz]

/-- The ordered specified-H-diagonal count is at most R P₃(J), with frozen H. -/
theorem hDiagonal_total_bound (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R)
    {P : Finset (Finset V)} (hdis : (P : Set (Finset V)).PairwiseDisjoint id)
    (hthree : ∀ T ∈ P, T.card = 3) (hclique : ∀ T ∈ P, H.IsClique (T : Set V)) :
    (∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V, if HDiagonal J H P hdis u v a b then 1 else 0) ≤
      R * P3 J H := by
  rw [P3_eq_sum_root_pieces, mul_sum]
  apply sum_le_sum
  intro u _
  rw [mul_sum]
  exact sum_le_sum (fun v _ => hDiagonal_pair_bound h hr hdis hthree hclique u v)

end GraphRepair
end TripleCore
