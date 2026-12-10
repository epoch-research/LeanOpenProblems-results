import Submission.Proof.ContextMoments

/-!
Ordinary, not induced, four-cycles. A canonical square is a pair of sorted
opposite pairs, with the smaller first endpoint first. Both diagonals must
lie outside H; J-diagonals are unrestricted. The symmetry factors are proved.
-/

open Finset
open scoped BigOperators

namespace ActualContext

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- All four cross-edges, with both opposite pairs outside H. -/
def CrossLight (u v a b : V) : Prop :=
  J.Adj u a ∧ J.Adj u b ∧ J.Adj v a ∧ J.Adj v b ∧ ¬ H.Adj u v ∧ ¬ H.Adj a b

instance (u v a b : V) : Decidable (CrossLight J H u v a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] [DecidableRel H.Adj] in
theorem crossLight_swap_roots (u v a b : V) :
    CrossLight J H u v a b ↔ CrossLight J H v u a b := by
  simp only [CrossLight, H.adj_comm v u]
  tauto

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] [DecidableRel H.Adj] in
theorem crossLight_swap_neighbors (u v a b : V) :
    CrossLight J H u v a b ↔ CrossLight J H u v b a := by
  simp only [CrossLight, H.adj_comm b a]
  tauto

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] [DecidableRel H.Adj] in
theorem crossLight_swap_diagonals (u v a b : V) :
    CrossLight J H u v a b ↔ CrossLight J H a b u v := by
  simp only [CrossLight, J.adj_comm a u, J.adj_comm b u, J.adj_comm a v, J.adj_comm b v]
  tauto

/-- Fully ordered injective square presentations: eight per ordinary square. -/
def orderedLight : ℕ := ∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V,
  if u ≠ v ∧ a ≠ b ∧ CrossLight J H u v a b then 1 else 0

/-- Order-free ordinary count. Below, eight-to-one counting identifies it with
canonical diagonal partitions; the division is not an assumed normalization. -/
def lightCount : ℕ := orderedLight J H / 8

section Ordered
variable [LinearOrder V]

/-- Canonical unordered pairs outside H in a vertex set. -/
def nonHPairSet (s : Finset V) : Finset (V × V) :=
  (s.product s).filter (fun p => p.1 < p.2 ∧ ¬ H.Adj p.1 p.2)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_nonHPairSet (s : Finset V) (p : V × V) :
    p ∈ nonHPairSet H s ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 ∧ ¬ H.Adj p.1 p.2 := by
  simp [nonHPairSet, and_assoc]

/-- One presentation for each ordinary square, not one per four-set. In K4,
there are three possible diagonal partitions, all counted when H is empty. -/
def canonicalLight : ℕ := ∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V,
  if u < v ∧ a < b ∧ u < a ∧ CrossLight J H u v a b then 1 else 0

/-- Non-H opposite pairs in the actual common neighborhood. -/
def m (u v : V) : ℕ := (nonHPairSet H (commonNeighbors J u v)).card

theorem m_eq_sum (u v : V) :
    m J H u v = ∑ a : V, ∑ b : V,
      if a < b ∧ J.Adj u a ∧ J.Adj v a ∧ J.Adj u b ∧ J.Adj v b ∧ ¬ H.Adj a b
        then 1 else 0 := by
  unfold m nonHPairSet
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  have hc : commonNeighbors J u v = univ.filter (fun x => J.Adj u x ∧ J.Adj v x) := by
    ext; simp
  rw [hc]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hua : J.Adj u a <;> by_cases hva : J.Adj v a <;> simp only [hua, hva,
    true_and, false_and, and_true, and_false, if_true, if_false, Finset.sum_const_zero]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hub : J.Adj u b <;> by_cases hvb : J.Adj v b <;> simp [hub, hvb]

/-- Weighted pair-orientation symmetry, used only with actual symmetric data. -/
theorem sum_ne_eq_twice_lt {A : Type*} [AddCommMonoid A]
    (f : V → V → A) (hf : ∀ u v, f u v = f v u) :
    (∑ u : V, ∑ v : V, if u ≠ v then f u v else 0) =
      2 • (∑ u : V, ∑ v : V, if u < v then f u v else 0) := by
  have he (u v : V) : (if u ≠ v then f u v else 0) =
      (if u < v then f u v else 0) + (if v < u then f u v else 0) := by
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_ge (le_of_lt h)]
    · simp
    · simp [h, (ne_of_lt h).symm, not_lt_of_ge (le_of_lt h)]
  simp_rw [he, Finset.sum_add_distrib]
  rw [two_nsmul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [hf v u]

/-- Sorting the endpoints of a pair with a fixed anchor does not identify
any two different other endpoints. -/
def anchorPair (a b : V) : V × V := if a < b then (a,b) else (b,a)

omit [Fintype V] [DecidableEq V] in
theorem anchorPair_injective (a : V) : Function.Injective (anchorPair a) := by
  intro b c he
  unfold anchorPair at he
  split_ifs at he <;> obtain ⟨h1, h2⟩ := Prod.mk.inj he <;> simp_all

omit [Fintype V] [DecidableEq V] in
theorem anchorPair_mem {s : Finset V} {a b : V} (ha : a ∈ s) (hb : b ∈ s)
    (hab : ¬ Related H a b) : anchorPair a b ∈ nonHPairSet H s := by
  have hne : a ≠ b := fun h => hab (Or.inl h)
  have hnH : ¬ H.Adj a b := fun h => hab (Or.inr h)
  by_cases hlt : a < b
  · simp [anchorPair, hlt, ha, hb, hnH]
  · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    have hrev : ¬ H.Adj b a := fun h => hnH h.symm
    simp [anchorPair, hlt, ha, hb, hba, hrev]

/-- Ordered root pair, but the other opposite pair is unordered. -/
def halfOrderedLight : ℕ := ∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V,
  if u ≠ v ∧ a < b ∧ CrossLight J H u v a b then 1 else 0

/-- Both opposite pairs sorted, but either diagonal can come first. -/
def sortedLight : ℕ := ∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V,
  if u < v ∧ a < b ∧ CrossLight J H u v a b then 1 else 0

omit [DecidableEq V] [LinearOrder V] in
theorem sum4_swap_pairs {A : Type*} [AddCommMonoid A] (f : V → V → V → V → A) :
    (∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V, f u v a b) =
      ∑ a : V, ∑ b : V, ∑ u : V, ∑ v : V, f u v a b := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := (univ : Finset (V × V))) (t := (univ : Finset (V × V)))
      (f := fun p q => f p.1 p.2 q.1 q.2))

theorem orderedLight_eq_two_half : orderedLight J H = 2 * halfOrderedLight J H := by
  unfold orderedLight halfOrderedLight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases huv : u ≠ v
  · simpa [huv, ite_and, nsmul_eq_mul] using
      sum_ne_eq_twice_lt (fun a b => if CrossLight J H u v a b then (1 : ℕ) else 0)
        (fun a b => by simp only [crossLight_swap_neighbors J H u v a b])
  · simp [huv]

theorem halfOrderedLight_eq_two_sorted : halfOrderedLight J H = 2 * sortedLight J H := by
  unfold halfOrderedLight sortedLight
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simpa [nsmul_eq_mul] using
    sum_ne_eq_twice_lt
      (fun u v => ∑ a : V, ∑ b : V, if a < b then
        (if CrossLight J H u v a b then (1 : ℕ) else 0) else 0)
      (fun u v => by simp only [crossLight_swap_roots J H u v])

omit [DecidableEq V] in
theorem sortedLight_eq_two_canonical : sortedLight J H = 2 * canonicalLight J H := by
  have he (u v a b : V) :
      (if u < v ∧ a < b ∧ CrossLight J H u v a b then (1 : ℕ) else 0) =
      (if u < v ∧ a < b ∧ u < a ∧ CrossLight J H u v a b then 1 else 0) +
      (if u < v ∧ a < b ∧ a < u ∧ CrossLight J H u v a b then 1 else 0) := by
    by_cases huv : u < v <;> by_cases hab : a < b <;>
      by_cases hl : CrossLight J H u v a b
    all_goals simp only [huv, hab, hl, true_and, false_and, and_false, and_true,
      if_true, if_false, zero_add]
    have hua : u ≠ a := hl.1.ne
    rcases lt_trichotomy u a with h | h | h
    · simp [h, not_lt_of_ge (le_of_lt h)]
    · exact (hua h).elim
    · simp [h, not_lt_of_ge (le_of_lt h)]
  have hs : (∑ u : V, ∑ v : V, ∑ a : V, ∑ b : V,
      if u < v ∧ a < b ∧ a < u ∧ CrossLight J H u v a b then (1 : ℕ) else 0) =
      canonicalLight J H := by
    rw [sum4_swap_pairs]
    unfold canonicalLight
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    simp only [crossLight_swap_diagonals J H u v a b]
    congr 1
    apply propext
    tauto
  unfold sortedLight
  simp_rw [he, Finset.sum_add_distrib]
  rw [hs]
  change canonicalLight J H + canonicalLight J H = _
  omega

/-- The full eight ordinary symmetries have now been counted, not postulated. -/
theorem orderedLight_eq_eight_canonical : orderedLight J H = 8 * canonicalLight J H := by
  rw [orderedLight_eq_two_half, halfOrderedLight_eq_two_sorted, sortedLight_eq_two_canonical]
  ring

/-- Canonical diagonal partitions agree with the order-free ordinary count. -/
theorem canonicalLight_eq_lightCount : canonicalLight J H = lightCount J H := by
  rw [lightCount, orderedLight_eq_eight_canonical]
  omega

theorem lightCount_eight : 8 * lightCount J H = orderedLight J H := by
  rw [← canonicalLight_eq_lightCount, orderedLight_eq_eight_canonical]

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] [DecidableRel H.Adj] in
/-- A canonical presentation has four distinct actual vertices. Chords are
not tested in this statement or in the square predicate. -/
theorem canonical_vertices_distinct {u v a b : V} (huv : u < v) (hab : a < b)
    (hl : CrossLight J H u v a b) :
    u ≠ v ∧ a ≠ b ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b :=
  ⟨ne_of_lt huv, ne_of_lt hab, hl.1.ne, hl.2.1.ne, hl.2.2.1.ne, hl.2.2.2.1.ne⟩

/-- Exact ordered charge: each ordinary doubly-light C4 is charged FOUR times,
not eight and not twice. -/
theorem ordered_light_charge :
    (∑ u : V, ∑ v : V, if u ≠ v ∧ ¬ H.Adj u v then m J H u v else 0) =
      4 * lightCount J H := by
  have he : (∑ u : V, ∑ v : V, if u ≠ v ∧ ¬ H.Adj u v then m J H u v else 0) =
      halfOrderedLight J H := by
    unfold halfOrderedLight
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rw [m_eq_sum]
    by_cases hb : u ≠ v ∧ ¬ H.Adj u v
    · rw [if_pos hb]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      simp only [CrossLight, hb.2, true_and, not_false_eq_true]
      congr 1
      apply propext
      tauto
    · rw [if_neg hb]
      symm
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      rintro ⟨hne, _, hl⟩
      exact hb ⟨hne, hl.2.2.2.2.1⟩
  rw [he, halfOrderedLight_eq_two_sorted, sortedLight_eq_two_canonical,
    canonicalLight_eq_lightCount]
  ring

end Ordered
end ActualContext
