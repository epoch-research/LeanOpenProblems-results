import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith

/-! # Minimum support sizes on a finite family of ordered pairs -/

namespace Erdos104.SupportWeights

variable {ι α β : Type*}

section

variable [DecidableEq β]

/-- Count incidences once by label and once by point. -/
private theorem incidence_sum (H : Finset α) (P : Finset β) (S : α → Finset β)
    (hS : ∀ x, S x ⊆ P) :
    ∑ x ∈ H, (S x).card = ∑ p ∈ P, (H.filter fun x ↦ p ∈ S x).card := by
  have h (x : α) : (P.filter fun p ↦ p ∈ S x) = S x := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hS x)]
  simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow, h] using
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := H) (t := P) (fun x p ↦ p ∈ S x)

/-- In the second moment of the point degrees, each ordered pair of distinct labels
contributes at most two; the diagonal contributes just the incidence sum. -/
private theorem incidence_sq_le (H : Finset α) (P : Finset β) (S : α → Finset β)
    (hS : ∀ x, S x ⊆ P) (hinter : ∀ x y, x ≠ y → (S x ∩ S y).card ≤ 2) :
    (∑ x ∈ H, (S x).card) ^ 2 ≤ P.card * ((∑ x ∈ H, (S x).card) + 2 * H.card ^ 2) := by
  let N (p : β) := H.filter fun x ↦ p ∈ S x
  have hdeg : ∑ x ∈ H, (S x).card = ∑ p ∈ P, (N p).card := incidence_sum H P S hS
  have hpair (p : β) : (N p).offDiag = H.offDiag.filter (fun z ↦ p ∈ S z.1 ∩ S z.2) := by
    ext z
    simp only [N, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_inter,
      and_assoc, and_comm, and_left_comm]
  have hpairs : ∑ p ∈ P, (N p).offDiag.card ≤ H.offDiag.card * 2 := calc
    _ = ∑ z ∈ H.offDiag, (S z.1 ∩ S z.2).card := by
      simp_rw [hpair]
      exact (incidence_sum H.offDiag P (fun z ↦ S z.1 ∩ S z.2)
        (fun z ↦ Finset.inter_subset_left.trans (hS z.1))).symm
    _ ≤ _ := H.offDiag.sum_le_card_nsmul _ 2 fun z hz ↦ hinter _ _ (Finset.mem_offDiag.mp hz).2.2
  have hsq (p : β) : (N p).card ^ 2 = (N p).card + (N p).offDiag.card := by
    rw [add_comm, Finset.offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self _), sq]
  have hoff : H.offDiag.card ≤ H.card ^ 2 := by rw [Finset.offDiag_card, sq]; exact Nat.sub_le ..
  calc
    _ = (∑ p ∈ P, (N p).card) ^ 2 := by rw [hdeg]
    _ ≤ P.card * ∑ p ∈ P, (N p).card ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      simp_rw [hsq, Finset.sum_add_distrib, ← hdeg]
      omega

/-- A finite family of heavy supports has bounded total incidence and few labels. -/
private theorem heavy_bounds (H : Finset α) (P : Finset β) (S : α → Finset β) (t : ℕ)
    (ht : 0 < t) (hn : P.card ≤ t ^ 2) (hS : ∀ x, S x ⊆ P)
    (hinter : ∀ x y, x ≠ y → (S x ∩ S y).card ≤ 2)
    (hheavy : ∀ x ∈ H, 2 * t ≤ (S x).card) :
    H.card ≤ t ∧ (∑ x ∈ H, (S x).card) ≤ 2 * t ^ 2 := by
  let I := ∑ x ∈ H, (S x).card
  have hlow : 2 * t * H.card ≤ I := calc
    _ = ∑ _x ∈ H, 2 * t := by simp [Nat.mul_comm]
    _ ≤ I := Finset.sum_le_sum hheavy
  have hs : I ^ 2 ≤ t ^ 2 * (I + 2 * H.card ^ 2) :=
    (incidence_sq_le H P S hS hinter).trans (Nat.mul_le_mul_right _ hn)
  have hI : I ≤ 2 * t ^ 2 := by
    rcases I.eq_zero_or_pos with h0 | hpos
    · simp [h0]
    · apply Nat.le_of_mul_le_mul_right _ hpos
      nlinarith only [hs, Nat.pow_le_pow_left hlow 2]
  refine ⟨Nat.le_of_mul_le_mul_left ?_ ht, hI⟩
  nlinarith only [hlow, hI]

end

/-- Group the heavy-heavy indices by their ordered pair of labels. Each fiber
charges the weight of its first label at most twice. -/
private theorem sum_on_product_le [DecidableEq α] (T : Finset ι) (H : Finset α)
    (a b : ι → α) (w : α → ℕ)
    (hfib : ∀ x y, (T.filter fun i ↦ a i = x ∧ b i = y).card ≤ 2) :
    (∑ i ∈ T with (a i, b i) ∈ H ×ˢ H, w (a i)) ≤ 2 * (H.card * ∑ x ∈ H, w x) := calc
  _ = ∑ z ∈ H ×ˢ H, ∑ i ∈ T with (a i, b i) = z, w z.1 :=
    (Finset.sum_fiberwise_eq_sum_filter' T (H ×ˢ H) (fun i ↦ (a i, b i)) (fun z ↦ w z.1)).symm
  _ ≤ ∑ z ∈ H ×ˢ H, 2 * w z.1 := by
    refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
    simp only [Prod.mk.injEq, Finset.sum_const, Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (hfib x y)
  _ = _ := by simp [Finset.sum_product, Finset.mul_sum, Nat.mul_left_comm]

/-- Bound the sum of minimum endpoint support sizes when distinct labels share at most
two support points and every ordered pair of labels has multiplicity at most two. -/
theorem sum_min_le [DecidableEq α] [DecidableEq β] (T : Finset ι) (P : Finset β)
    (S : α → Finset β) (a b : ι → α) (t : ℕ) (ht : 0 < t) (hn : P.card ≤ t ^ 2)
    (hS : ∀ x, S x ⊆ P) (hinter : ∀ x y, x ≠ y → (S x ∩ S y).card ≤ 2)
    (hfib : ∀ x y, (T.filter fun i ↦ a i = x ∧ b i = y).card ≤ 2) :
    ∑ i ∈ T, min (S (a i)).card (S (b i)).card ≤ (3 * T.card + 4 * t ^ 2) * t := by
  let H := (T.image a ∪ T.image b).filter fun x ↦ 3 * t ≤ (S x).card
  obtain ⟨hcard, hsum⟩ := heavy_bounds H P S t ht hn hS hinter fun x hx ↦
    (show 2 * t ≤ 3 * t by omega).trans (Finset.mem_filter.mp hx).2
  have hcharge (i : ι) (hi : i ∈ T) : min (S (a i)).card (S (b i)).card ≤
      3 * t + if (a i, b i) ∈ H ×ˢ H then (S (a i)).card else 0 := by
    by_cases h : 3 * t ≤ min (S (a i)).card (S (b i)).card
    · obtain ⟨ha, hb⟩ := le_min_iff.mp h
      have hz : (a i, b i) ∈ H ×ˢ H := Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem a hi), ha⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem b hi), hb⟩⟩
      rw [if_pos hz]
      exact (min_le_left ..).trans (Nat.le_add_left ..)
    · exact (le_of_lt (lt_of_not_ge h)).trans (Nat.le_add_right ..)
  calc
    _ ≤ ∑ i ∈ T, (3 * t + if (a i, b i) ∈ H ×ˢ H then (S (a i)).card else 0) :=
      Finset.sum_le_sum hcharge
    _ = T.card * (3 * t) + ∑ i ∈ T with (a i, b i) ∈ H ×ˢ H, (S (a i)).card := by
      simp only [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ T.card * (3 * t) + 2 * (t * (2 * t ^ 2)) := Nat.add_le_add_left
      ((sum_on_product_le T H a b (fun x ↦ (S x).card) hfib).trans
        (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hcard hsum))) _
    _ = _ := by ring

end Erdos104.SupportWeights
