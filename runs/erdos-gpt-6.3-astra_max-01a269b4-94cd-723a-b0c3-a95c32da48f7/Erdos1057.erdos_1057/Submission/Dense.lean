import Mathlib

namespace Erdos1057

open Finset
open scoped Pointwise

section

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Until the doubling is small, each squaring increases the cardinality by at
least half the initial cardinality. -/
private lemma dense_small_doubling {r : ℕ} (hr : 1 ≤ r) (B : Finset G)
    (hB : Fintype.card G ≤ r * B.card) :
    ∃ n : ℕ, 0 < n ∧ n * 2 ≤ 2 ^ (2 * r - 1) ∧
      (#(B ^ n * B ^ n) : ℚ) < (3 / 2 : ℚ) * #(B ^ n) := by
  let A (j : ℕ) := B ^ (2 ^ j : ℕ)
  by_contra! h
  have grow (j : ℕ) (hj : j ≤ 2 * r - 1) : (j + 2) * #B ≤ 2 * #(A j) := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      specialize ih (by omega)
      have hcard : #B ≤ #(A j) := card_le_card_pow (by positivity)
      have hdouble : (3 / 2 : ℚ) * #(A j) ≤ #(A j * A j) :=
        h (2 ^ j) (by positivity) (by
          rw [← pow_succ]
          exact Nat.pow_le_pow_right (by decide) hj)
      have heq : A (j + 1) = A j * A j := by
        unfold A
        rw [pow_succ, pow_mul, sq]
      rw [heq]
      qify at ih hcard ⊢
      linarith only [hdouble, hcard, ih]
  have hlow := grow (2 * r - 1) le_rfl
  rw [show 2 * r - 1 + 2 = 2 * r + 1 by omega, add_mul, one_mul, mul_assoc] at hlow
  have hupp := Nat.mul_le_mul_left 2 ((A (2 * r - 1)).card_le_univ.trans hB)
  have hpos : 0 < #B := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hB)
  omega

/-- Some bounded positive power of a dense finset fills a subgroup of small index. -/
private lemma dense_subgroup_power {r : ℕ} (hr : 1 ≤ r) (B : Finset G)
    (hB : Fintype.card G ≤ r * B.card) :
    ∃ H : Subgroup G, H.index ≤ r ∧
      ∃ s : ℕ, 0 < s ∧ s ≤ 2 ^ (2 * r - 1) * r ∧ (B : Set G) ^ s = (H : Set G) := by
  obtain ⟨n, hn, hn', hA⟩ := dense_small_doubling hr B hB
  let A := B ^ n
  change (#(A * A) : ℚ) < (3 / 2 : ℚ) * #A at hA
  let H := invMulSubgroup A hA
  have hHA : (H : Set G) = ((A⁻¹ * A : Finset G) : Set G) := by
    simpa only [coe_mul, coe_inv] using invMulSubgroup_eq_inv_mul A hA
  have hsize : #B ≤ Nat.card H := by
    calc
      #B ≤ #A := card_le_card_pow hn.ne'
      _ ≤ #(A * A) := card_le_card_mul_self
      _ = #(A⁻¹ * A) := (card_inv_mul_of_doubling_lt_three_halves hA).symm
      _ = Nat.card H := by
        change _ = Nat.card (H : Set G)
        rw [Nat.card_coe_set_eq, hHA, Set.ncard_coe_finset]
  have hd : H.index ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := H))
    rw [H.index_mul_card, Nat.card_eq_fintype_card]
    exact hB.trans (Nat.mul_le_mul_left r hsize)
  have hd0 : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine ⟨H, hd, n * 2 * H.index, by positivity, Nat.mul_le_mul hn' hd, ?_⟩
  have hB0 : 0 < #B := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hB)
  obtain ⟨a, ha⟩ : A.Nonempty := (card_pos.mp hB0).pow
  -- The square is a full coset; taking its index-th power removes the translate.
  have hcos : ((A * A : Finset G) : Set G) = (a * a) • (H : Set G) := by
    rw [← smul_inv_mul_opSMul_eq_mul_of_doubling_lt_three_halves hA ha,
      ← smul_inv_mul_eq_inv_mul_opSMul hA ha, ← mul_smul, coe_smul_finset, hHA]
  rw [← coe_pow, pow_mul, pow_mul, sq, coe_pow, hcos, smul_pow, coe_set_pow hd0.ne']
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
  exact H.mul_mem_cancel_left (H.inv_mem (H.pow_index_mem _))

end

/-- The largest fiber has at least the average size, even with empty domain. -/
private lemma dense_fiber {α β : Type} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (ht : t.Nonempty) (hf : ∀ x ∈ s, f x ∈ t) :
    ∃ y ∈ t, #s ≤ #t * #{x ∈ s | f x = y} := by
  obtain ⟨y, hy, hmax⟩ := t.exists_max_image (fun y => #{x ∈ s | f x = y}) ht
  refine ⟨y, hy, ?_⟩
  calc
    #s = ∑ z ∈ t, #{x ∈ s | f x = z} := card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _z ∈ t, #{x ∈ s | f x = y} := sum_le_sum hmax
    _ = _ := by simp

/-- Keep one popular coset of `H`. A product of `k` elements of this coset
belongs to `H`, since the order of the quotient divides `k`. -/
private lemma dense_coset_subset {G : Type} [CommGroup G] [Fintype G] {r : ℕ}
    (H : Subgroup G) (hH : H.index ≤ r) (P : Finset ℕ) (g : ℕ → G) (k : ℕ)
    (hk : r.factorial ∣ k) :
    ∃ P' : Finset ℕ, P' ⊆ P ∧ P.card ≤ r * P'.card ∧
      ∀ S ∈ P'.powersetCard k, (∏ p ∈ S, g p) ∈ H := by
  classical
  let π := QuotientGroup.mk' H
  have hd : Fintype.card (G ⧸ H) ≤ r := by
    simpa only [H.index_eq_card, Nat.card_eq_fintype_card] using hH
  obtain ⟨x, _, hx⟩ := dense_fiber P univ (fun p => π (g p)) univ_nonempty
    (fun _ _ => mem_univ _)
  rw [card_univ] at hx
  let P' := P.filter fun p => π (g p) = x
  refine ⟨P', filter_subset _ _, hx.trans (Nat.mul_le_mul_right _ hd), ?_⟩
  intro S hS
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
  have hdvd : Fintype.card (G ⧸ H) ∣ k := (Nat.dvd_factorial Fintype.card_pos hd).trans hk
  have hxk : x ^ k = 1 := by
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, pow_card_eq_one, one_pow]
  apply (QuotientGroup.eq_one_iff (N := H) _).mp
  calc
    π (∏ p ∈ S, g p) = ∏ p ∈ S, π (g p) := map_prod _ _ _
    _ = ∏ _p ∈ S, x := prod_congr rfl fun p hp => (mem_filter.mp (hsub hp)).2
    _ = 1 := by rw [prod_const, hcard, hxk]

/-- A dense set supplies a bounded-length correction for a popular product
of `k`-subsets after passing to a large subfamily of the indices. -/
theorem dense_correction (r : ℕ) (hr : 1 ≤ r) :
    ∃ R : ℕ, ∀ {G : Type} [CommGroup G] [Fintype G] [DecidableEq G],
      ∀ B : Finset G, Fintype.card G ≤ r * B.card →
      ∀ (P : Finset ℕ) (g : ℕ → G) (k : ℕ), r.factorial ∣ k →
      ∃ P' : Finset ℕ, P' ⊆ P ∧ P.card ≤ r * P'.card ∧
      ∃ s : ℕ, 0 < s ∧ s ≤ R ∧
      ∃ b : Fin s → G, (∀ i, b i ∈ B) ∧
        P'.card.choose k ≤ Fintype.card G * ((P'.powersetCard k).filter
          (fun S => (∏ i, b i) * (∏ p ∈ S, g p) = 1)).card := by
  classical
  refine ⟨2 ^ (2 * r - 1) * r, ?_⟩
  intro G _ _ _ B hB P g k hk
  obtain ⟨H, hd, s, hs, hs', hpow⟩ := dense_subgroup_power hr B hB
  obtain ⟨P', hsub, hsize, hall⟩ := dense_coset_subset H hd P g k hk
  -- Count fibers in the nonempty subgroup, so even if there are no k-subsets
  -- the selected product still has an inverse representable in B^s.
  let T := (H : Set G).toFinset
  have ht : T.Nonempty := ⟨1, Set.mem_toFinset.mpr H.one_mem⟩
  obtain ⟨x, hx, hpop⟩ := dense_fiber (P'.powersetCard k) T (fun S => ∏ p ∈ S, g p)
    ht (fun S hS => Set.mem_toFinset.mpr (hall S hS))
  have hmem : x⁻¹ ∈ (B : Set G) ^ s := by
    rw [hpow]
    exact H.inv_mem (Set.mem_toFinset.mp hx)
  obtain ⟨b, hb, he⟩ := Set.mem_pow_iff_prod.mp hmem
  refine ⟨P', hsub, hsize, s, hs, hs', b, hb, ?_⟩
  rw [card_powersetCard] at hpop
  refine hpop.trans (Nat.mul_le_mul T.card_le_univ (card_le_card ?_))
  intro S hS
  obtain ⟨hS, heq⟩ := mem_filter.mp hS
  exact mem_filter.mpr ⟨hS, by rw [he, heq, inv_mul_cancel]⟩

end Erdos1057
