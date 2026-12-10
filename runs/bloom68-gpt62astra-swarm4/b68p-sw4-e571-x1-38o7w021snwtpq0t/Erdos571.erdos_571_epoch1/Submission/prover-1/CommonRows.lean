import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Distinct rows with many common columns

`exists_commonRows_of_dense` extracts `t` distinct rows from a dense finite relation.
The row scale `M` need only be at least `2*C*t`; the column scale `N` can be as
small as one. The resulting common columns have size at least `N / (2*C)^t`
(cross-multiplied, with no rounding). Neither ambient type needs to be finite.

The proof counts stars by their column and by their set of distinct rows. Subtracting
`t-1` from the degrees accounts for sampling rows without replacement.
-/

namespace Erdos571.SP

open Finset

universe u v
variable {α : Type u} {β : Type v}

open scoped Classical in
/-- The pairs of `X ×ˢ Y` satisfying `R`. -/
noncomputable def eligiblePairs (X : Finset α) (Y : Finset β) (R : α → β → Prop) :
    Finset (α × β) := (X ×ˢ Y).filter fun p => R p.1 p.2

open scoped Classical in
/-- All columns of `Y` compatible with every selected row in `S`. -/
noncomputable def commonColumns (S : Finset α) (Y : Finset β) (R : α → β → Prop) :
    Finset β := Y.filter fun y => ∀ x ∈ S, R x y

@[simp] theorem mem_eligiblePairs {X : Finset α} {Y : Finset β} {R : α → β → Prop}
    {p : α × β} : p ∈ eligiblePairs X Y R ↔ p.1 ∈ X ∧ p.2 ∈ Y ∧ R p.1 p.2 := by
  simp [eligiblePairs, and_assoc]

@[simp] theorem mem_commonColumns {S : Finset α} {Y : Finset β} {R : α → β → Prop}
    {y : β} : y ∈ commonColumns S Y R ↔ y ∈ Y ∧ ∀ x ∈ S, R x y := by
  classical exact mem_filter

/-- Compute the eligible pairs using the caller's decision procedure. -/
theorem eligiblePairs_eq_filter (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [DecidablePred fun p : α × β => R p.1 p.2] :
    eligiblePairs X Y R = (X ×ˢ Y).filter fun p => R p.1 p.2 :=
  filter_congr_decidable _ _ _

/-- Compute the common columns using the caller's decision procedure. -/
theorem commonColumns_eq_filter (S : Finset α) (Y : Finset β) (R : α → β → Prop)
    [DecidablePred fun y => ∀ x ∈ S, R x y] :
    commonColumns S Y R = Y.filter fun y => ∀ x ∈ S, R x y :=
  filter_congr_decidable _ _ _

/-- Count eligible pairs by column degree. -/
theorem card_eligiblePairs_eq_sum (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [DecidableRel R] :
    (eligiblePairs X Y R).card = ∑ y ∈ Y, (X.filter fun x => R x y).card := by
  simp only [eligiblePairs_eq_filter, card_eq_sum_ones, sum_filter, sum_product]
  exact sum_comm

/-- Count stars with `t` distinct rows, first by column, then by row set. -/
theorem sum_choose_eq_sum_commonColumns (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [DecidableRel R] (t : ℕ) : ∑ y ∈ Y, (X.filter fun x => R x y).card.choose t =
      ∑ S ∈ X.powersetCard t, (commonColumns S Y R).card := by
  let r (y : β) (S : Finset α) := ∀ x ∈ S, R x y
  have h (y : β) : (X.powersetCard t).bipartiteAbove r y =
      (X.filter fun x => R x y).powersetCard t := by
    ext S
    simp only [mem_bipartiteAbove, mem_powersetCard, subset_iff, mem_filter, r]
    aesop
  calc
    _ = ∑ y ∈ Y, ((X.powersetCard t).bipartiteAbove r y).card := by
      simp_rw [h, card_powersetCard]
    _ = ∑ S ∈ X.powersetCard t, (Y.bipartiteBelow r S).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ = _ := by simp_rw [commonColumns_eq_filter]; rfl

open scoped Classical in
/-- Bound the moment of the truncated degrees by the maximum number of common columns.
The falling factorial counts ordered samples with distinct rows. -/
private theorem truncated_moment_le (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    (k A : ℕ) (hA : ∀ S ∈ X.powersetCard (k + 1), (commonColumns S Y R).card ≤ A) :
    (∑ y ∈ Y, ((X.filter fun x => R x y).card - k)) ^ (k + 1) ≤
      Y.card ^ k * (X.card ^ (k + 1) * A) := by
  let d (y : β) := (X.filter fun x => R x y).card
  apply (pow_sum_le_card_mul_sum_pow (s := Y) (fun y _ => Nat.zero_le (d y - k)) k).trans
  apply Nat.mul_le_mul_left
  calc
    ∑ y ∈ Y, (d y - k) ^ (k + 1) ≤ ∑ y ∈ Y, (d y).descFactorial (k + 1) := by
      apply sum_le_sum
      intro y _
      simpa only [Nat.add_sub_add_right] using (d y).pow_sub_le_descFactorial (k + 1)
    _ = (k + 1).factorial * ∑ S ∈ X.powersetCard (k + 1), (commonColumns S Y R).card := by
      simp_rw [Nat.descFactorial_eq_factorial_mul_choose, ← mul_sum]
      rw [← sum_choose_eq_sum_commonColumns]
    _ ≤ (k + 1).factorial * ((X.powersetCard (k + 1)).card * A) :=
      Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ hA)
    _ = X.card.descFactorial (k + 1) * A := by
      rw [card_powersetCard, ← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow ..)

/-- **Common rows**, with explicit natural-number scales. If at least a `1/C` fraction
of the `M*N` possible pairs are eligible, some `t`-subset of `X` has at least a
`1/(2*C)^t` fraction of `N` common columns. Only `M` must be sufficiently large. -/
theorem exists_commonRows_of_dense (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    {t C M N : ℕ} (ht : 0 < t) (hC : 0 < C) (hM : 2 * C * t ≤ M) (hN : 0 < N)
    (hX : X.card ≤ M) (hY : Y.card ≤ N) (hE : M * N ≤ C * (eligiblePairs X Y R).card) :
    ∃ S ⊆ X, S.card = t ∧ N ≤ (2 * C) ^ t * (commonColumns S Y R).card := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  let d (y : β) := (X.filter fun x => R x y).card
  let z := ∑ y ∈ Y, (d y - k)
  -- Truncation at cost `k` per column loses at most half the edge mass.
  have htrunc : (∑ y ∈ Y, d y) ≤ Y.card * k + z := calc
    _ ≤ ∑ y ∈ Y, (k + (d y - k)) := sum_le_sum fun y _ => by omega
    _ = _ := by simp [sum_add_distrib, z]
  rw [card_eligiblePairs_eq_sum] at hE
  change M * N ≤ C * ∑ y ∈ Y, d y at hE
  have hcost : 2 * C * k * Y.card ≤ M * N :=
    Nat.mul_le_mul ((Nat.mul_le_mul_left _ k.le_succ).trans hM) hY
  have hmass : M * N ≤ 2 * C * z := by
    nlinarith only [hE, Nat.mul_le_mul_left C htrunc, hcost]
  have hz : z ≠ 0 := (Nat.pos_of_mul_pos_left ((Nat.mul_pos hMpos hN).trans_le hmass)).ne'
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hkX : k + 1 ≤ X.card := (show k + 1 ≤ d y by omega).trans (card_filter_le ..)
  obtain ⟨S, hS, hmax⟩ := (X.powersetCard (k + 1)).exists_max_image
    (fun T => (commonColumns T Y R).card) (powersetCard_nonempty.mpr hkX)
  obtain ⟨hSX, hSc⟩ := mem_powersetCard.mp hS
  refine ⟨S, hSX, hSc, ?_⟩
  let A := (commonColumns S Y R).card
  have hmoment : z ^ (k + 1) ≤ Y.card ^ k * (X.card ^ (k + 1) * A) :=
    truncated_moment_le X Y R k A hmax
  apply Nat.le_of_mul_le_mul_left (c := M ^ (k + 1) * N ^ k) _ (by positivity)
  calc
    M ^ (k + 1) * N ^ k * N = (M * N) ^ (k + 1) := by rw [mul_pow, pow_succ N, mul_assoc]
    _ ≤ (2 * C * z) ^ (k + 1) := Nat.pow_le_pow_left hmass _
    _ = (2 * C) ^ (k + 1) * z ^ (k + 1) := mul_pow ..
    _ ≤ (2 * C) ^ (k + 1) * (Y.card ^ k * (X.card ^ (k + 1) * A)) := Nat.mul_le_mul_left _ hmoment
    _ ≤ (2 * C) ^ (k + 1) * (N ^ k * (M ^ (k + 1) * A)) := by gcongr
    _ = _ := by dsimp only [A]; ac_rfl

/-- Minimum column degree version; there is no lower bound on `Y.card` other
than nonemptiness. -/
theorem exists_commonRows_of_columnDegree (X : Finset α) (Y : Finset β) (R : α → β → Prop)
    [DecidableRel R] {t C M : ℕ} (ht : 0 < t) (hC : 0 < C) (hM : 2 * C * t ≤ M)
    (hY : Y.Nonempty) (hX : X.card ≤ M) (hdeg : ∀ y ∈ Y, M ≤ C * (X.filter fun x => R x y).card) :
    ∃ S ⊆ X, S.card = t ∧ Y.card ≤ (2 * C) ^ t * (commonColumns S Y R).card := by
  apply exists_commonRows_of_dense X Y R ht hC hM (card_pos.mpr hY) hX le_rfl
  rw [card_eligiblePairs_eq_sum, mul_sum, mul_comm M]
  exact Y.card_nsmul_le_sum _ _ hdeg

/-- Uniform reciprocal-density constants, independent even of the two ambient types. -/
theorem commonRows_constants (t C : ℕ) (ht : 0 < t) (hC : 0 < C) :
    ∃ C' M₀ : ℕ, 0 < C' ∧ ∀ {α : Type u} {β : Type v}
      (X : Finset α) (Y : Finset β) (R : α → β → Prop) {M N : ℕ},
      M₀ ≤ M → 0 < N → X.card ≤ M → Y.card ≤ N → M * N ≤ C * (eligiblePairs X Y R).card →
      ∃ S ⊆ X, S.card = t ∧ N ≤ C' * (commonColumns S Y R).card :=
  ⟨(2 * C) ^ t, 2 * C * t, by positivity, fun X Y R => exists_commonRows_of_dense X Y R ht hC⟩

/-- Real-density version. The same `δ` and `M₀` work for all relations of density
at least `ε` at the specified scales, including when `N = 1`. -/
theorem commonRows_of_pos_density (t : ℕ) (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M₀ : ℕ, ∀ {α : Type u} {β : Type v}
      (X : Finset α) (Y : Finset β) (R : α → β → Prop) {M N : ℕ},
      M₀ ≤ M → 0 < N → X.card ≤ M → Y.card ≤ N → ε * M * N ≤ (eligiblePairs X Y R).card →
      ∃ S ⊆ X, S.card = t ∧ δ * N ≤ (commonColumns S Y R).card := by
  obtain ⟨C, hC⟩ := exists_nat_gt ε⁻¹
  have hpos : (0 : ℝ) < C := (inv_pos.mpr hε).trans hC
  have hscale : 1 ≤ (C : ℝ) * ε := calc
    1 = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hC.le hε.le
  obtain ⟨D, M₀, hD, h⟩ := commonRows_constants.{u,v} t C ht (by exact_mod_cast hpos)
  refine ⟨(D : ℝ)⁻¹, by positivity, M₀, ?_⟩
  intro α β X Y R M N hM hN hX hY hE
  have hd : (M : ℝ) * N ≤ C * ((eligiblePairs X Y R).card : ℝ) := calc
    _ = (1 : ℝ) * M * N := by simp
    _ ≤ (C * ε) * M * N := by gcongr
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hE hpos.le
  obtain ⟨S, hSX, hSc, hc⟩ := h X Y R hM hN hX hY (by exact_mod_cast hd)
  refine ⟨S, hSX, hSc, ?_⟩
  rw [inv_mul_eq_div, div_le_iff₀ (by exact_mod_cast hD : (0 : ℝ) < D), mul_comm]
  exact_mod_cast hc

-- Boundary test: one column, exact density, and `X.card < M = 2*C*t`.
example : ∃ S ⊆ range 7, S.card = 2 ∧ ∀ x ∈ S, x < 4 := by
  let R (x : ℕ) (_ : Unit) := x < 4
  have hE : 8 * 1 ≤ 2 * (eligiblePairs (range 7) {()} R).card := by
    dsimp only [R]
    rw [eligiblePairs_eq_filter]
    decide
  obtain ⟨S, hSX, hSc, hm⟩ := exists_commonRows_of_dense (range 7) {()} R (t := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hE
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Nat.zero_lt_one.trans_le hm))
  exact ⟨S, hSX, hSc, (mem_commonColumns.mp hy).2⟩

end Erdos571.SP
