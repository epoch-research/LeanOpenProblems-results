import FormalConjecturesUtil

/-!
# Weighted common-neighbor selection

Double-counting incidences between `M`-element subsets of `X` and elements of `Y`
gives an exact binomial-coefficient average. If every element of `Y` has at least
`τ * X.card` neighbors and `2 * M ≤ τ * X.card`, this average is at least
`(τ / 2) ^ M` times the total weight. All arguments are finite, and include
`M = 0` and empty sets.
-/

namespace Erdos571Proof

open scoped BigOperators

/-- Double-count the weighted common neighbors of all `M`-element subsets.
No sign assumption on the weights is needed for this identity. -/
theorem sum_weighted_common_neighbors_powersetCard {α β : Type*} [DecidableEq α]
    (X : Finset α) (Y : Finset β) (B : α → β → Prop) [DecidableRel B]
    (w : β → ℝ) (M : ℕ) :
    (∑ S ∈ X.powersetCard M, ∑ y ∈ Y.filter (fun y => ∀ x ∈ S, B x y), w y) =
      ∑ y ∈ Y, (((X.filter (fun x => B x y)).card.choose M : ℕ) : ℝ) * w y := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _hy
  rw [← Finset.sum_filter]
  have hfilter : (X.powersetCard M).filter (fun S => ∀ x ∈ S, B x y) =
      (X.filter (fun x => B x y)).powersetCard M := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSX, hcard⟩, hB⟩
      exact ⟨fun x hx => Finset.mem_filter.mpr ⟨hSX hx, hB x hx⟩, hcard⟩
    · rintro ⟨hSX, hcard⟩
      exact ⟨⟨fun x hx => (Finset.mem_filter.mp (hSX hx)).1, hcard⟩,
        fun x hx => (Finset.mem_filter.mp (hSX hx)).2⟩
  rw [hfilter]
  simp

/-- Exact weighted selection, with the binomial ratio as the probability that a
uniformly chosen `M`-element subset consists entirely of neighbors of `y`.
The weights may be arbitrary real numbers. -/
theorem weighted_selection_choose {α β : Type*} [DecidableEq α]
    (X : Finset α) (Y : Finset β) (B : α → β → Prop) [DecidableRel B]
    (w : β → ℝ) (M : ℕ) (hM : M ≤ X.card) :
    ∃ S : Finset α, S ⊆ X ∧ S.card = M ∧
      (∑ y ∈ Y, (((X.filter (fun x => B x y)).card.choose M : ℝ) /
        (X.card.choose M : ℝ)) * w y) ≤
      ∑ y ∈ Y.filter (fun y => ∀ x ∈ S, B x y), w y := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image (X.powersetCard M)
    (fun S => ∑ y ∈ Y.filter (fun y => ∀ x ∈ S, B x y), w y)
    (Finset.powersetCard_nonempty.mpr hM)
  refine ⟨S, (Finset.mem_powersetCard.mp hS).1, (Finset.mem_powersetCard.mp hS).2, ?_⟩
  have hsum := Finset.sum_le_card_nsmul (X.powersetCard M)
    (fun S => ∑ y ∈ Y.filter (fun y => ∀ x ∈ S, B x y), w y)
    (∑ y ∈ Y.filter (fun y => ∀ x ∈ S, B x y), w y) hmax
  rw [sum_weighted_common_neighbors_powersetCard] at hsum
  simp only [Finset.card_powersetCard, nsmul_eq_mul] at hsum
  have hc : (0 : ℝ) < (X.card.choose M : ℝ) := by
    exact_mod_cast Nat.choose_pos hM
  calc
    (∑ y ∈ Y, (((X.filter (fun x => B x y)).card.choose M : ℝ) /
        (X.card.choose M : ℝ)) * w y) =
        (∑ y ∈ Y, ((X.filter (fun x => B x y)).card.choose M : ℝ) * w y) /
          (X.card.choose M : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro y _hy
      ring
    _ ≤ ∑ y ∈ Y.filter (fun y => ∀ x ∈ S, B x y), w y :=
      (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using hsum)

/-- The elementary binomial ratio estimate used in weighted selection.
In particular, it is valid for `M = 0`, even if `n = 0`. -/
theorem choose_ratio_lower_bound {M n d : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hM : M ≤ n)
    (hsize : 2 * (M : ℝ) ≤ τ * (n : ℝ))
    (hdegree : τ * (n : ℝ) ≤ (d : ℝ)) :
    (τ / 2) ^ M ≤ (d.choose M : ℝ) / (n.choose M : ℝ) := by
  have hc : (0 : ℝ) < (n.choose M : ℝ) := by
    exact_mod_cast Nat.choose_pos hM
  apply (le_div_iff₀ hc).mpr
  have hMd : M ≤ d := by
    have : (M : ℝ) ≤ (d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    exact_mod_cast this
  have hbase : (τ / 2) * (n : ℝ) ≤ ((d + 1 - M : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : M ≤ d + 1), Nat.cast_add, Nat.cast_one]
    linarith
  have hτhalf : 0 ≤ τ / 2 := by positivity
  calc
    (τ / 2) ^ M * (n.choose M : ℝ) ≤
        (τ / 2) ^ M * ((n : ℝ) ^ M / (M.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div M n) (pow_nonneg hτhalf M)
    _ = ((τ / 2) * (n : ℝ)) ^ M / (M.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ (((d + 1 - M : ℕ) : ℝ) ^ M) / (M.factorial : ℝ) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hτhalf (Nat.cast_nonneg n)) hbase M)
        (Nat.cast_nonneg _)
    _ ≤ (d.choose M : ℝ) := Nat.pow_le_choose M d

/-- Weighted common-neighbor selection in its slightly stronger form: only
`0 ≤ τ` is needed once the size assumptions are supplied explicitly. -/
theorem weighted_selection_of_nonneg {α β : Type*} [DecidableEq α]
    (X : Finset α) (Y : Finset β) (B : α → β → Prop) [DecidableRel B]
    (w : β → ℝ) (hw : ∀ y ∈ Y, 0 ≤ w y) (τ : ℝ) (hτ : 0 ≤ τ)
    (M : ℕ) (hM : M ≤ X.card) (hsize : 2 * (M : ℝ) ≤ τ * (X.card : ℝ))
    (hdegree : ∀ y ∈ Y, τ * (X.card : ℝ) ≤ (X.filter (fun x => B x y)).card) :
    ∃ S : Finset α, S ⊆ X ∧ S.card = M ∧
      (τ / 2) ^ M * (∑ y ∈ Y, w y) ≤
        ∑ y ∈ Y.filter (fun y => ∀ x ∈ S, B x y), w y := by
  obtain ⟨S, hSX, hcard, havg⟩ := weighted_selection_choose X Y B w M hM
  refine ⟨S, hSX, hcard, le_trans ?_ havg⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y hy =>
    mul_le_mul_of_nonneg_right
      (choose_ratio_lower_bound hτ hM hsize (hdegree y hy)) (hw y hy)

/-- If each `y ∈ Y` is related to at least a `τ` fraction of `X` and
`2 * M ≤ τ * X.card`, some `M`-element subset of `X` retains at least a
`(τ / 2) ^ M` fraction of the total nonnegative weight of `Y` as common neighbors.
The endpoint `M = 0` is included. -/
theorem weighted_selection {α β : Type*} [DecidableEq α]
    (X : Finset α) (Y : Finset β) (B : α → β → Prop) [DecidableRel B]
    (w : β → ℝ) (hw : ∀ y ∈ Y, 0 ≤ w y) (τ : ℝ) (hτ : 0 < τ) (_hτ_one : τ ≤ 1)
    (M : ℕ) (hM : M ≤ X.card) (hsize : 2 * (M : ℝ) ≤ τ * (X.card : ℝ))
    (hdegree : ∀ y ∈ Y, τ * (X.card : ℝ) ≤ (X.filter (fun x => B x y)).card) :
    ∃ S : Finset α, S ⊆ X ∧ S.card = M ∧
      (τ / 2) ^ M * (∑ y ∈ Y, w y) ≤
        ∑ y ∈ Y.filter (fun y => ∀ x ∈ S, B x y), w y :=
  weighted_selection_of_nonneg X Y B w hw τ hτ.le M hM hsize hdegree

end Erdos571Proof
