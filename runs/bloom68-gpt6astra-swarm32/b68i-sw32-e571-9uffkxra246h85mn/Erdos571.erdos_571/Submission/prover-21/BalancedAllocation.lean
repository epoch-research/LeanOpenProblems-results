import FormalConjecturesUtil

/-! # Rational allocations for balanced finite incidence relations -/

open Finset Function
open scoped Classical

namespace Erdos571

/-- A finite relation satisfying the rational Hall inequalities admits a matching
between equal-capacity copies of its two vertex sets. -/
theorem exists_capacity_injection
    {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) (m n : ℕ)
    (h : ∀ S : Finset A,
      m * S.card ≤ n * (Finset.univ.filter (fun b => ∃ a ∈ S, R a b)).card) :
    ∃ f : A × Fin m → B × Fin n,
      Function.Injective f ∧ ∀ x, R x.1 (f x).1 := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun (x : A × Fin m) (y : B × Fin n) => R x.1 y.1)).mp
  intro T
  let S : Finset A := T.image Prod.fst
  let N : Finset B := Finset.univ.filter (fun b => ∃ a ∈ S, R a b)
  have hT : T ⊆ S ×ˢ (Finset.univ : Finset (Fin m)) := by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩,
      Finset.mem_univ _⟩
  have hN : (Finset.univ.filter (fun y : B × Fin n =>
      ∃ x ∈ T, R x.1 y.1)) = N ×ˢ Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      and_true, N, S, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hr⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, hr⟩
    · rintro ⟨a, ⟨x, hx, hxa⟩, hr⟩
      exact ⟨x, hx, hxa ▸ hr⟩
  calc
    T.card ≤ (S ×ˢ (Finset.univ : Finset (Fin m))).card := Finset.card_le_card hT
    _ = m * S.card := by simp [Nat.mul_comm]
    _ ≤ n * N.card := h S
    _ = (Finset.univ.filter (fun y : B × Fin n => ∃ x ∈ T, R x.1 y.1)).card := by
      rw [hN]
      simp [Nat.mul_comm]

/-- A balanced incidence relation has an exact rational allocation: every element
of `A` gets `card B` slots, while each element of `B` supplies `card A` slots. -/
theorem exists_balanced_allocation
    {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop)
    (h : ∀ S : Finset A,
      Fintype.card B * S.card ≤
        Fintype.card A * (Finset.univ.filter (fun b => ∃ a ∈ S, R a b)).card) :
    ∃ e : A × Fin (Fintype.card B) ≃ B × Fin (Fintype.card A),
      ∀ x, R x.1 (e x).1 := by
  classical
  obtain ⟨f, hf, hR⟩ := exists_capacity_injection R (Fintype.card B) (Fintype.card A) h
  have hcard : Fintype.card (A × Fin (Fintype.card B)) =
      Fintype.card (B × Fin (Fintype.card A)) := by simp [Nat.mul_comm]
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩ |>.2
  exact ⟨Equiv.ofBijective f ⟨hf, hsurj⟩, hR⟩

/-- The same Hall condition gives rational weights supported on the relation,
with row sum `card B / card A` and column sum one. -/
theorem exists_fractional_allocation
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (R : A → B → Prop)
    (h : ∀ S : Finset A,
      Fintype.card B * S.card ≤
        Fintype.card A * (Finset.univ.filter (fun b => ∃ a ∈ S, R a b)).card) :
    ∃ w : A → B → ℚ,
      (∀ a b, 0 ≤ w a b) ∧
      (∀ a b, ¬ R a b → w a b = 0) ∧
      (∀ a, ∑ b, w a b = (Fintype.card B : ℚ) / Fintype.card A) ∧
      (∀ b, ∑ a, w a b = 1) := by
  classical
  obtain ⟨e, hR⟩ := exists_balanced_allocation R h
  have ha : (Fintype.card A : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  let w : A → B → ℚ := fun a b =>
    ∑ i : Fin (Fintype.card B),
      if (e (a, i)).1 = b then (Fintype.card A : ℚ)⁻¹ else 0
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro a b
    apply Finset.sum_nonneg
    intro i hi
    split_ifs <;> positivity
  · intro a b hab
    apply Finset.sum_eq_zero
    intro i hi
    have hn : (e (a, i)).1 ≠ b := by
      intro heq
      apply hab
      simpa only [heq] using hR (a, i)
    simp [hn]
  · intro a
    dsimp [w]
    rw [Finset.sum_comm]
    simp [div_eq_mul_inv]
  · intro b
    change (∑ a, ∑ i : Fin (Fintype.card B),
      if (e (a, i)).1 = b then (Fintype.card A : ℚ)⁻¹ else 0) = 1
    rw [← Fintype.sum_prod_type']
    change (∑ x, (fun y : B × Fin (Fintype.card A) =>
      if y.1 = b then (Fintype.card A : ℚ)⁻¹ else 0) (e x)) = 1
    rw [e.sum_comp (fun y : B × Fin (Fintype.card A) =>
      if y.1 = b then (Fintype.card A : ℚ)⁻¹ else 0)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [ha]

/-- Fractional allocations imply the Hall inequalities from which they were built. -/
theorem hall_inequalities_of_fractional_allocation
    {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) (w : A → B → ℚ) (ρ : ℚ)
    (hw : ∀ a b, 0 ≤ w a b)
    (hsupport : ∀ a b, ¬ R a b → w a b = 0)
    (hrow : ∀ a, ∑ b, w a b = ρ)
    (hcol : ∀ b, ∑ a, w a b = 1) :
    ∀ S : Finset A,
      ρ * S.card ≤ ((Finset.univ.filter (fun b => ∃ a ∈ S, R a b)).card : ℚ) := by
  classical
  intro S
  let N : Finset B := Finset.univ.filter (fun b => ∃ a ∈ S, R a b)
  have hrow' (a : A) (ha : a ∈ S) : ∑ b ∈ N, w a b = ρ := by
    rw [← hrow a]
    apply Finset.sum_subset (Finset.subset_univ N)
    intro b hb hbn
    apply hsupport
    intro hr
    apply hbn
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, a, ha, hr⟩
  calc
    ρ * S.card = ∑ a ∈ S, ∑ b ∈ N, w a b := by
      have heq : (∑ a ∈ S, ∑ b ∈ N, w a b) = ∑ _a ∈ S, ρ :=
        Finset.sum_congr rfl (fun a ha => hrow' a ha)
      rw [heq]
      simp [mul_comm]
    _ = ∑ b ∈ N, ∑ a ∈ S, w a b := Finset.sum_comm
    _ ≤ ∑ b ∈ N, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro b hb
      rw [← hcol b]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun a ha hna => hw a b)
    _ = (N.card : ℚ) := by simp

end Erdos571

