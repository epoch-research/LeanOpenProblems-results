import FormalConjecturesUtil

/-!
# Basic Reductions for Erdős Problem 52

Reduction from `Finset ℤ` to positive natural numbers `Finset ℕ` and multiplicity lower bounds
for sumsets and product sets.
-/

open scoped Pointwise

namespace Erdos52

/-- Multiplicity bound: if every fiber of `f : α × β → γ` on `X ×ˢ Y` has size at most `M`,
then `X.card * Y.card ≤ ((X ×ˢ Y).image f).card * M`. -/
lemma card_mul_le_card_image_mul_of_fiber_le {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (X : Finset α) (Y : Finset β) (f : α × β → γ) (M : ℕ)
    (hM : ∀ z ∈ (X ×ˢ Y).image f, ((X ×ˢ Y).filter (fun p => f p = z)).card ≤ M) :
    X.card * Y.card ≤ ((X ×ˢ Y).image f).card * M := by
  calc
    X.card * Y.card = (X ×ˢ Y).card := (Finset.card_product X Y).symm
    _ = ∑ z ∈ (X ×ˢ Y).image f, ((X ×ˢ Y).filter (fun p => f p = z)).card := by
      exact Finset.card_eq_sum_card_image f (X ×ˢ Y)
    _ ≤ ∑ _z ∈ (X ×ˢ Y).image f, M := Finset.sum_le_sum hM
    _ = ((X ×ˢ Y).image f).card * M := by simp

/-- Multiplicity lower bound for product sets `X * Y`. -/
lemma card_mul_le_card_mul_of_fiber_le {α : Type*} [DecidableEq α] [Mul α]
    (X Y : Finset α) (M : ℕ)
    (hM : ∀ z ∈ X * Y, ((X ×ˢ Y).filter (fun p => p.1 * p.2 = z)).card ≤ M) :
    X.card * Y.card ≤ (X * Y).card * M := by
  have himg : (X ×ˢ Y).image (fun p => p.1 * p.2) = X * Y := by
    ext z
    simp [Finset.mem_mul, Prod.exists, and_assoc]
  rw [← himg] at hM ⊢
  exact card_mul_le_card_image_mul_of_fiber_le X Y (fun p => p.1 * p.2) M hM

/-- Multiplicity lower bound for sumsets `X + Y`. -/
lemma card_mul_le_card_add_of_fiber_le {α : Type*} [DecidableEq α] [Add α]
    (X Y : Finset α) (M : ℕ)
    (hM : ∀ z ∈ X + Y, ((X ×ˢ Y).filter (fun p => p.1 + p.2 = z)).card ≤ M) :
    X.card * Y.card ≤ (X + Y).card * M := by
  have himg : (X ×ˢ Y).image (fun p => p.1 + p.2) = X + Y := by
    ext z
    simp [Finset.mem_add, Prod.exists, and_assoc]
  rw [← himg] at hM ⊢
  exact card_mul_le_card_image_mul_of_fiber_le X Y (fun p => p.1 + p.2) M hM

/-- Every finite subset `A : Finset ℤ` contains a subset reflected/projected to `B : Finset ℕ`
consisting of positive natural numbers such that `A.card ≤ 2 * B.card + 1`,
`(B + B).card ≤ (A + A).card`, and `(B * B).card ≤ (A * A).card`. -/
lemma exists_pos_nat_subset (A : Finset ℤ) :
    ∃ B : Finset ℕ, (∀ b ∈ B, 0 < b) ∧
      A.card ≤ 2 * B.card + 1 ∧
      (B + B).card ≤ (A + A).card ∧
      (B * B).card ≤ (A * A).card := by
  let A_pos := A.filter (fun x => 0 < x)
  let A_neg := A.filter (fun x => x < 0)
  have h_sub : A ⊆ A_pos ∪ A_neg ∪ {0} := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, A_pos, A_neg]
    rcases lt_trichotomy 0 x with hpos | rfl | hneg
    · exact Or.inl (Or.inl ⟨hx, hpos⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨hx, hneg⟩)
  have h_card : A.card ≤ A_pos.card + A_neg.card + 1 := by
    calc
      A.card ≤ (A_pos ∪ A_neg ∪ {0}).card := Finset.card_le_card h_sub
      _ ≤ (A_pos ∪ A_neg).card + ({0} : Finset ℤ).card := Finset.card_union_le _ _
      _ ≤ A_pos.card + A_neg.card + 1 := by
        rw [Finset.card_singleton]
        gcongr
        exact Finset.card_union_le _ _
  by_cases h_cmp : A_neg.card ≤ A_pos.card
  · refine ⟨A_pos.image Int.toNat, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
      have hx' : 0 < x := (Finset.mem_filter.mp hx).2
      omega
    · have h_inj : Set.InjOn Int.toNat (A_pos : Set ℤ) := by
        intro x hx y hy hxy
        have hx' : 0 < x := (Finset.mem_filter.mp hx).2
        have hy' : 0 < y := (Finset.mem_filter.mp hy).2
        omega
      rw [Finset.card_image_of_injOn h_inj]
      omega
    · have h_emb : ((A_pos.image Int.toNat + A_pos.image Int.toNat).image (Nat.cast : ℕ → ℤ)) ⊆
          A + A := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
        rcases Finset.mem_add.mp hs with ⟨a, ha, b, hb, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        have hx1 := (Finset.mem_filter.mp hx).1
        have hx2 := (Finset.mem_filter.mp hx).2
        have hy1 := (Finset.mem_filter.mp hy).1
        have hy2 := (Finset.mem_filter.mp hy).2
        rw [Nat.cast_add, Int.toNat_of_nonneg hx2.le, Int.toNat_of_nonneg hy2.le]
        exact Finset.add_mem_add hx1 hy1
      calc
        (A_pos.image Int.toNat + A_pos.image Int.toNat).card
          = ((A_pos.image Int.toNat + A_pos.image Int.toNat).image (Nat.cast : ℕ → ℤ)).card := by
            rw [Finset.card_image_of_injective _ Nat.cast_injective]
        _ ≤ (A + A).card := Finset.card_le_card h_emb
    · have h_emb : ((A_pos.image Int.toNat * A_pos.image Int.toNat).image (Nat.cast : ℕ → ℤ)) ⊆
          A * A := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
        rcases Finset.mem_mul.mp hs with ⟨a, ha, b, hb, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        have hx1 := (Finset.mem_filter.mp hx).1
        have hx2 := (Finset.mem_filter.mp hx).2
        have hy1 := (Finset.mem_filter.mp hy).1
        have hy2 := (Finset.mem_filter.mp hy).2
        rw [Nat.cast_mul, Int.toNat_of_nonneg hx2.le, Int.toNat_of_nonneg hy2.le]
        exact Finset.mul_mem_mul hx1 hy1
      calc
        (A_pos.image Int.toNat * A_pos.image Int.toNat).card
          = ((A_pos.image Int.toNat * A_pos.image Int.toNat).image (Nat.cast : ℕ → ℤ)).card := by
            rw [Finset.card_image_of_injective _ Nat.cast_injective]
        _ ≤ (A * A).card := Finset.card_le_card h_emb
  · let fneg : ℤ → ℕ := fun x => (-x).toNat
    refine ⟨A_neg.image fneg, ?_, ?_, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_image.mp hb with ⟨x, hx, rfl⟩
      have hx' : x < 0 := (Finset.mem_filter.mp hx).2
      dsimp [fneg]
      omega
    · have h_inj : Set.InjOn fneg (A_neg : Set ℤ) := by
        intro x hx y hy hxy
        have hx' : x < 0 := (Finset.mem_filter.mp hx).2
        have hy' : y < 0 := (Finset.mem_filter.mp hy).2
        dsimp [fneg] at hxy
        omega
      rw [Finset.card_image_of_injOn h_inj]
      omega
    · let gneg : ℕ → ℤ := fun n => -(n : ℤ)
      have hg_inj : Function.Injective gneg := by
        intro a b hab
        dsimp [gneg] at hab
        omega
      have h_emb : ((A_neg.image fneg + A_neg.image fneg).image gneg) ⊆ A + A := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
        rcases Finset.mem_add.mp hs with ⟨a, ha, b, hb, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        have hx1 := (Finset.mem_filter.mp hx).1
        have hx2 := (Finset.mem_filter.mp hx).2
        have hy1 := (Finset.mem_filter.mp hy).1
        have hy2 := (Finset.mem_filter.mp hy).2
        have h_eq : gneg (fneg x + fneg y) = x + y := by
          dsimp [gneg, fneg]
          omega
        rw [h_eq]
        exact Finset.add_mem_add hx1 hy1
      calc
        (A_neg.image fneg + A_neg.image fneg).card
          = ((A_neg.image fneg + A_neg.image fneg).image gneg).card := by
            rw [Finset.card_image_of_injective _ hg_inj]
        _ ≤ (A + A).card := Finset.card_le_card h_emb
    · have h_emb : ((A_neg.image fneg * A_neg.image fneg).image (Nat.cast : ℕ → ℤ)) ⊆
          A * A := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
        rcases Finset.mem_mul.mp hs with ⟨a, ha, b, hb, rfl⟩
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        have hx1 := (Finset.mem_filter.mp hx).1
        have hx2 := (Finset.mem_filter.mp hx).2
        have hy1 := (Finset.mem_filter.mp hy).1
        have hy2 := (Finset.mem_filter.mp hy).2
        have h_eq : ((fneg x * fneg y : ℕ) : ℤ) = x * y := by
          rw [Nat.cast_mul]
          dsimp [fneg]
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
          ring
        rw [h_eq]
        exact Finset.mul_mem_mul hx1 hy1
      calc
        (A_neg.image fneg * A_neg.image fneg).card
          = ((A_neg.image fneg * A_neg.image fneg).image (Nat.cast : ℕ → ℤ)).card := by
            rw [Finset.card_image_of_injective _ Nat.cast_injective]
        _ ≤ (A * A).card := Finset.card_le_card h_emb

end Erdos52
