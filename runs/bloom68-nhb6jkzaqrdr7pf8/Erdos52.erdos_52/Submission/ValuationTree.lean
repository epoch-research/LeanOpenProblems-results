import FormalConjecturesUtil
import Submission.BasicReductions
import Submission.DivisorBound
import Submission.ModularDisjointness

/-!
# Valuation Tree & High-Divisor Reductions for Erdős Problem 52

Combines the integer-to-positive-natural reduction (`BasicReductions`), the unconditional
low-divisor product bound (`DivisorBound`), and the high-divisor / modular disjointness
machinery (`ModularDisjointness`).
-/

open scoped Pointwise

namespace Erdos52

/-- If `B_low = B.filter (fun b => b.divisors.card ≤ ⌊(B.card : ℝ) ^ (ε / 2)⌋₊)` has
`B.card ≤ 2 * B_low.card`, then `((B * B).card : ℝ) ≥ (1 / 4) * (B.card : ℝ) ^ (2 - ε)`. -/
theorem card_mul_ge_of_low_divisors {ε : ℝ}
    (B : Finset ℕ) (hpos : ∀ b ∈ B, 0 < b) (hB : 1 ≤ B.card)
    (hlow : B.card ≤ 2 * (B.filter (fun b => b.divisors.card ≤ ⌊(B.card : ℝ) ^ (ε / 2)⌋₊)).card) :
    ((B * B).card : ℝ) ≥ (1 / 4 : ℝ) * (B.card : ℝ) ^ (2 - ε) := by
  let D := ⌊(B.card : ℝ) ^ (ε / 2)⌋₊
  let B_low := B.filter (fun b => b.divisors.card ≤ D)
  have hpos_low : ∀ b ∈ B_low, 0 < b := fun b hb => hpos b (Finset.mem_filter.mp hb).1
  have hD_low : ∀ b ∈ B_low, b.divisors.card ≤ D := fun b hb => (Finset.mem_filter.mp hb).2
  have h_sq_nat : B_low.card * B_low.card ≤ (B_low * B_low).card * (D * D) :=
    card_sq_le_card_mul_mul_divisors_sq B_low D hpos_low hD_low
  have h_sub_mul : (B_low * B_low).card ≤ (B * B).card :=
    Finset.card_le_card (Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have h_sq_nat' : B_low.card * B_low.card ≤ (B * B).card * (D * D) :=
    h_sq_nat.trans (Nat.mul_le_mul_right (D * D) h_sub_mul)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB
  have hD_le : (D : ℝ) ≤ (B.card : ℝ) ^ (ε / 2) :=
    Nat.floor_le (Real.rpow_nonneg hB_pos.le (ε / 2))
  have hD_sq_le : (D : ℝ) * (D : ℝ) ≤ (B.card : ℝ) ^ ε := by
    calc
      (D : ℝ) * (D : ℝ) ≤ (B.card : ℝ) ^ (ε / 2) * (B.card : ℝ) ^ (ε / 2) :=
        mul_self_le_mul_self (Nat.cast_nonneg D) hD_le
      _ = (B.card : ℝ) ^ (ε / 2 + ε / 2) := (Real.rpow_add hB_pos (ε / 2) (ε / 2)).symm
      _ = (B.card : ℝ) ^ ε := by ring_nf
  have h_sq_real : ((B_low.card : ℝ) * (B_low.card : ℝ)) ≤ ((B * B).card : ℝ) * (B.card : ℝ) ^ ε := by
    calc
      (B_low.card : ℝ) * (B_low.card : ℝ) ≤ ((B * B).card : ℝ) * ((D : ℝ) * (D : ℝ)) := by
        exact_mod_cast h_sq_nat'
      _ ≤ ((B * B).card : ℝ) * (B.card : ℝ) ^ ε := by
        gcongr
  have h_half : (B.card : ℝ) ≤ 2 * (B_low.card : ℝ) := by exact_mod_cast hlow
  have h_quarter : (1 / 4 : ℝ) * ((B.card : ℝ) * (B.card : ℝ)) ≤ (B_low.card : ℝ) * (B_low.card : ℝ) := by
    nlinarith
  have h_main : (1 / 4 : ℝ) * (B.card : ℝ) ^ (2 : ℝ) ≤ ((B * B).card : ℝ) * (B.card : ℝ) ^ ε := by
    have h2 : (B.card : ℝ) ^ (2 : ℝ) = (B.card : ℝ) * (B.card : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [h2]
    exact h_quarter.trans h_sq_real
  have h_rpow_pos : 0 < (B.card : ℝ) ^ ε := Real.rpow_pos_of_pos hB_pos ε
  have h_split : (B.card : ℝ) ^ (2 : ℝ) = (B.card : ℝ) ^ (2 - ε) * (B.card : ℝ) ^ ε := by
    rw [← Real.rpow_add hB_pos]
    ring_nf
  rw [h_split] at h_main
  nlinarith

/-- Scale-invariant version of `card_sq_le_card_mul_mul_divisors_sq` using internal GCD-divisor
counts `(A.image (fun x => Nat.gcd x a)).card ≤ D`. -/
theorem card_sq_le_card_mul_mul_gcd_sq (A : Finset ℕ) (D : ℕ)
    (hpos : ∀ a ∈ A, 0 < a) (hD : ∀ a ∈ A, (A.image (fun x => Nat.gcd x a)).card ≤ D) :
    A.card * A.card ≤ (A * A).card * (D * D) := by
  refine card_mul_le_card_mul_of_fiber_le A A (D * D) fun z hz => ?_
  rcases Finset.mem_mul.mp hz with ⟨a, ha, b, hb, rfl⟩
  exact (mul_fiber_le_card_gcd_mul_card_gcd A hpos a b ha hb).trans
    (Nat.mul_le_mul (hD a ha) (hD b hb))

/-- Scale-invariant low-GCD-divisor product set theorem: if at least half the elements `b ∈ B`
have `(B.image (fun x => Nat.gcd x b)).card ≤ ⌊(B.card : ℝ) ^ (ε / 2)⌋₊`, then
`((B * B).card : ℝ) ≥ (1 / 4) * (B.card : ℝ) ^ (2 - ε)`. -/
theorem card_mul_ge_of_low_gcd_divisors {ε : ℝ}
    (B : Finset ℕ) (hpos : ∀ b ∈ B, 0 < b) (hB : 1 ≤ B.card)
    (hlow : B.card ≤ 2 * (B.filter (fun b =>
      (B.image (fun x => Nat.gcd x b)).card ≤ ⌊(B.card : ℝ) ^ (ε / 2)⌋₊)).card) :
    ((B * B).card : ℝ) ≥ (1 / 4 : ℝ) * (B.card : ℝ) ^ (2 - ε) := by
  let D := ⌊(B.card : ℝ) ^ (ε / 2)⌋₊
  let B_low := B.filter (fun b => (B.image (fun x => Nat.gcd x b)).card ≤ D)
  have hpos_low : ∀ b ∈ B_low, 0 < b := fun b hb => hpos b (Finset.mem_filter.mp hb).1
  have hD_low : ∀ b ∈ B_low, (B_low.image (fun x => Nat.gcd x b)).card ≤ D := by
    intro b hb
    have h_sub : B_low.image (fun x => Nat.gcd x b) ⊆ B.image (fun x => Nat.gcd x b) :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    exact (Finset.card_le_card h_sub).trans (Finset.mem_filter.mp hb).2
  have h_sq_nat : B_low.card * B_low.card ≤ (B_low * B_low).card * (D * D) :=
    card_sq_le_card_mul_mul_gcd_sq B_low D hpos_low hD_low
  have h_sub_mul : (B_low * B_low).card ≤ (B * B).card :=
    Finset.card_le_card (Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have h_sq_nat' : B_low.card * B_low.card ≤ (B * B).card * (D * D) :=
    h_sq_nat.trans (Nat.mul_le_mul_right (D * D) h_sub_mul)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB
  have hD_le : (D : ℝ) ≤ (B.card : ℝ) ^ (ε / 2) :=
    Nat.floor_le (Real.rpow_nonneg hB_pos.le (ε / 2))
  have hD_sq_le : (D : ℝ) * (D : ℝ) ≤ (B.card : ℝ) ^ ε := by
    calc
      (D : ℝ) * (D : ℝ) ≤ (B.card : ℝ) ^ (ε / 2) * (B.card : ℝ) ^ (ε / 2) :=
        mul_self_le_mul_self (Nat.cast_nonneg D) hD_le
      _ = (B.card : ℝ) ^ (ε / 2 + ε / 2) := (Real.rpow_add hB_pos (ε / 2) (ε / 2)).symm
      _ = (B.card : ℝ) ^ ε := by ring_nf
  have h_sq_real : ((B_low.card : ℝ) * (B_low.card : ℝ)) ≤ ((B * B).card : ℝ) * (B.card : ℝ) ^ ε := by
    calc
      (B_low.card : ℝ) * (B_low.card : ℝ) ≤ ((B * B).card : ℝ) * ((D : ℝ) * (D : ℝ)) := by
        exact_mod_cast h_sq_nat'
      _ ≤ ((B * B).card : ℝ) * (B.card : ℝ) ^ ε := by
        gcongr
  have h_half : (B.card : ℝ) ≤ 2 * (B_low.card : ℝ) := by exact_mod_cast hlow
  have h_quarter : (1 / 4 : ℝ) * ((B.card : ℝ) * (B.card : ℝ)) ≤ (B_low.card : ℝ) * (B_low.card : ℝ) := by
    nlinarith
  have h_main : (1 / 4 : ℝ) * (B.card : ℝ) ^ (2 : ℝ) ≤ ((B * B).card : ℝ) * (B.card : ℝ) ^ ε := by
    have h2 : (B.card : ℝ) ^ (2 : ℝ) = (B.card : ℝ) * (B.card : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [h2]
    exact h_quarter.trans h_sq_real
  have h_rpow_pos : 0 < (B.card : ℝ) ^ ε := Real.rpow_pos_of_pos hB_pos ε
  have h_split : (B.card : ℝ) ^ (2 : ℝ) = (B.card : ℝ) ^ (2 - ε) * (B.card : ℝ) ^ ε := by
    rw [← Real.rpow_add hB_pos]
    ring_nf
  rw [h_split] at h_main
  nlinarith

/-- If the first branch of `kcore_dichotomy` holds on `B ×ˢ B` with `K = ⌊(B.card : ℝ) ^ ε⌋₊`,
then `(max (B + B).card (B * B).card : ℝ) ≥ (1 / 2) * (B.card : ℝ) ^ (2 - ε)`. -/
theorem max_card_ge_of_kcore_left {ε : ℝ}
    (B : Finset ℕ) (hB : 1 ≤ B.card)
    (hleft : (B ×ˢ B).card ≤
      (((B ×ˢ B).image (fun p => p.1 + p.2)).card +
        ((B ×ˢ B).image (fun p => p.1 * p.2)).card) * ⌊(B.card : ℝ) ^ ε⌋₊) :
    (max (B + B).card (B * B).card : ℝ) ≥ (1 / 2 : ℝ) * (B.card : ℝ) ^ (2 - ε) := by
  let K := ⌊(B.card : ℝ) ^ ε⌋₊
  have h_add_sub : (B ×ˢ B).image (fun p => p.1 + p.2) ⊆ B + B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact Finset.add_mem_add ha hb
  have h_mul_sub : (B ×ˢ B).image (fun p => p.1 * p.2) ⊆ B * B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    exact Finset.mul_mem_mul ha hb
  have h_add_le : ((B ×ˢ B).image (fun p => p.1 + p.2)).card ≤ (B + B).card :=
    Finset.card_le_card h_add_sub
  have h_mul_le : ((B ×ˢ B).image (fun p => p.1 * p.2)).card ≤ (B * B).card :=
    Finset.card_le_card h_mul_sub
  have h_sum_le : ((B ×ˢ B).image (fun p => p.1 + p.2)).card +
      ((B ×ˢ B).image (fun p => p.1 * p.2)).card ≤ 2 * max (B + B).card (B * B).card := by
    have h1 : (B + B).card ≤ max (B + B).card (B * B).card := le_max_left _ _
    have h2 : (B * B).card ≤ max (B + B).card (B * B).card := le_max_right _ _
    omega
  have h_nat : B.card * B.card ≤ 2 * max (B + B).card (B * B).card * K := by
    calc
      B.card * B.card = (B ×ˢ B).card := (Finset.card_product B B).symm
      _ ≤ (((B ×ˢ B).image (fun p => p.1 + p.2)).card +
            ((B ×ˢ B).image (fun p => p.1 * p.2)).card) * K := hleft
      _ ≤ (2 * max (B + B).card (B * B).card) * K := Nat.mul_le_mul_right K h_sum_le
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB
  have hK_le : (K : ℝ) ≤ (B.card : ℝ) ^ ε :=
    Nat.floor_le (Real.rpow_nonneg hB_pos.le ε)
  have h_real : (B.card : ℝ) * (B.card : ℝ) ≤
      2 * (max (B + B).card (B * B).card : ℝ) * (B.card : ℝ) ^ ε := by
    calc
      (B.card : ℝ) * (B.card : ℝ) ≤ 2 * (max (B + B).card (B * B).card : ℝ) * (K : ℝ) := by
        exact_mod_cast h_nat
      _ ≤ 2 * (max (B + B).card (B * B).card : ℝ) * (B.card : ℝ) ^ ε := by
        gcongr
  have h2 : (B.card : ℝ) ^ (2 : ℝ) = (B.card : ℝ) * (B.card : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have h_split : (B.card : ℝ) ^ (2 : ℝ) = (B.card : ℝ) ^ (2 - ε) * (B.card : ℝ) ^ ε := by
    rw [← Real.rpow_add hB_pos]
    ring_nf
  have h_rpow_pos : 0 < (B.card : ℝ) ^ ε := Real.rpow_pos_of_pos hB_pos ε
  rw [← h2, h_split] at h_real
  nlinarith

/-- Universal GCD-Multiple Additive Lower Bound: for any `B : Finset ℕ` and any divisor `d₀ : ℕ`,
`(B.image (fun x => Nat.gcd x d₀)).card * (B.filter (fun y => d₀ ∣ y)).card ≤ (B + B).card`. -/
theorem card_gcd_mul_card_dvd_le_card_add (B : Finset ℕ) (d₀ : ℕ) :
    (B.image (fun x => Nat.gcd x d₀)).card * (B.filter (fun y => d₀ ∣ y)).card ≤ (B + B).card := by
  let Y := B.filter (fun y => d₀ ∣ y)
  let G := B.image (fun x => Nat.gcd x d₀)
  let S : ℕ → Finset ℕ := fun d => (B.filter (fun x => Nat.gcd x d₀ = d)) + Y
  have h_gcd_add : ∀ x y : ℕ, d₀ ∣ y → Nat.gcd (x + y) d₀ = Nat.gcd x d₀ := by
    intro x y hy
    refine Nat.dvd_antisymm ?_ ?_
    · have h1 : Nat.gcd (x + y) d₀ ∣ x + y := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (x + y) d₀ ∣ d₀ := Nat.gcd_dvd_right _ _
      exact Nat.dvd_gcd ((Nat.dvd_add_left (dvd_trans h2 hy)).mp h1) h2
    · have h1 : Nat.gcd x d₀ ∣ x := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd x d₀ ∣ d₀ := Nat.gcd_dvd_right _ _
      exact Nat.dvd_gcd (Nat.dvd_add h1 (dvd_trans h2 hy)) h2
  have h_sig : ∀ d ∈ G, ∀ z ∈ S d, Nat.gcd z d₀ = d := by
    intro d _ z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rw [h_gcd_add x y (Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hx).2]
  have h_disj : Set.PairwiseDisjoint (G : Set ℕ) S := by
    intro d₁ hd₁ d₂ hd₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    exact (h_sig d₁ hd₁ z hz₁).symm.trans (h_sig d₂ hd₂ z hz₂)
  have h_sub : G.biUnion S ⊆ B + B := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨d, _, hzd⟩
    exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzd
  have h_le : ∀ d ∈ G, Y.card ≤ (S d).card := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨x₀, hx₀B, rfl⟩
    have hx₀ : x₀ ∈ B.filter (fun x => Nat.gcd x d₀ = Nat.gcd x₀ d₀) :=
      Finset.mem_filter.mpr ⟨hx₀B, rfl⟩
    have h_img_sub : Y.image (fun y => x₀ + y) ⊆ S (Nat.gcd x₀ d₀) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact Finset.add_mem_add hx₀ hy
    have h_inj : Set.InjOn (fun y => x₀ + y) (Y : Set ℕ) := by
      intro y₁ _ y₂ _ heq
      dsimp at heq
      omega
    rw [← Finset.card_image_of_injOn h_inj]
    exact Finset.card_le_card h_img_sub
  calc
    G.card * Y.card = ∑ _d ∈ G, Y.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ d ∈ G, (S d).card := Finset.sum_le_sum h_le
    _ = (G.biUnion S).card := (Finset.card_biUnion h_disj).symm
    _ ≤ (B + B).card := Finset.card_le_card h_sub

/-- Universal Residue-Class Additive Lower Bound: for any `B : Finset ℕ`, `M > 0`, and `c₀ : ℕ`,
`(B.image (fun x => x % M)).card * (B.filter (fun y => y % M = c₀ % M)).card ≤ (B + B).card`. -/
theorem card_mod_mul_card_filter_mod_le_card_add (B : Finset ℕ) (M c₀ : ℕ) (hM : 0 < M) :
    (B.image (fun x => x % M)).card * (B.filter (fun y => y % M = c₀ % M)).card ≤ (B + B).card := by
  let Y := B.filter (fun y => y % M = c₀ % M)
  let I := B.image (fun x => x % M)
  let S : ℕ → Finset ℕ := fun c => (B.filter (fun x => x % M = c)) + Y
  have hI_sub : I ⊆ Finset.range M := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt x hM)
  have h_le : ∀ c ∈ I, Y.card ≤ (S c).card := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x₀, hx₀B, rfl⟩
    have hx₀ : x₀ ∈ B.filter (fun x => x % M = x₀ % M) :=
      Finset.mem_filter.mpr ⟨hx₀B, rfl⟩
    have h_img_sub : Y.image (fun y => x₀ + y) ⊆ S (x₀ % M) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact Finset.add_mem_add hx₀ hy
    have h_inj : Set.InjOn (fun y => x₀ + y) (Y : Set ℕ) := by
      intro y₁ _ y₂ _ heq
      dsimp at heq
      omega
    rw [← Finset.card_image_of_injOn h_inj]
    exact Finset.card_le_card h_img_sub
  have h_disj := sum_card_add_ge_of_mod_eq_right B Y M c₀ (fun y hy => (Finset.mem_filter.mp hy).2)
  have h_BY_le : (B + Y).card ≤ (B + B).card :=
    Finset.card_le_card (Finset.add_subset_add (Finset.Subset.refl B) (Finset.filter_subset _ _))
  calc
    I.card * Y.card = ∑ _c ∈ I, Y.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ I, (S c).card := Finset.sum_le_sum h_le
    _ ≤ ∑ c ∈ Finset.range M, (S c).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hI_sub (fun _ _ _ => Nat.zero_le _)
    _ ≤ (B + Y).card := h_disj
    _ ≤ (B + B).card := h_BY_le

/-- Universal Smooth-GCD Multiplicative Lower Bound: for any `B : Finset ℕ` with
`∀ y ∈ B, 0 < y ∧ y < 2 ^ m` and any `a d₀ : ℕ` (`0 < d₀`),
`(B.image (fun x => Nat.gcd x (a ^ m))).card * (B.filter (fun y => Nat.gcd y (a ^ m) = d₀)).card ≤ (B * B).card`. -/
theorem card_gcd_pow_mul_card_filter_le_card_mul (B : Finset ℕ) (a m d₀ : ℕ) (hd₀ : 0 < d₀)
    (hB : ∀ y ∈ B, 0 < y ∧ y < 2 ^ m) :
    (B.image (fun x => Nat.gcd x (a ^ m))).card *
      (B.filter (fun y => Nat.gcd y (a ^ m) = d₀)).card ≤ (B * B).card := by
  let Y := B.filter (fun y => Nat.gcd y (a ^ m) = d₀)
  let G := B.image (fun x => Nat.gcd x (a ^ m))
  let S : ℕ → Finset ℕ := fun d => (B.filter (fun x => Nat.gcd x (a ^ m) = d)) * Y
  have h_le : ∀ d ∈ G, Y.card ≤ (S d).card := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨x₀, hx₀B, rfl⟩
    have hx₀_pos : 0 < x₀ := (hB x₀ hx₀B).1
    have hx₀ : x₀ ∈ B.filter (fun x => Nat.gcd x (a ^ m) = Nat.gcd x₀ (a ^ m)) :=
      Finset.mem_filter.mpr ⟨hx₀B, rfl⟩
    have h_img_sub : Y.image (fun y => x₀ * y) ⊆ S (Nat.gcd x₀ (a ^ m)) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact Finset.mul_mem_mul hx₀ hy
    have h_inj : Set.InjOn (fun y => x₀ * y) (Y : Set ℕ) := by
      intro y₁ _ y₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hx₀_pos heq
    rw [← Finset.card_image_of_injOn h_inj]
    exact Finset.card_le_card h_img_sub
  calc
    G.card * Y.card = ∑ _d ∈ G, Y.card := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ d ∈ G, (S d).card := Finset.sum_le_sum h_le
    _ ≤ (B * B).card := sum_card_mul_ge_of_gcd_pow_mode B a m d₀ hd₀ hB

/-- Equation B Product-Set Disjointness along a fixed GCD row `g₀ = gcd(d_x, d_y)`:
for any `B : Finset ℕ` and `b d_y g₀ : ℕ` (`0 < d_y`), over the divisor slice
`D_g = (B.image (fun x => Nat.gcd x b)).filter (fun d_x => Nat.gcd d_x d_y = g₀)`,
the product sets `(B.filter (fun x => Nat.gcd x b = d_x)) * (B.filter (fun y => Nat.gcd y b = d_y))`
are pairwise disjoint subsets of `B * B`. -/
theorem sum_card_mul_ge_of_eq_gcd_gcd (B : Finset ℕ) (b d_y g₀ : ℕ) (hd_y : 0 < d_y) :
    ∑ d_x ∈ (B.image (fun x => Nat.gcd x b)).filter (fun d_x => Nat.gcd d_x d_y = g₀),
      ((B.filter (fun x => Nat.gcd x b = d_x)) *
        (B.filter (fun y => Nat.gcd y b = d_y))).card ≤ (B * B).card := by
  let Y := B.filter (fun y => Nat.gcd y b = d_y)
  let D_g := (B.image (fun x => Nat.gcd x b)).filter (fun d_x => Nat.gcd d_x d_y = g₀)
  let S : ℕ → Finset ℕ := fun d_x => (B.filter (fun x => Nat.gcd x b = d_x)) * Y
  have h_sig : ∀ d_x ∈ D_g, ∀ z ∈ S d_x, Nat.gcd z (g₀ * b) = d_x * d_y := by
    intro d_x hd_x z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hdx : Nat.gcd x b = d_x := (Finset.mem_filter.mp hx).2
    have hdy : Nat.gcd y b = d_y := (Finset.mem_filter.mp hy).2
    have hg₀ : Nat.gcd d_x d_y = g₀ := (Finset.mem_filter.mp hd_x).2
    have h_eqB := gcd_mul_gcd_mul_eq_gcd_mul_gcd x y b
    rw [hdx, hdy, hg₀] at h_eqB
    exact h_eqB
  have h_disj : Set.PairwiseDisjoint (D_g : Set ℕ) S := by
    intro d₁ hd₁ d₂ hd₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have heq : d₁ * d_y = d₂ * d_y := (h_sig d₁ hd₁ z hz₁).symm.trans (h_sig d₂ hd₂ z hz₂)
    exact Nat.eq_of_mul_eq_mul_right hd_y heq
  have h_sub : D_g.biUnion S ⊆ B * B := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨d_x, _, hzd⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzd
  calc
    ∑ d_x ∈ D_g, (S d_x).card = (D_g.biUnion S).card := (Finset.card_biUnion h_disj).symm
    _ ≤ (B * B).card := Finset.card_le_card h_sub

/-- Combined Equation A + B GCD-Fiber Multiplicative-Additive Inequality:
for any `B : Finset ℕ` (`∀ x ∈ B, 0 < x`) and any `b d_y : ℕ`,
`(B.image (fun x => Nat.gcd x b)).card * (B.filter (fun y => Nat.gcd y b = d_y)).card ^ 2 ≤
  (B + B).card * (B * B).card`. -/
theorem card_gcd_mul_card_filter_sq_le_card_add_mul_card_mul (B : Finset ℕ)
    (hpos : ∀ x ∈ B, 0 < x) (b d_y : ℕ) :
    (B.image (fun x => Nat.gcd x b)).card *
      ((B.filter (fun y => Nat.gcd y b = d_y)).card *
        (B.filter (fun y => Nat.gcd y b = d_y)).card) ≤
      (B + B).card * (B * B).card := by
  let Y := B.filter (fun y => Nat.gcd y b = d_y)
  rcases Y.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
  · have hY0 : Y.card = 0 := Finset.card_eq_zero.mpr hemp
    change (B.image (fun x => Nat.gcd x b)).card * (Y.card * Y.card) ≤ (B + B).card * (B * B).card
    rw [hY0]
    simp
  · rcases Finset.mem_filter.mp hy₀ with ⟨hy₀B, rfl⟩
    let d₀ := Nat.gcd y₀ b
    have hd₀_pos : 0 < d₀ := Nat.gcd_pos_of_pos_left b (hpos y₀ hy₀B)
    have hd₀_dvd_b : d₀ ∣ b := Nat.gcd_dvd_right y₀ b
    let G_b := B.image (fun x => Nat.gcd x b)
    let G_d := B.image (fun x => Nat.gcd x d₀)
    let D_g : ℕ → Finset ℕ := fun g₀ => G_b.filter (fun d_x => Nat.gcd d_x d₀ = g₀)
    have h_gcd_assoc : ∀ x : ℕ, Nat.gcd (Nat.gcd x b) d₀ = Nat.gcd x d₀ := by
      intro x
      rw [Nat.gcd_assoc, Nat.gcd_eq_right hd₀_dvd_b]
    have h_part : ∑ g₀ ∈ G_d, (D_g g₀).card = G_b.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext d_x
        simp only [Finset.mem_biUnion, D_g, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hdx, _⟩
          exact hdx
        · intro hdx
          rcases Finset.mem_image.mp hdx with ⟨x, hxB, rfl⟩
          exact ⟨Nat.gcd x d₀, Finset.mem_image_of_mem _ hxB, hdx, h_gcd_assoc x⟩
      · intro g₁ _ g₂ _ hne
        refine Finset.disjoint_left.mpr fun d_x h₁ h₂ => hne ?_
        exact (Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2
    have h_row : ∀ g₀ ∈ G_d, (D_g g₀).card * Y.card ≤ (B * B).card := by
      intro g₀ _
      let S : ℕ → Finset ℕ := fun d_x => (B.filter (fun x => Nat.gcd x b = d_x)) * Y
      have h_le : ∀ d_x ∈ D_g g₀, Y.card ≤ (S d_x).card := by
        intro d_x hdx
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hdx).1 with ⟨x₀, hx₀B, rfl⟩
        have hx₀_pos : 0 < x₀ := hpos x₀ hx₀B
        have hx₀ : x₀ ∈ B.filter (fun x => Nat.gcd x b = Nat.gcd x₀ b) :=
          Finset.mem_filter.mpr ⟨hx₀B, rfl⟩
        have h_img_sub : Y.image (fun y => x₀ * y) ⊆ S (Nat.gcd x₀ b) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact Finset.mul_mem_mul hx₀ hy
        have h_inj : Set.InjOn (fun y => x₀ * y) (Y : Set ℕ) := by
          intro y₁ _ y₂ _ heq
          exact Nat.eq_of_mul_eq_mul_left hx₀_pos heq
        rw [← Finset.card_image_of_injOn h_inj]
        exact Finset.card_le_card h_img_sub
      calc
        (D_g g₀).card * Y.card = ∑ _d_x ∈ D_g g₀, Y.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ d_x ∈ D_g g₀, (S d_x).card := Finset.sum_le_sum h_le
        _ ≤ (B * B).card := sum_card_mul_ge_of_eq_gcd_gcd B b d₀ g₀ hd₀_pos
    have h_sum_row : G_b.card * Y.card ≤ G_d.card * (B * B).card := by
      calc
        G_b.card * Y.card = (∑ g₀ ∈ G_d, (D_g g₀).card) * Y.card := by rw [← h_part]
        _ = ∑ g₀ ∈ G_d, (D_g g₀).card * Y.card := Finset.sum_mul _ _ _
        _ ≤ ∑ _g₀ ∈ G_d, (B * B).card := Finset.sum_le_sum h_row
        _ = G_d.card * (B * B).card := by rw [Finset.sum_const, smul_eq_mul]
    have hY_sub : Y ⊆ B.filter (fun y => d₀ ∣ y) := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, hy_eq⟩
      refine Finset.mem_filter.mpr ⟨hyB, ?_⟩
      change Nat.gcd y₀ b ∣ y
      rw [← hy_eq]
      exact Nat.gcd_dvd_left y b
    have h_add : G_d.card * Y.card ≤ (B + B).card := by
      calc
        G_d.card * Y.card ≤ G_d.card * (B.filter (fun y => d₀ ∣ y)).card :=
          Nat.mul_le_mul_left G_d.card (Finset.card_le_card hY_sub)
        _ ≤ (B + B).card := card_gcd_mul_card_dvd_le_card_add B d₀
    calc
      G_b.card * (Y.card * Y.card) = (G_b.card * Y.card) * Y.card := ( mul_assoc _ _ _ ).symm
      _ ≤ (G_d.card * (B * B).card) * Y.card := Nat.mul_le_mul_right Y.card h_sum_row
      _ = (G_d.card * Y.card) * (B * B).card := by ring
      _ ≤ (B + B).card * (B * B).card := Nat.mul_le_mul_right (B * B).card h_add

/-- Majority-Step Additive Telescoping Lemma: if `B = L ∪ D` (`D ⊆ B`, `L = B \ D`) with
`L.card ≤ D.card`, `Disjoint (L + D) (D + D)`, and `L.card * D.card ≤ K * (L + D).card`, then
`B.card^2 + 3 * K * ((D + D).card + (D * D).card) ≤ D.card^2 + 3 * K * ((B + B).card + (B * B).card)`. -/
theorem peeling_step_majority_add (B D : Finset ℕ) (K : ℕ)
    (hD : D ⊆ B) (h_maj : (B \ D).card ≤ D.card)
    (h_disj : Disjoint ((B \ D) + D) (D + D))
    (h_fib : (B \ D).card * D.card ≤ K * ((B \ D) + D).card) :
    B.card * B.card + 3 * K * ((D + D).card + (D * D).card) ≤
      D.card * D.card + 3 * K * ((B + B).card + (B * B).card) := by
  let L := B \ D
  have hB_card : B.card = L.card + D.card := (Finset.card_sdiff_add_card_eq_card hD).symm
  have h_mul_mono : (D * D).card ≤ (B * B).card :=
    Finset.card_le_card (Finset.mul_subset_mul hD hD)
  have h_add_sub : (L + D) ∪ (D + D) ⊆ B + B :=
    Finset.union_subset (Finset.add_subset_add Finset.sdiff_subset hD) (Finset.add_subset_add hD hD)
  have h_add_card : (L + D).card + (D + D).card ≤ (B + B).card := by
    rw [← Finset.card_union_of_disjoint h_disj]
    exact Finset.card_le_card h_add_sub
  have h_L_sq : L.card * L.card ≤ L.card * D.card := Nat.mul_le_mul_left L.card h_maj
  rw [hB_card]
  nlinarith

/-- Majority-Step Multiplicative Telescoping Lemma: if `B = L ∪ D` (`L ⊆ B`, `D = B \ L`) with
`D.card ≤ L.card`, `Disjoint (L * D) (L * L)`, and `L.card * D.card ≤ K * (L * D).card`, then
`B.card^2 + 3 * K * ((L + L).card + (L * L).card) ≤ L.card^2 + 3 * K * ((B + B).card + (B * B).card)`. -/
theorem peeling_step_majority_mul (B L : Finset ℕ) (K : ℕ)
    (hL : L ⊆ B) (h_maj : (B \ L).card ≤ L.card)
    (h_disj : Disjoint (L * (B \ L)) (L * L))
    (h_fib : L.card * (B \ L).card ≤ K * (L * (B \ L)).card) :
    B.card * B.card + 3 * K * ((L + L).card + (L * L).card) ≤
      L.card * L.card + 3 * K * ((B + B).card + (B * B).card) := by
  let D := B \ L
  have hB_card : B.card = D.card + L.card := (Finset.card_sdiff_add_card_eq_card hL).symm
  have h_add_mono : (L + L).card ≤ (B + B).card :=
    Finset.card_le_card (Finset.add_subset_add hL hL)
  have h_mul_sub : (L * D) ∪ (L * L) ⊆ B * B :=
    Finset.union_subset (Finset.mul_subset_mul hL Finset.sdiff_subset) (Finset.mul_subset_mul hL hL)
  have h_mul_card : (L * D).card + (L * L).card ≤ (B * B).card := by
    rw [← Finset.card_union_of_disjoint h_disj]
    exact Finset.card_le_card h_mul_sub
  have h_D_sq : D.card * D.card ≤ L.card * D.card := Nat.mul_le_mul_right D.card h_maj
  rw [hB_card]
  nlinarith

/-- Universal Minimal Peeling Core Theorem: for any finite set `B : Finset ℕ` and weight `M : ℕ`,
there exists a subset `W ⊆ B` such that
`B.card^2 + M * ((W + W).card + (W * W).card) ≤ W.card^2 + M * ((B + B).card + (B * B).card)`
and for every proper subset `W' ⊂ W` (`W' ⊆ W` with `W'.card < W.card`),
`W'.card^2 + M * ((W + W).card + (W * W).card) < W.card^2 + M * ((W' + W').card + (W' * W').card)`. -/
theorem exists_minimal_peeling_core (B : Finset ℕ) (M : ℕ) :
    ∃ W ⊆ B,
      B.card * B.card + M * ((W + W).card + (W * W).card) ≤
        W.card * W.card + M * ((B + B).card + (B * B).card) ∧
      ∀ W' ⊆ W, W'.card < W.card →
        W'.card * W'.card + M * ((W + W).card + (W * W).card) <
          W.card * W.card + M * ((W' + W').card + (W' * W').card) := by
  suffices h_ind : ∀ n : ℕ, ∀ X : Finset ℕ, X.card = n →
      ∃ W ⊆ X,
        X.card * X.card + M * ((W + W).card + (W * W).card) ≤
          W.card * W.card + M * ((X + X).card + (X * X).card) ∧
        ∀ W' ⊆ W, W'.card < W.card →
          W'.card * W'.card + M * ((W + W).card + (W * W).card) <
            W.card * W.card + M * ((W' + W').card + (W' * W').card) from
    h_ind B.card B rfl
  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro X hXn
  by_cases h_min : ∀ W' ⊆ X, W'.card < X.card →
      W'.card * W'.card + M * ((X + X).card + (X * X).card) <
        X.card * X.card + M * ((W' + W').card + (W' * W').card)
  · exact ⟨X, Finset.Subset.refl X, le_rfl, h_min⟩
  · push Not at h_min
    rcases h_min with ⟨W₁, hW₁_sub, hW₁_lt, hW₁_le⟩
    rw [hXn] at hW₁_lt
    rcases ih W₁.card hW₁_lt W₁ rfl with ⟨W, hW_sub, hW_le, hW_min⟩
    exact ⟨W, hW_sub.trans hW₁_sub, by omega, hW_min⟩

/-- K-Fiber Additive Stopping-Time Theorem: for any finite sets `X, Y : Finset ℕ`, any divisibility
chain `M : ℕ → ℕ` (`∀ i j, i ≤ j → M i ∣ M j`), and any stopping time `k : ℕ → ℕ` such that every
residue class `{x' ∈ X : x' % M (k x) = x % M (k x)}` (`x ∈ X`) has size at most `K`, we have
`∑ x ∈ X, (Y.filter (fun y => M (k x) ∣ y)).card ≤ (X + Y).card * K`. -/
theorem sum_card_dvd_le_card_add_mul (X Y : Finset ℕ) (M : ℕ → ℕ) (k : ℕ → ℕ) (K : ℕ)
    (hchain : ∀ i j : ℕ, i ≤ j → M i ∣ M j)
    (hstop : ∀ x ∈ X, (X.filter (fun x' => x' % M (k x) = x % M (k x))).card ≤ K) :
    ∑ x ∈ X, (Y.filter (fun y => M (k x) ∣ y)).card ≤ (X + Y).card * K := by
  let P := (X ×ˢ Y).filter (fun p => M (k p.1) ∣ p.2)
  have hP_card : ∑ x ∈ X, (Y.filter (fun y => M (k x) ∣ y)).card = P.card := by
    let S : ℕ → Finset (ℕ × ℕ) := fun x =>
      (Y.filter (fun y => M (k x) ∣ y)).image (fun y => (x, y))
    have h_card_S : ∀ x ∈ X, (Y.filter (fun y => M (k x) ∣ y)).card = (S x).card := by
      intro x _
      symm
      refine Finset.card_image_of_injective _ fun y₁ y₂ h => ?_
      exact (Prod.mk.inj h).2
    have h_disj : Set.PairwiseDisjoint (X : Set ℕ) S := by
      intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      rcases Finset.mem_image.mp hp₁ with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨y₂, _, h_eq⟩
      exact (Prod.mk.inj h_eq).1.symm
    have h_biUnion : X.biUnion S = P := by
      ext ⟨x, y⟩
      simp only [Finset.mem_biUnion, S, Finset.mem_image, P, Finset.mem_filter,
        Finset.mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨x', hx', y', hy', rfl, rfl⟩
        exact ⟨⟨hx', hy'.1⟩, hy'.2⟩
      · rintro ⟨⟨hx, hy⟩, hdvd⟩
        exact ⟨x, hx, y, ⟨hy, hdvd⟩, rfl, rfl⟩
    rw [Finset.sum_congr rfl h_card_S, ← Finset.card_biUnion h_disj, h_biUnion]
  have h_img_sub : P.image (fun p => p.1 + p.2) ⊆ X + Y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hxy).1 with ⟨hx, hy⟩
    exact Finset.add_mem_add hx hy
  have h_fib : ∀ z ∈ P.image (fun p => p.1 + p.2),
      (P.filter (fun p => p.1 + p.2 = z)).card ≤ K := by
    intro z hz
    let F := P.filter (fun p => p.1 + p.2 = z)
    have hF_ne : F.Nonempty := by
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have h_k_ne : (F.image (fun p => k p.1)).Nonempty := hF_ne.image _
    let m₀ := (F.image (fun p => k p.1)).min' h_k_ne
    have hm₀_mem : m₀ ∈ F.image (fun p => k p.1) := Finset.min'_mem _ h_k_ne
    rcases Finset.mem_image.mp hm₀_mem with ⟨⟨x₀, y₀⟩, hp₀F, hm₀_eq⟩
    dsimp at hm₀_eq
    rcases Finset.mem_filter.mp hp₀F with ⟨hp₀P, hz₀⟩
    rcases Finset.mem_filter.mp hp₀P with ⟨hxy₀, hdvd₀⟩
    rcases Finset.mem_product.mp hxy₀ with ⟨hx₀X, _⟩
    dsimp at hz₀ hdvd₀
    have h_inj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
      intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ h_fst
      dsimp at h_fst
      subst h_fst
      have hz₁ : x₁ + y₁ = z := (Finset.mem_filter.mp h₁).2
      have hz₂ : x₁ + y₂ = z := (Finset.mem_filter.mp h₂).2
      have hy_eq : y₁ = y₂ := by omega
      subst hy_eq
      rfl
    have h_fst_sub : F.image Prod.fst ⊆ X.filter (fun x' => x' % M (k x₀) = x₀ % M (k x₀)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨x', y⟩, hpF, rfl⟩
      dsimp
      rcases Finset.mem_filter.mp hpF with ⟨hpP, hxy_z⟩
      rcases Finset.mem_filter.mp hpP with ⟨hxy, hdvd_y⟩
      rcases Finset.mem_product.mp hxy with ⟨hx'X, _⟩
      dsimp at hxy_z hdvd_y
      have hm₀_le : k x₀ ≤ k x' := by
        rw [hm₀_eq]
        exact Finset.min'_le _ (k x') (Finset.mem_image_of_mem (fun p => k p.1) hpF)
      have hdvd_y' : M (k x₀) ∣ y := dvd_trans (hchain (k x₀) (k x') hm₀_le) hdvd_y
      rcases hdvd₀ with ⟨q₀, hq₀⟩
      rcases hdvd_y' with ⟨q, hq⟩
      have h_mod : x' % M (k x₀) = x₀ % M (k x₀) := by
        have h1 : (x₀ + M (k x₀) * q₀) % M (k x₀) = x₀ % M (k x₀) :=
          Nat.add_mul_mod_self_left x₀ (M (k x₀)) q₀
        have h2 : (x' + M (k x₀) * q) % M (k x₀) = x' % M (k x₀) :=
          Nat.add_mul_mod_self_left x' (M (k x₀)) q
        rw [← hq₀] at h1
        rw [← hq] at h2
        rw [← h1, ← h2, hxy_z, hz₀]
      exact Finset.mem_filter.mpr ⟨hx'X, h_mod⟩
    rw [← Finset.card_image_of_injOn h_inj]
    exact (Finset.card_le_card h_fst_sub).trans (hstop x₀ hx₀X)
  calc
    ∑ x ∈ X, (Y.filter (fun y => M (k x) ∣ y)).card = P.card := hP_card
    _ ≤ (P.image (fun p => p.1 + p.2)).card * K :=
      card_le_card_image_mul_of_fiber_le P (fun p => p.1 + p.2) K h_fib
    _ ≤ (X + Y).card * K := Nat.mul_le_mul_right K (Finset.card_le_card h_img_sub)

/-- Universal Sum-Product Block Inequality: for any finite set of pairs `P : Finset (ℕ × ℕ)` and
threshold `K : ℕ`, if `P.card ≤ 2 * K * K`, then unconditionally
`P.card ≤ 2 * K * ((P.image (fun p => p.1 + p.2)).card + (P.image (fun p => p.1 * p.2)).card)`. -/
theorem card_le_card_add_add_card_mul_mul_two_of_le_sq (P : Finset (ℕ × ℕ)) (K : ℕ)
    (hP : P.card ≤ 2 * K * K) :
    P.card ≤ 2 * K *
      ((P.image (fun p => p.1 + p.2)).card + (P.image (fun p => p.1 * p.2)).card) := by
  let S := P.image (fun p => p.1 + p.2)
  let M := P.image (fun p => p.1 * p.2)
  by_cases hS : S.card ≤ K
  · have h_two := card_le_card_add_mul_card_mul_mul_two P
    change P.card ≤ S.card * M.card * 2 at h_two
    have h_SM : S.card * M.card * 2 ≤ 2 * K * M.card := by
      calc
        S.card * M.card * 2 = 2 * S.card * M.card := by ring
        _ ≤ 2 * K * M.card := Nat.mul_le_mul_right M.card (Nat.mul_le_mul_left 2 hS)
    exact h_two.trans (h_SM.trans (Nat.mul_le_mul_left (2 * K) (Nat.le_add_left M.card S.card)))
  · have hK_lt : K ≤ S.card := Nat.le_of_not_ge hS
    calc
      P.card ≤ 2 * K * K := hP
      _ ≤ 2 * K * S.card := Nat.mul_le_mul_left (2 * K) hK_lt
      _ ≤ 2 * K * (S.card + M.card) := Nat.mul_le_mul_left (2 * K) (Nat.le_add_right S.card M.card)

/-- Cartesian-Block Sum-Product Inequality: for any `X, Y : Finset ℕ` and `K : ℕ`, if
`X.card * Y.card ≤ 2 * K * K`, then `X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card)`. -/
theorem card_mul_le_card_add_add_card_mul_of_le_sq (X Y : Finset ℕ) (K : ℕ)
    (hXY : X.card * Y.card ≤ 2 * K * K) :
    X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card) := by
  let P := X ×ˢ Y
  have hP_card : P.card = X.card * Y.card := Finset.card_product X Y
  have h_add_sub : P.image (fun p => p.1 + p.2) ⊆ X + Y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    exact Finset.add_mem_add hx hy
  have h_mul_sub : P.image (fun p => p.1 * p.2) ⊆ X * Y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  have h_block := card_le_card_add_add_card_mul_mul_two_of_le_sq P K (hP_card.trans_le hXY)
  rw [hP_card] at h_block
  exact h_block.trans (Nat.mul_le_mul_left (2 * K)
    (Nat.add_le_add (Finset.card_le_card h_add_sub) (Finset.card_le_card h_mul_sub)))

/-- Universal Bilateral Multiplicative GCD Disjointness: for any `X, Y : Finset ℕ` and `m₁, m₂ : ℕ`
(`0 < m₁`, `0 < m₂`, with no coprimality assumption on `m₁, m₂`) such that
`∀ x ∈ X, m₁ ∣ x ∧ Nat.Coprime (x / m₁) m₁` and `∀ y ∈ Y, m₂ ∣ y ∧ Nat.Coprime (y / m₂) m₂`,
the product sets `{x ∈ X : gcd(x, m₂) = p.1} * {y ∈ Y : gcd(y, m₁) = p.2}` are pairwise disjoint
subsets of `X * Y`. -/
theorem sum_card_mul_ge_of_dvd_gcd_disjoint (X Y : Finset ℕ) (m₁ m₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hX : ∀ x ∈ X, m₁ ∣ x ∧ Nat.Coprime (x / m₁) m₁)
    (hY : ∀ y ∈ Y, m₂ ∣ y ∧ Nat.Coprime (y / m₂) m₂) :
    ∑ p ∈ (X.image (fun x => Nat.gcd x m₂)) ×ˢ (Y.image (fun y => Nat.gcd y m₁)),
      ((X.filter (fun x => Nat.gcd x m₂ = p.1)) *
        (Y.filter (fun y => Nat.gcd y m₁ = p.2))).card ≤ (X * Y).card := by
  let S : ℕ × ℕ → Finset ℕ := fun p =>
    (X.filter (fun x => Nat.gcd x m₂ = p.1)) * (Y.filter (fun y => Nat.gcd y m₁ = p.2))
  have h_gcd_mul_sq : ∀ a b m : ℕ, m ∣ b → Nat.Coprime (b / m) m →
      Nat.gcd (a * b) (m * m) = m * Nat.gcd a m := by
    intro a b m hmb hcop
    have hb_eq : m * (b / m) = b := Nat.mul_div_cancel' hmb
    calc
      Nat.gcd (a * b) (m * m) = Nat.gcd (m * (a * (b / m))) (m * m) := by
        rw [← mul_left_comm a m (b / m), hb_eq]
      _ = m * Nat.gcd (a * (b / m)) m := Nat.gcd_mul_left m (a * (b / m)) m
      _ = m * Nat.gcd a m := by rw [hcop.gcd_mul_right_cancel a]
  have h_sig : ∀ p, ∀ z ∈ S p, (Nat.gcd z (m₂ * m₂), Nat.gcd z (m₁ * m₁)) = (m₂ * p.1, m₁ * p.2) := by
    intro ⟨d₂, d₁⟩ z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxX, hxd⟩
    rcases Finset.mem_filter.mp hy with ⟨hyY, hyd⟩
    have h1 : Nat.gcd (x * y) (m₂ * m₂) = m₂ * d₂ := by
      rw [h_gcd_mul_sq x y m₂ (hY y hyY).1 (hY y hyY).2, hxd]
    have h2 : Nat.gcd (x * y) (m₁ * m₁) = m₁ * d₁ := by
      rw [mul_comm x y, h_gcd_mul_sq y x m₁ (hX x hxX).1 (hX x hxX).2, hyd]
    exact Prod.ext h1 h2
  have h_disj : Set.PairwiseDisjoint
      (((X.image (fun x => Nat.gcd x m₂)) ×ˢ (Y.image (fun y => Nat.gcd y m₁)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) S := by
    intro ⟨d₂, d₁⟩ _ ⟨d₂', d₁'⟩ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have heq := (h_sig (d₂, d₁) z hz₁).symm.trans (h_sig (d₂', d₁') z hz₂)
    have heq2 : m₂ * d₂ = m₂ * d₂' := congrArg Prod.fst heq
    have heq1 : m₁ * d₁ = m₁ * d₁' := congrArg Prod.snd heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hm₂ heq2) (Nat.eq_of_mul_eq_mul_left hm₁ heq1)
  have h_sub : ((X.image (fun x => Nat.gcd x m₂)) ×ˢ (Y.image (fun y => Nat.gcd y m₁))).biUnion S ⊆ X * Y := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨p, _, hzp⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzp
  calc
    ∑ p ∈ (X.image (fun x => Nat.gcd x m₂)) ×ˢ (Y.image (fun y => Nat.gcd y m₁)), (S p).card
      = (((X.image (fun x => Nat.gcd x m₂)) ×ˢ (Y.image (fun y => Nat.gcd y m₁))).biUnion S).card :=
        (Finset.card_biUnion h_disj).symm
    _ ≤ (X * Y).card := Finset.card_le_card h_sub

/-- Combined Additive-Multiplicative Divisible Peeling Step Lemma: if `D ⊆ B` (`L = B \ D`) with
`Disjoint (L + D) (D + D)`, `Disjoint (L * L) (D * D)`, and
`L.card * L.card + 2 * L.card * D.card ≤ M * ((L + D).card + (L * L).card)`, then
`B.card^2 + M * ((D + D).card + (D * D).card) ≤ D.card^2 + M * ((B + B).card + (B * B).card)`
without any majority assumption on `L.card` and `D.card`. -/
theorem peeling_step_divisible (B D : Finset ℕ) (M : ℕ)
    (hD : D ⊆ B)
    (h_disj_add : Disjoint ((B \ D) + D) (D + D))
    (h_disj_mul : Disjoint ((B \ D) * (B \ D)) (D * D))
    (h_step : (B \ D).card * (B \ D).card + 2 * (B \ D).card * D.card ≤
      M * (((B \ D) + D).card + ((B \ D) * (B \ D)).card)) :
    B.card * B.card + M * ((D + D).card + (D * D).card) ≤
      D.card * D.card + M * ((B + B).card + (B * B).card) := by
  let L := B \ D
  have hB_card : B.card = L.card + D.card := (Finset.card_sdiff_add_card_eq_card hD).symm
  have h_add_sub : (L + D) ∪ (D + D) ⊆ B + B :=
    Finset.union_subset (Finset.add_subset_add Finset.sdiff_subset hD) (Finset.add_subset_add hD hD)
  have h_add_card : (L + D).card + (D + D).card ≤ (B + B).card := by
    rw [← Finset.card_union_of_disjoint h_disj_add]
    exact Finset.card_le_card h_add_sub
  have h_mul_sub : (L * L) ∪ (D * D) ⊆ B * B :=
    Finset.union_subset (Finset.mul_subset_mul Finset.sdiff_subset Finset.sdiff_subset)
      (Finset.mul_subset_mul hD hD)
  have h_mul_card : (L * L).card + (D * D).card ≤ (B * B).card := by
    rw [← Finset.card_union_of_disjoint h_disj_mul]
    exact Finset.card_le_card h_mul_sub
  rw [hB_card]
  nlinarith

/-- Simultaneous Modular-Slice Sum-Product Theorem: if `0 < M`, `Nat.Coprime c₀ M`, every `y ∈ Y`
lies in the residue class `c₀ % M` modulo `M`, and every slice `{x ∈ X : x % M = c}` (`c < M`)
satisfies `(X.filter (fun x => x % M = c)).card * Y.card ≤ 2 * K * K`, then
`X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card)`. -/
theorem card_mul_le_card_add_add_card_mul_of_mod_eq_right (X Y : Finset ℕ) (M c₀ K : ℕ)
    (hM : 0 < M) (hcop : Nat.Coprime c₀ M)
    (hY : ∀ y ∈ Y, y % M = c₀ % M)
    (hK : ∀ c < M, (X.filter (fun x => x % M = c)).card * Y.card ≤ 2 * K * K) :
    X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card) := by
  let X_slice : ℕ → Finset ℕ := fun c => X.filter (fun x => x % M = c)
  have h_slice : ∀ c ∈ Finset.range M,
      (X_slice c).card * Y.card ≤ 2 * K * (((X_slice c) + Y).card + ((X_slice c) * Y).card) := by
    intro c hc
    exact card_mul_le_card_add_add_card_mul_of_le_sq (X_slice c) Y K
      (hK c (Finset.mem_range.mp hc))
  have h_sum := Finset.sum_le_sum h_slice
  rw [← Finset.sum_mul, sum_card_filter_mod_eq X M hM, ← Finset.mul_sum,
    Finset.sum_add_distrib] at h_sum
  have h_add := sum_card_add_ge_of_mod_eq_right X Y M c₀ hY
  have h_mul := sum_card_mul_ge_of_mod_eq_right X Y M c₀ hcop hY
  exact h_sum.trans (Nat.mul_le_mul_left (2 * K) (Nat.add_le_add h_add h_mul))

/-- Quadratic-Modulus Simultaneous Sum-Product Foliation Theorem: for any finite set of pairs
`P : Finset (ℕ × ℕ)` and `M r₀ K : ℕ` with `0 < M`, `Nat.Coprime r₀ M`, and
`∀ p ∈ P, p.1 % M = r₀ % M ∧ p.2 % M = r₀ % M`, the congruence `(x - r₀)(y - r₀) ≡ 0 (mod M²)`
forces `x * y + r² ≡ r * (x + y) (mod M²)` (`r = r₀ % M`), so the `M²` fibers
`P_c = {p ∈ P : (p.1 + p.2) % (M * M) = c}` have pairwise disjoint sumsets AND pairwise disjoint
product sets. Consequently, if every fiber `P_c` has size `≤ 2 * K * K`, then
`P.card ≤ 2 * K * ((P.image (+)).card + (P.image (*)).card)`. -/
theorem card_le_card_add_add_card_mul_mul_two_of_mod_eq_sq (P : Finset (ℕ × ℕ)) (M r₀ K : ℕ)
    (hM : 0 < M) (hcop : Nat.Coprime r₀ M)
    (hP : ∀ p ∈ P, p.1 % M = r₀ % M ∧ p.2 % M = r₀ % M)
    (hK : ∀ c < M * M, (P.filter (fun p => (p.1 + p.2) % (M * M) = c)).card ≤ 2 * K * K) :
    P.card ≤ 2 * K *
      ((P.image (fun p => p.1 + p.2)).card + (P.image (fun p => p.1 * p.2)).card) := by
  let M2 := M * M
  have hM2 : 0 < M2 := Nat.mul_pos hM hM
  let r := r₀ % M
  have hcop_r : Nat.Coprime r M := by
    dsimp [r]
    rwa [Nat.Coprime, ← Nat.gcd_rec M r₀, Nat.gcd_comm]
  have hcop_M2 : Nat.Coprime r M2 := hcop_r.mul_right hcop_r
  let P_fib : ℕ → Finset (ℕ × ℕ) := fun c => P.filter (fun p => (p.1 + p.2) % M2 = c)
  let S_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ Finset.range M2, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (Finset.range M2 : Set ℕ) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : (Finset.range M2).biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, P_fib, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨(p.1 + p.2) % M2, Nat.mod_lt _ hM2, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_S_disj : Set.PairwiseDisjoint (Finset.range M2 : Set ℕ) S_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    have hc₁ : (p₁.1 + p₁.2) % M2 = c₁ := (Finset.mem_filter.mp hp₁).2
    have hc₂ : (p₂.1 + p₂.2) % M2 = c₂ := (Finset.mem_filter.mp hp₂).2
    rw [← hc₁, ← hc₂, heq]
  have h_S_sum : ∑ c ∈ Finset.range M2, (S_fib c).card ≤ (P.image (fun p => p.1 + p.2)).card := by
    rw [← Finset.card_biUnion h_S_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_M_sig : ∀ c ∈ Finset.range M2, ∀ z ∈ M_fib c, (z + r * r) % M2 = (c * r) % M2 := by
    intro c hc z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_filter.mp hxy with ⟨hxyP, hsum_mod⟩
    dsimp at hsum_mod ⊢
    rcases hP (x, y) hxyP with ⟨hx_mod, hy_mod⟩
    dsimp at hx_mod hy_mod
    have hx_eq : M * (x / M) + r = x := by
      dsimp [r]
      rw [← hx_mod]
      exact Nat.div_add_mod x M
    have hy_eq : M * (y / M) + r = y := by
      dsimp [r]
      rw [← hy_mod]
      exact Nat.div_add_mod y M
    have h_alg : x * y + r * r = (x + y) * r + M2 * ((x / M) * (y / M)) := by
      dsimp [M2]
      calc
        x * y + r * r = (M * (x / M) + r) * (M * (y / M) + r) + r * r := by
          nth_rw 1 [← hx_eq, ← hy_eq]
        _ = (M * (x / M) + r + (M * (y / M) + r)) * r + (M * M) * ((x / M) * (y / M)) := by ring
        _ = (x + y) * r + (M * M) * ((x / M) * (y / M)) := by rw [hx_eq, hy_eq]
    have hc_mod : c % M2 = c := Nat.mod_eq_of_lt (Finset.mem_range.mp hc)
    calc
      (x * y + r * r) % M2 = ((x + y) * r + M2 * ((x / M) * (y / M))) % M2 := by rw [h_alg]
      _ = ((x + y) * r) % M2 := Nat.add_mul_mod_self_left ((x + y) * r) M2 ((x / M) * (y / M))
      _ = (((x + y) % M2) * (r % M2)) % M2 := Nat.mul_mod (x + y) r M2
      _ = ((c % M2) * (r % M2)) % M2 := by rw [hsum_mod, hc_mod]
      _ = (c * r) % M2 := (Nat.mul_mod c r M2).symm
  have h_M_disj : Set.PairwiseDisjoint (Finset.range M2 : Set ℕ) M_fib := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have h_mod : (c₁ * r) % M2 = (c₂ * r) % M2 :=
      (h_M_sig c₁ hc₁ z hz₁).symm.trans (h_M_sig c₂ hc₂ z hz₂)
    have hc₁_lt : c₁ < M2 := Finset.mem_range.mp (Finset.mem_coe.mp hc₁)
    have hc₂_lt : c₂ < M2 := Finset.mem_range.mp (Finset.mem_coe.mp hc₂)
    rcases le_total c₁ c₂ with hle | hle
    · have h_sub_mul : (c₂ - c₁) * r = c₂ * r - c₁ * r := Nat.sub_mul c₂ c₁ r
      have h_dvd_prod : M2 ∣ (c₂ - c₁) * r := by
        have h₁ := Nat.div_add_mod (c₁ * r) M2
        have h₂ := Nat.div_add_mod (c₂ * r) M2
        have h_le_mul : c₁ * r ≤ c₂ * r := Nat.mul_le_mul_right r hle
        refine ⟨c₂ * r / M2 - c₁ * r / M2, ?_⟩
        rw [h_sub_mul, Nat.mul_sub]
        omega
      have h_dvd : M2 ∣ c₂ - c₁ := hcop_M2.symm.dvd_of_dvd_mul_right h_dvd_prod
      have h_zero : c₂ - c₁ = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd (by omega)
      omega
    · have h_sub_mul : (c₁ - c₂) * r = c₁ * r - c₂ * r := Nat.sub_mul c₁ c₂ r
      have h_dvd_prod : M2 ∣ (c₁ - c₂) * r := by
        have h₁ := Nat.div_add_mod (c₁ * r) M2
        have h₂ := Nat.div_add_mod (c₂ * r) M2
        have h_le_mul : c₂ * r ≤ c₁ * r := Nat.mul_le_mul_right r hle
        refine ⟨c₁ * r / M2 - c₂ * r / M2, ?_⟩
        rw [h_sub_mul, Nat.mul_sub]
        omega
      have h_dvd : M2 ∣ c₁ - c₂ := hcop_M2.symm.dvd_of_dvd_mul_right h_dvd_prod
      have h_zero : c₁ - c₂ = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd (by omega)
      omega
  have h_M_sum : ∑ c ∈ Finset.range M2, (M_fib c).card ≤ (P.image (fun p => p.1 * p.2)).card := by
    rw [← Finset.card_biUnion h_M_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_step : ∀ c ∈ Finset.range M2, (P_fib c).card ≤ 2 * K * ((S_fib c).card + (M_fib c).card) := by
    intro c hc
    exact card_le_card_add_add_card_mul_mul_two_of_le_sq (P_fib c) K
      (hK c (Finset.mem_range.mp hc))
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum, Finset.sum_add_distrib] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left (2 * K) (Nat.add_le_add h_S_sum h_M_sum))

/-- Cartesian Quadratic-Modulus Simultaneous Sum-Product Theorem: for any `X, Y : Finset ℕ` and
`M r₀ L K : ℕ` with `0 < M`, `Nat.Coprime r₀ M`, `∀ x ∈ X, x % M = r₀ % M`, `∀ y ∈ Y, y % M = r₀ % M`,
if every sub-slice of `Y` modulo `M * M` has size at most `L` (`∀ b < M * M, (Y.filter (· % (M * M) = b)).card ≤ L`)
and `X.card * L ≤ 2 * K * K`, then `X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card)`. -/
theorem card_mul_le_card_add_add_card_mul_of_mod_eq_sq (X Y : Finset ℕ) (M r₀ L K : ℕ)
    (hM : 0 < M) (hcop : Nat.Coprime r₀ M)
    (hX : ∀ x ∈ X, x % M = r₀ % M) (hY : ∀ y ∈ Y, y % M = r₀ % M)
    (hY_slice : ∀ b < M * M, (Y.filter (fun y => y % (M * M) = b)).card ≤ L)
    (hXL : X.card * L ≤ 2 * K * K) :
    X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card) := by
  let P := X ×ˢ Y
  let M2 := M * M
  have hM2 : 0 < M2 := Nat.mul_pos hM hM
  have hP_card : P.card = X.card * Y.card := Finset.card_product X Y
  have hP_mod : ∀ p ∈ P, p.1 % M = r₀ % M ∧ p.2 % M = r₀ % M := by
    intro ⟨x, y⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact ⟨hX x hx, hY y hy⟩
  have hK : ∀ c < M2, (P.filter (fun p => (p.1 + p.2) % M2 = c)).card ≤ 2 * K * K := by
    intro c _
    let Fc := P.filter (fun p => (p.1 + p.2) % M2 = c)
    have h_fst_sub : Fc.image Prod.fst ⊆ X := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨x', y'⟩, hp, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have h_fib : ∀ x₀ ∈ Fc.image Prod.fst, (Fc.filter (fun p => p.1 = x₀)).card ≤ L := by
      intro x₀ hx₀
      rcases Finset.mem_image.mp hx₀ with ⟨⟨x₀', y₀⟩, hp₀, rfl⟩
      dsimp
      have hy₀_lt : y₀ % M2 < M2 := Nat.mod_lt y₀ hM2
      have h_inj : Set.InjOn Prod.snd ((Fc.filter (fun p => p.1 = x₀')) : Set (ℕ × ℕ)) := by
        intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hsnd
        dsimp at hsnd
        have hx₁ : x₁ = x₀' := (Finset.mem_filter.mp h₁).2
        have hx₂ : x₂ = x₀' := (Finset.mem_filter.mp h₂).2
        subst hx₁ hx₂ hsnd
        rfl
      have h_snd_sub : (Fc.filter (fun p => p.1 = x₀')).image Prod.snd ⊆
          Y.filter (fun y => y % M2 = y₀ % M2) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨⟨x₁, y₁⟩, hp₁, rfl⟩
        dsimp
        rcases Finset.mem_filter.mp hp₁ with ⟨hp₁Fc, hx₁_eq⟩
        dsimp at hx₁_eq
        subst hx₁_eq
        rcases Finset.mem_filter.mp hp₁Fc with ⟨hp₁P, hsum₁⟩
        have hy₁Y : y₁ ∈ Y := (Finset.mem_product.mp hp₁P).2
        have hsum₀ : (x₁ + y₀) % M2 = c := (Finset.mem_filter.mp hp₀).2
        have h_mod_eq : (x₁ + y₁) % M2 = (x₁ + y₀) % M2 := hsum₁.trans hsum₀.symm
        have hy_mod : y₁ % M2 = y₀ % M2 := by
          rcases le_total y₀ y₁ with hle | hle
          · have h_dvd : M2 ∣ y₁ - y₀ := by
              have h₁ := Nat.div_add_mod (x₁ + y₀) M2
              have h₂ := Nat.div_add_mod (x₁ + y₁) M2
              refine ⟨(x₁ + y₁) / M2 - (x₁ + y₀) / M2, ?_⟩
              rw [Nat.mul_sub]
              omega
            rcases h_dvd with ⟨q, hq⟩
            have hy₁_eq : y₁ = y₀ + M2 * q := by omega
            rw [hy₁_eq, Nat.add_mul_mod_self_left]
          · have h_dvd : M2 ∣ y₀ - y₁ := by
              have h₁ := Nat.div_add_mod (x₁ + y₀) M2
              have h₂ := Nat.div_add_mod (x₁ + y₁) M2
              refine ⟨(x₁ + y₀) / M2 - (x₁ + y₁) / M2, ?_⟩
              rw [Nat.mul_sub]
              omega
            rcases h_dvd with ⟨q, hq⟩
            have hy₀_eq : y₀ = y₁ + M2 * q := by omega
            rw [hy₀_eq, Nat.add_mul_mod_self_left]
        exact Finset.mem_filter.mpr ⟨hy₁Y, hy_mod⟩
      rw [← Finset.card_image_of_injOn h_inj]
      exact (Finset.card_le_card h_snd_sub).trans (hY_slice (y₀ % M2) hy₀_lt)
    have h_card_Fc := card_le_card_image_mul_of_fiber_le Fc Prod.fst L h_fib
    have h_img_le : (Fc.image Prod.fst).card * L ≤ X.card * L :=
      Nat.mul_le_mul_right L (Finset.card_le_card h_fst_sub)
    exact (h_card_Fc.trans h_img_le).trans hXL
  have h_main := card_le_card_add_add_card_mul_mul_two_of_mod_eq_sq P M r₀ K hM hcop hP_mod hK
  have h_add_sub : P.image (fun p => p.1 + p.2) ⊆ X + Y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    exact Finset.add_mem_add hx hy
  have h_mul_sub : P.image (fun p => p.1 * p.2) ⊆ X * Y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  rw [hP_card] at h_main
  exact h_main.trans (Nat.mul_le_mul_left (2 * K)
    (Nat.add_le_add (Finset.card_le_card h_add_sub) (Finset.card_le_card h_mul_sub)))

/-- Simultaneous Majority Peeling Step Lemma: if `B = W₀ ⊔ W₁` with `W₁.card ≤ W₀.card`,
`(W₀ + W₁).card + (W₀ + W₀).card ≤ (B + B).card`,
`(W₀ * W₁).card + (W₀ * W₀).card ≤ (B * B).card`, and
`W₀.card * W₁.card ≤ 2 * K * ((W₀ + W₁).card + (W₀ * W₁).card)`, then
`B.card^2 + 6 * K * ((W₀ + W₀).card + (W₀ * W₀).card) ≤
  W₀.card^2 + 6 * K * ((B + B).card + (B * B).card)`. -/
theorem peeling_step_majority_both (B W₀ W₁ : Finset ℕ) (K : ℕ)
    (h_card : B.card = W₀.card + W₁.card)
    (h_maj : W₁.card ≤ W₀.card)
    (h_add : (W₀ + W₁).card + (W₀ + W₀).card ≤ (B + B).card)
    (h_mul : (W₀ * W₁).card + (W₀ * W₀).card ≤ (B * B).card)
    (h_step : W₀.card * W₁.card ≤ 2 * K * ((W₀ + W₁).card + (W₀ * W₁).card)) :
    B.card * B.card + 6 * K * ((W₀ + W₀).card + (W₀ * W₀).card) ≤
      W₀.card * W₀.card + 6 * K * ((B + B).card + (B * B).card) := by
  have h_sq : W₁.card * W₁.card ≤ W₀.card * W₁.card := Nat.mul_le_mul_right W₁.card h_maj
  rw [h_card]
  nlinarith

/-- Top Prime-Power Simultaneous Additive-Multiplicative Disjointness: if `p.Prime` and no element
of `W` is divisible by `p ^ (r + 1)`, then setting `d = p ^ r`, `D = {y ∈ W : d ∣ y}`, and
`L = W \ D = {x ∈ W : ¬(d ∣ x)}`, we have BOTH `Disjoint (L + D) (D + D)` in `W + W` AND
`Disjoint (L * D) (D * D)` in `W * W` around the same subset `D`. -/
theorem disjoint_add_and_mul_of_max_prime_pow (W : Finset ℕ) (p r : ℕ)
    (hp : p.Prime) (hW_max : ∀ w ∈ W, ¬(p ^ (r + 1) ∣ w)) :
    let d := p ^ r
    let D := W.filter (fun y => d ∣ y)
    let L := W \ D
    Disjoint (L + D) (D + D) ∧ Disjoint (L * D) (D * D) ∧
      (L + D).card + (D + D).card ≤ (W + W).card ∧
      (L * D).card + (D * D).card ≤ (W * W).card := by
  intro d D L
  have hd_pos : 0 < d := pow_pos hp.pos r
  have hD_sub : D ⊆ W := Finset.filter_subset _ _
  have hL_sub : L ⊆ W := Finset.sdiff_subset
  have h_disj_add : Disjoint (L + D) (D + D) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases Finset.mem_add.mp hz₁ with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_add.mp hz₂ with ⟨y₁, hy₁, y₂, hy₂, heq⟩
    have hx_ndvd : ¬(d ∣ x) := fun hd => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hd⟩)
    have hy_dvd : d ∣ y := (Finset.mem_filter.mp hy).2
    have hy₁_dvd : d ∣ y₁ := (Finset.mem_filter.mp hy₁).2
    have hy₂_dvd : d ∣ y₂ := (Finset.mem_filter.mp hy₂).2
    have hz_dvd : d ∣ x + y := heq ▸ Nat.dvd_add hy₁_dvd hy₂_dvd
    exact hx_ndvd ((Nat.dvd_add_iff_left hy_dvd).mpr hz_dvd)
  have h_disj_mul : Disjoint (L * D) (D * D) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases Finset.mem_mul.mp hz₁ with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_mul.mp hz₂ with ⟨y₁, hy₁, y₂, hy₂, heq⟩
    have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
    have hx_ndvd : ¬(d ∣ x) := fun hd => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxW, hd⟩)
    rcases Finset.mem_filter.mp hy with ⟨hyW, hy_dvd⟩
    have hy₁_dvd : d ∣ y₁ := (Finset.mem_filter.mp hy₁).2
    have hy₂_dvd : d ∣ y₂ := (Finset.mem_filter.mp hy₂).2
    have hy_eq : d * (y / d) = y := Nat.mul_div_cancel' hy_dvd
    have hnp : ¬(p ∣ y / d) := by
      intro hp_div
      apply hW_max y hyW
      rw [pow_succ, ← hy_eq]
      exact mul_dvd_mul_left d hp_div
    have hcop_p : Nat.Coprime (y / d) p := (hp.coprime_iff_not_dvd.mpr hnp).symm
    have hcop_d : Nat.Coprime (y / d) d := hcop_p.pow_right r
    have hdd_dvd : d * d ∣ d * (x * (y / d)) := by
      have h_mul_eq : d * (x * (y / d)) = x * y := by
        calc
          d * (x * (y / d)) = x * (d * (y / d)) := by ring
          _ = x * y := by rw [hy_eq]
      rw [h_mul_eq, ← heq]
      exact mul_dvd_mul hy₁_dvd hy₂_dvd
    have hd_dvd_prod : d ∣ x * (y / d) := Nat.dvd_of_mul_dvd_mul_left hd_pos hdd_dvd
    exact hx_ndvd (hcop_d.symm.dvd_of_dvd_mul_right hd_dvd_prod)
  have h_add_card : (L + D).card + (D + D).card ≤ (W + W).card := by
    rw [← Finset.card_union_of_disjoint h_disj_add]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.add_subset_add hL_sub hD_sub) (Finset.add_subset_add hD_sub hD_sub))
  have h_mul_card : (L * D).card + (D * D).card ≤ (W * W).card := by
    rw [← Finset.card_union_of_disjoint h_disj_mul]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.mul_subset_mul hL_sub hD_sub) (Finset.mul_subset_mul hD_sub hD_sub))
  exact ⟨h_disj_add, h_disj_mul, h_add_card, h_mul_card⟩

/-- 2-Adic Ring Binary Tree Simultaneous Additive-Multiplicative Disjointness: if `1 ≤ k`,
`r₀ % 2 = 1`, and `∀ w ∈ W, w % (2 ^ k) = r₀ % (2 ^ k)`, then splitting `W` modulo `2 ^ (k + 1)`
into `A₀ = {w ∈ W : w % 2^(k+1) = r₀ % 2^k}` and `A₁ = W \ A₀` gives BOTH
`Disjoint (A₀ + A₁) ((A₀ + A₀) ∪ (A₁ + A₁))` in `W + W` AND
`Disjoint (A₀ * A₁) ((A₀ * A₀) ∪ (A₁ * A₁))` in `W * W`. -/
theorem disjoint_add_and_mul_of_odd_mod_two_pow (W : Finset ℕ) (k r₀ : ℕ)
    (hk : 1 ≤ k) (hr₀ : r₀ % 2 = 1)
    (hW : ∀ w ∈ W, w % (2 ^ k) = r₀ % (2 ^ k)) :
    let r := r₀ % (2 ^ k)
    let A₀ := W.filter (fun w => w % (2 ^ (k + 1)) = r)
    let A₁ := W \ A₀
    Disjoint (A₀ + A₁) ((A₀ + A₀) ∪ (A₁ + A₁)) ∧
      Disjoint (A₀ * A₁) ((A₀ * A₀) ∪ (A₁ * A₁)) ∧
      (A₀ + A₁).card + (A₀ + A₀).card ≤ (W + W).card ∧
      (A₀ + A₁).card + (A₁ + A₁).card ≤ (W + W).card ∧
      (A₀ * A₁).card + (A₀ * A₀).card ≤ (W * W).card ∧
      (A₀ * A₁).card + (A₁ * A₁).card ≤ (W * W).card := by
  intro r A₀ A₁
  let M := 2 ^ k
  let M2 := 2 ^ (k + 1)
  have hM_pos : 0 < M := pow_pos (by norm_num) k
  have hM2_eq : M2 = M * 2 := pow_succ 2 k
  have hr_lt : r < M := Nat.mod_lt r₀ hM_pos
  have h2_dvd_M : 2 ∣ M := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    exact ⟨2 ^ k', pow_succ' 2 k'⟩
  have hr_odd : r % 2 = 1 := by
    dsimp [r]
    rw [Nat.mod_mod_of_dvd r₀ h2_dvd_M]
    exact hr₀
  have hA₀_sub : A₀ ⊆ W := Finset.filter_subset _ _
  have hA₁_sub : A₁ ⊆ W := Finset.sdiff_subset
  have h_mod_A₁ : ∀ y ∈ A₁, y % M2 = r + M := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hyW, hy_not⟩
    have hy_not_r : y % M2 ≠ r := fun h => hy_not (Finset.mem_filter.mpr ⟨hyW, h⟩)
    have hyM : y % M = r := hW y hyW
    have hy_div : M * (y / M) + r = y := by
      rw [← hyM]
      exact Nat.div_add_mod y M
    let q := y / M
    have hq_div : 2 * (q / 2) + q % 2 = q := Nat.div_add_mod q 2
    have hy_decomp : y = (r + M * (q % 2)) + M2 * (q / 2) := by
      calc
        y = M * q + r := hy_div.symm
        _ = M * (2 * (q / 2) + q % 2) + r := by nth_rw 1 [← hq_div]
        _ = (r + M * (q % 2)) + (M * 2) * (q / 2) := by ring
        _ = (r + M * (q % 2)) + M2 * (q / 2) := by rw [← hM2_eq]
    have hq_mod_lt : q % 2 < 2 := Nat.mod_lt q (by norm_num)
    rcases ( by omega : q % 2 = 0 ∨ q % 2 = 1 ) with hq0 | hq1
    · exfalso
      apply hy_not_r
      rw [hy_decomp, hq0, Nat.mul_zero, Nat.add_zero, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : r < M2)]
    · rw [hy_decomp, hq1, Nat.mul_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : r + M < M2)]
  have h_add_diag : ∀ z ∈ (A₀ + A₀) ∪ (A₁ + A₁), z % M2 = (2 * r) % M2 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz₀ | hz₁
    · rcases Finset.mem_add.mp hz₀ with ⟨x, hx, y, hy, rfl⟩
      have hx_mod : x % M2 = r := (Finset.mem_filter.mp hx).2
      have hy_mod : y % M2 = r := (Finset.mem_filter.mp hy).2
      rw [Nat.add_mod, hx_mod, hy_mod, ← two_mul]
    · rcases Finset.mem_add.mp hz₁ with ⟨x, hx, y, hy, rfl⟩
      have hx_mod : x % M2 = r + M := h_mod_A₁ x hx
      have hy_mod : y % M2 = r + M := h_mod_A₁ y hy
      have h_sum_eq : (r + M) + (r + M) = 2 * r + M2 * 1 := by
        rw [hM2_eq]
        ring
      rw [Nat.add_mod, hx_mod, hy_mod, h_sum_eq, Nat.add_mul_mod_self_left]
  have h_add_off : ∀ z ∈ A₀ + A₁, z % M2 = (2 * r + M) % M2 := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx_mod : x % M2 = r := (Finset.mem_filter.mp hx).2
    have hy_mod : y % M2 = r + M := h_mod_A₁ y hy
    have h_sum_eq : r + (r + M) = 2 * r + M := by ring
    rw [Nat.add_mod, hx_mod, hy_mod, h_sum_eq]
  have h_shift_ne : ∀ a : ℕ, (a + M) % M2 ≠ a % M2 := by
    intro a heq
    have h1 := Nat.div_add_mod a M2
    have h2 := Nat.div_add_mod (a + M) M2
    have h_dvd : M2 ∣ (a + M) - a := by
      refine ⟨(a + M) / M2 - a / M2, ?_⟩
      rw [Nat.mul_sub]
      omega
    rw [Nat.add_sub_cancel_left] at h_dvd
    have h_le : M2 ≤ M := Nat.le_of_dvd hM_pos h_dvd
    omega
  have h_disj_add : Disjoint (A₀ + A₁) ((A₀ + A₀) ∪ (A₁ + A₁)) := by
    refine Finset.disjoint_left.mpr fun z hz_off hz_diag => ?_
    exact h_shift_ne (2 * r) ((h_add_off z hz_off).symm.trans (h_add_diag z hz_diag))
  have h_quad_id : ∀ x ∈ W, ∀ y ∈ W, (x * y + r * r) % M2 = ((x + y) * r) % M2 := by
    intro x hx y hy
    have hx_eq : M * (x / M) + r = x := by
      dsimp [r, M]
      rw [← hW x hx]
      exact Nat.div_add_mod x (2 ^ k)
    have hy_eq : M * (y / M) + r = y := by
      dsimp [r, M]
      rw [← hW y hy]
      exact Nat.div_add_mod y (2 ^ k)
    rcases h2_dvd_M with ⟨m', hm'⟩
    have h_alg : x * y + r * r = (x + y) * r + M2 * (m' * ((x / M) * (y / M))) := by
      calc
        x * y + r * r = (M * (x / M) + r) * (M * (y / M) + r) + r * r := by
          nth_rw 1 [← hx_eq, ← hy_eq]
        _ = (M * (x / M) + r + (M * (y / M) + r)) * r + M * M * ((x / M) * (y / M)) := by ring
        _ = (x + y) * r + M * (2 * m') * ((x / M) * (y / M)) := by
          rw [hx_eq, hy_eq]
          nth_rw 2 [hm']
        _ = (x + y) * r + (M * 2) * (m' * ((x / M) * (y / M))) := by ring
        _ = (x + y) * r + M2 * (m' * ((x / M) * (y / M))) := by rw [← hM2_eq]
    rw [h_alg, Nat.add_mul_mod_self_left]
  have h_mul_diag : ∀ z ∈ (A₀ * A₀) ∪ (A₁ * A₁), (z + r * r) % M2 = (2 * r * r) % M2 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz₀ | hz₁
    · rcases Finset.mem_mul.mp hz₀ with ⟨x, hx, y, hy, rfl⟩
      have h_sum_mem : x + y ∈ (A₀ + A₀) ∪ (A₁ + A₁) :=
        Finset.mem_union_left _ (Finset.add_mem_add hx hy)
      rw [h_quad_id x (hA₀_sub hx) y (hA₀_sub hy), Nat.mul_mod,
        h_add_diag (x + y) h_sum_mem, ← Nat.mul_mod]
    · rcases Finset.mem_mul.mp hz₁ with ⟨x, hx, y, hy, rfl⟩
      have h_sum_mem : x + y ∈ (A₀ + A₀) ∪ (A₁ + A₁) :=
        Finset.mem_union_right _ (Finset.add_mem_add hx hy)
      rw [h_quad_id x (hA₁_sub hx) y (hA₁_sub hy), Nat.mul_mod,
        h_add_diag (x + y) h_sum_mem, ← Nat.mul_mod]
  have h_mul_off : ∀ z ∈ A₀ * A₁, (z + r * r) % M2 = (2 * r * r + M) % M2 := by
    intro z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    have h_sum_mem : x + y ∈ A₀ + A₁ := Finset.add_mem_add hx hy
    have hr_div : 2 * (r / 2) + 1 = r := by
      have h := Nat.div_add_mod r 2
      omega
    have h_prod_eq : (2 * r + M) * r = (2 * r * r + M) + M2 * (r / 2) := by
      calc
        (2 * r + M) * r = 2 * r * r + M * r := by ring
        _ = 2 * r * r + M * (2 * (r / 2) + 1) := by nth_rw 3 [← hr_div]
        _ = (2 * r * r + M) + (M * 2) * (r / 2) := by ring
        _ = (2 * r * r + M) + M2 * (r / 2) := by rw [← hM2_eq]
    rw [h_quad_id x (hA₀_sub hx) y (hA₁_sub hy), Nat.mul_mod,
      h_add_off (x + y) h_sum_mem, ← Nat.mul_mod, h_prod_eq, Nat.add_mul_mod_self_left]
  have h_disj_mul : Disjoint (A₀ * A₁) ((A₀ * A₀) ∪ (A₁ * A₁)) := by
    refine Finset.disjoint_left.mpr fun z hz_off hz_diag => ?_
    exact h_shift_ne (2 * r * r) ((h_mul_off z hz_off).symm.trans (h_mul_diag z hz_diag))
  have h_add₀ : (A₀ + A₁).card + (A₀ + A₀).card ≤ (W + W).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.subset_union_left h_disj_add)]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.add_subset_add hA₀_sub hA₁_sub) (Finset.add_subset_add hA₀_sub hA₀_sub))
  have h_add₁ : (A₀ + A₁).card + (A₁ + A₁).card ≤ (W + W).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.subset_union_right h_disj_add)]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.add_subset_add hA₀_sub hA₁_sub) (Finset.add_subset_add hA₁_sub hA₁_sub))
  have h_mul₀ : (A₀ * A₁).card + (A₀ * A₀).card ≤ (W * W).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.subset_union_left h_disj_mul)]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.mul_subset_mul hA₀_sub hA₁_sub) (Finset.mul_subset_mul hA₀_sub hA₀_sub))
  have h_mul₁ : (A₀ * A₁).card + (A₁ * A₁).card ≤ (W * W).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.subset_union_right h_disj_mul)]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.mul_subset_mul hA₀_sub hA₁_sub) (Finset.mul_subset_mul hA₁_sub hA₁_sub))
  exact ⟨h_disj_add, h_disj_mul, h_add₀, h_add₁, h_mul₀, h_mul₁⟩

/-- Universal 2-Adic Valuation Level Simultaneous Disjointness: for ANY `W : Finset ℕ` and ANY
level `r : ℕ`, let `D = {y ∈ W : 2 ^ r ∣ y ∧ ¬(2 ^ (r + 1) ∣ y)}` and `L = W \ D`. Then BOTH
`Disjoint (L + D) (D + D)` in `W + W` AND `Disjoint (L * D) (D * D)` in `W * W` hold
unconditionally around `D`. -/
theorem disjoint_add_and_mul_of_two_pow_level (W : Finset ℕ) (r : ℕ) :
    let d := 2 ^ r
    let D := W.filter (fun y => d ∣ y ∧ ¬(2 ^ (r + 1) ∣ y))
    let L := W \ D
    Disjoint (L + D) (D + D) ∧ Disjoint (L * D) (D * D) ∧
      (L + D).card + (D + D).card ≤ (W + W).card ∧
      (L * D).card + (D * D).card ≤ (W * W).card := by
  intro d D L
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hd_pos : 0 < d := pow_pos (by norm_num) r
  have hD_sub : D ⊆ W := Finset.filter_subset _ _
  have hL_sub : L ⊆ W := Finset.sdiff_subset
  have h_odd_D : ∀ y ∈ D, (y / d) % 2 = 1 ∧ d * (y / d) = y ∧ ¬(2 ∣ y / d) := by
    intro y hy
    rcases Finset.mem_filter.mp hy with ⟨_, hd_y, hnd_y⟩
    have hy_eq : d * (y / d) = y := Nat.mul_div_cancel' hd_y
    have hnp : ¬(2 ∣ y / d) := by
      intro h2_div
      apply hnd_y
      rw [pow_succ, ← hy_eq]
      exact mul_dvd_mul_left d h2_div
    have h_mod : (y / d) % 2 = 1 := by
      have h_lt : (y / d) % 2 < 2 := Nat.mod_lt (y / d) (by norm_num)
      rcases (by omega : (y / d) % 2 = 0 ∨ (y / d) % 2 = 1) with h0 | h1
      · exfalso
        exact hnp (Nat.dvd_of_mod_eq_zero h0)
      · exact h1
    exact ⟨h_mod, hy_eq, hnp⟩
  have h_add_D_dvd : ∀ z ∈ D + D, 2 ^ (r + 1) ∣ z := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rcases h_odd_D y₁ hy₁ with ⟨hmod₁, heq₁, _⟩
    rcases h_odd_D y₂ hy₂ with ⟨hmod₂, heq₂, _⟩
    have h2_dvd_sum : 2 ∣ y₁ / d + y₂ / d := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hmod₁, hmod₂]
    rw [pow_succ, ← heq₁, ← heq₂, ← Nat.mul_add]
    exact mul_dvd_mul_left d h2_dvd_sum
  have h_add_LD_ndvd : ∀ z ∈ L + D, ¬(2 ^ (r + 1) ∣ z) := by
    intro z hz hdvd_z
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxW, hx_not_D⟩
    rcases Finset.mem_filter.mp hy with ⟨_, hd_y, hnd_y⟩
    by_cases hd_x : d ∣ x
    · have hd2_x : 2 ^ (r + 1) ∣ x := by
        by_contra hnd2_x
        exact hx_not_D (Finset.mem_filter.mpr ⟨hxW, hd_x, hnd2_x⟩)
      exact hnd_y ((Nat.dvd_add_iff_right hd2_x).mpr hdvd_z)
    · have hd_z : d ∣ x + y := dvd_trans ⟨2, pow_succ 2 r⟩ hdvd_z
      exact hd_x ((Nat.dvd_add_iff_left hd_y).mpr hd_z)
  have h_disj_add : Disjoint (L + D) (D + D) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    exact h_add_LD_ndvd z hz₁ (h_add_D_dvd z hz₂)
  have h_mul_D : ∀ z ∈ D * D, d * d ∣ z ∧ ¬(d * 2 ^ (r + 1) ∣ z) := by
    intro z hz
    rcases Finset.mem_mul.mp hz with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    rcases Finset.mem_filter.mp hy₁ with ⟨_, hd_y₁, _⟩
    rcases Finset.mem_filter.mp hy₂ with ⟨_, hd_y₂, _⟩
    rcases h_odd_D y₁ hy₁ with ⟨hmod₁, heq₁, _⟩
    rcases h_odd_D y₂ hy₂ with ⟨hmod₂, heq₂, _⟩
    refine ⟨mul_dvd_mul hd_y₁ hd_y₂, fun hdvd_prod => ?_⟩
    have h_prod_eq : (d * d) * ((y₁ / d) * (y₂ / d)) = y₁ * y₂ := by
      calc
        (d * d) * ((y₁ / d) * (y₂ / d)) = (d * (y₁ / d)) * (d * (y₂ / d)) := by ring
        _ = y₁ * y₂ := by rw [heq₁, heq₂]
    have hd2_eq : d * 2 ^ (r + 1) = (d * d) * 2 := by
      rw [pow_succ]
      ring
    rw [hd2_eq, ← h_prod_eq] at hdvd_prod
    have h2_dvd_odd : 2 ∣ (y₁ / d) * (y₂ / d) :=
      Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hd_pos hd_pos) hdvd_prod
    have h_mod_prod : ((y₁ / d) * (y₂ / d)) % 2 = 1 := by
      rw [Nat.mul_mod, hmod₁, hmod₂]
    have h_mod_zero : ((y₁ / d) * (y₂ / d)) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2_dvd_odd
    omega
  have h_disj_mul : Disjoint (L * D) (D * D) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases h_mul_D z hz₂ with ⟨hdd_z, hnd2_z⟩
    rcases Finset.mem_mul.mp hz₁ with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxW, hx_not_D⟩
    rcases Finset.mem_filter.mp hy with ⟨_, hd_y, _⟩
    rcases h_odd_D y hy with ⟨_, heq_y, hnp_y⟩
    by_cases hd_x : d ∣ x
    · have hd2_x : 2 ^ (r + 1) ∣ x := by
        by_contra hnd2_x
        exact hx_not_D (Finset.mem_filter.mpr ⟨hxW, hd_x, hnd2_x⟩)
      rw [mul_comm x y] at hnd2_z
      exact hnd2_z (mul_dvd_mul hd_y hd2_x)
    · have hcop_p : Nat.Coprime (y / d) 2 := (hp2.coprime_iff_not_dvd.mpr hnp_y).symm
      have hcop_d : Nat.Coprime (y / d) d := hcop_p.pow_right r
      have hdd_dvd : d * d ∣ d * (x * (y / d)) := by
        have h_mul_eq : d * (x * (y / d)) = x * y := by
          calc
            d * (x * (y / d)) = x * (d * (y / d)) := by ring
            _ = x * y := by rw [heq_y]
        rw [h_mul_eq]
        exact hdd_z
      have hd_dvd_prod : d ∣ x * (y / d) := Nat.dvd_of_mul_dvd_mul_left hd_pos hdd_dvd
      exact hd_x (hcop_d.symm.dvd_of_dvd_mul_right hd_dvd_prod)
  have h_add_card : (L + D).card + (D + D).card ≤ (W + W).card := by
    rw [← Finset.card_union_of_disjoint h_disj_add]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.add_subset_add hL_sub hD_sub) (Finset.add_subset_add hD_sub hD_sub))
  have h_mul_card : (L * D).card + (D * D).card ≤ (W * W).card := by
    rw [← Finset.card_union_of_disjoint h_disj_mul]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.mul_subset_mul hL_sub hD_sub) (Finset.mul_subset_mul hD_sub hD_sub))
  exact ⟨h_disj_add, h_disj_mul, h_add_card, h_mul_card⟩

/-- Unconditional Capped Sum-Product Block Inequality: for ANY `P : Finset (ℕ × ℕ)` and ANY `K : ℕ`
(with no hypothesis on `P.card`),
`min P.card (2 * K * K) ≤ 2 * K * ((P.image (+)).card + (P.image (*)).card)`. -/
theorem min_card_le_card_add_add_card_mul_mul_two (P : Finset (ℕ × ℕ)) (K : ℕ) :
    min P.card (2 * K * K) ≤ 2 * K *
      ((P.image (fun p => p.1 + p.2)).card + (P.image (fun p => p.1 * p.2)).card) := by
  let S := P.image (fun p => p.1 + p.2)
  let M := P.image (fun p => p.1 * p.2)
  by_cases hS : S.card ≤ K
  · have h_two := card_le_card_add_mul_card_mul_mul_two P
    change P.card ≤ S.card * M.card * 2 at h_two
    have h_SM : S.card * M.card * 2 ≤ 2 * K * M.card := by
      calc
        S.card * M.card * 2 = 2 * S.card * M.card := by ring
        _ ≤ 2 * K * M.card := Nat.mul_le_mul_right M.card (Nat.mul_le_mul_left 2 hS)
    exact (min_le_left P.card (2 * K * K)).trans
      (h_two.trans (h_SM.trans (Nat.mul_le_mul_left (2 * K) (Nat.le_add_left M.card S.card))))
  · have hK_lt : K ≤ S.card := Nat.le_of_not_ge hS
    calc
      min P.card (2 * K * K) ≤ 2 * K * K := min_le_right P.card (2 * K * K)
      _ ≤ 2 * K * S.card := Nat.mul_le_mul_left (2 * K) hK_lt
      _ ≤ 2 * K * (S.card + M.card) := Nat.mul_le_mul_left (2 * K) (Nat.le_add_right S.card M.card)

/-- Bilateral Simultaneous GCD Sum-Product Block Theorem: if `0 < m₁`, `0 < m₂` (with no coprimality
assumption on `m₁, m₂`), `∀ x ∈ X, m₁ ∣ x ∧ Nat.Coprime (x / m₁) m₁`,
`∀ y ∈ Y, m₂ ∣ y ∧ Nat.Coprime (y / m₂) m₂`, and every 2D GCD block `X_{d₂} ×ˢ Y_{d₁}` has size
at most `2 * K * K`, then `X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card)`. -/
theorem card_mul_le_card_add_add_card_mul_of_dvd_gcd (X Y : Finset ℕ) (m₁ m₂ K : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hX : ∀ x ∈ X, m₁ ∣ x ∧ Nat.Coprime (x / m₁) m₁)
    (hY : ∀ y ∈ Y, m₂ ∣ y ∧ Nat.Coprime (y / m₂) m₂)
    (hK : ∀ d₂ ∈ X.image (fun x => Nat.gcd x m₂), ∀ d₁ ∈ Y.image (fun y => Nat.gcd y m₁),
      (X.filter (fun x => Nat.gcd x m₂ = d₂)).card *
        (Y.filter (fun y => Nat.gcd y m₁ = d₁)).card ≤ 2 * K * K) :
    X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card) := by
  let I₂ := X.image (fun x => Nat.gcd x m₂)
  let I₁ := Y.image (fun y => Nat.gcd y m₁)
  let X_f : ℕ → Finset ℕ := fun d₂ => X.filter (fun x => Nat.gcd x m₂ = d₂)
  let Y_f : ℕ → Finset ℕ := fun d₁ => Y.filter (fun y => Nat.gcd y m₁ = d₁)
  have hX_sum : ∑ d₂ ∈ I₂, (X_f d₂).card = X.card := by
    have h_disj : Set.PairwiseDisjoint (I₂ : Set ℕ) X_f := by
      intro a _ b _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      exact (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2
    have h_union : I₂.biUnion X_f = X := by
      ext x
      simp only [Finset.mem_biUnion, I₂, Finset.mem_image, X_f, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨Nat.gcd x m₂, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have hY_sum : ∑ d₁ ∈ I₁, (Y_f d₁).card = Y.card := by
    have h_disj : Set.PairwiseDisjoint (I₁ : Set ℕ) Y_f := by
      intro a _ b _ hne
      refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => hne ?_
      exact (Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2
    have h_union : I₁.biUnion Y_f = Y := by
      ext y
      simp only [Finset.mem_biUnion, I₁, Finset.mem_image, Y_f, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hy, _⟩ => hy, fun hy => ⟨Nat.gcd y m₁, ⟨y, hy, rfl⟩, hy, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_prod_sum : ∑ p ∈ I₂ ×ˢ I₁, (X_f p.1).card * (Y_f p.2).card = X.card * Y.card := by
    rw [Finset.sum_product, ← hX_sum, ← hY_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [Finset.mul_sum]
  have h_step : ∀ p ∈ I₂ ×ˢ I₁,
      (X_f p.1).card * (Y_f p.2).card ≤
        2 * K * (((X_f p.1) + (Y_f p.2)).card + ((X_f p.1) * (Y_f p.2)).card) := by
    intro ⟨d₂, d₁⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hd₂, hd₁⟩
    exact card_mul_le_card_add_add_card_mul_of_le_sq (X_f d₂) (Y_f d₁) K (hK d₂ hd₂ d₁ hd₁)
  have h_sum := Finset.sum_le_sum h_step
  rw [h_prod_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at h_sum
  have h_add := sum_card_add_ge_of_dvd_gcd_disjoint X Y m₁ m₂
    (fun x hx => (hX x hx).1) (fun y hy => (hY y hy).1)
  have h_mul := sum_card_mul_ge_of_dvd_gcd_disjoint X Y m₁ m₂ hm₁ hm₂ hX hY
  exact h_sum.trans (Nat.mul_le_mul_left (2 * K) (Nat.add_le_add h_add h_mul))

/-- Diagonal Archimedean Dyadic Sumset Disjointness: for any `B : Finset ℕ` and any set of scales
`S : Finset ℕ`, the diagonal sumsets `(B ∩ [2^s, 2^(s+1))) + (B ∩ [2^s, 2^(s+1)))` (`s ∈ S`) are
pairwise disjoint in `B + B`. -/
theorem sum_card_add_ge_of_dyadic_diag (B S : Finset ℕ) :
    ∑ s ∈ S,
      ((B.filter (fun y => 2 ^ s ≤ y ∧ y < 2 ^ (s + 1))) +
        (B.filter (fun y => 2 ^ s ≤ y ∧ y < 2 ^ (s + 1)))).card ≤ (B + B).card := by
  let I : ℕ → Finset ℕ := fun s => B.filter (fun y => 2 ^ s ≤ y ∧ y < 2 ^ (s + 1))
  let T : ℕ → Finset ℕ := fun s => I s + I s
  have h_bounds : ∀ s, ∀ z ∈ T s, 2 ^ (s + 1) ≤ z ∧ z < 2 ^ (s + 2) := by
    intro s z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx_ge, hx_lt⟩
    rcases (Finset.mem_filter.mp hy).2 with ⟨hy_ge, hy_lt⟩
    have h1 : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by ring
    have h2 : 2 ^ (s + 2) = 2 ^ (s + 1) + 2 ^ (s + 1) := by ring
    omega
  have h_disj : Set.PairwiseDisjoint (S : Set ℕ) T := by
    intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h_pow : 2 ^ (s₁ + 2) ≤ 2 ^ (s₂ + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hz_lt := (h_bounds s₁ z hz₁).2
      have hz_ge := (h_bounds s₂ z hz₂).1
      omega
    · have h_pow : 2 ^ (s₂ + 2) ≤ 2 ^ (s₁ + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hz_lt := (h_bounds s₂ z hz₂).2
      have hz_ge := (h_bounds s₁ z hz₁).1
      omega
  have h_sub : S.biUnion T ⊆ B + B := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨s, _, hzs⟩
    exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzs
  rw [← Finset.card_biUnion h_disj]
  exact Finset.card_le_card h_sub

/-- Diagonal Archimedean Dyadic Product-Set Disjointness: for any `B : Finset ℕ` and any set of
scales `S : Finset ℕ`, the diagonal product sets `(B ∩ [2^s, 2^(s+1))) * (B ∩ [2^s, 2^(s+1)))`
(`s ∈ S`) are pairwise disjoint in `B * B`. -/
theorem sum_card_mul_ge_of_dyadic_diag (B S : Finset ℕ) :
    ∑ s ∈ S,
      ((B.filter (fun y => 2 ^ s ≤ y ∧ y < 2 ^ (s + 1))) *
        (B.filter (fun y => 2 ^ s ≤ y ∧ y < 2 ^ (s + 1)))).card ≤ (B * B).card := by
  let I : ℕ → Finset ℕ := fun s => B.filter (fun y => 2 ^ s ≤ y ∧ y < 2 ^ (s + 1))
  let T : ℕ → Finset ℕ := fun s => I s * I s
  have h_bounds : ∀ s, ∀ z ∈ T s, 2 ^ (2 * s) ≤ z ∧ z < 2 ^ (2 * (s + 1)) := by
    intro s z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx_ge, hx_lt⟩
    rcases (Finset.mem_filter.mp hy).2 with ⟨hy_ge, hy_lt⟩
    have h1 : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
    have h2 : 2 ^ (2 * (s + 1)) = 2 ^ (s + 1) * 2 ^ (s + 1) := by rw [two_mul, pow_add]
    exact ⟨h1 ▸ Nat.mul_le_mul hx_ge hy_ge, h2 ▸ Nat.mul_lt_mul'' hx_lt hy_lt⟩
  have h_disj : Set.PairwiseDisjoint (S : Set ℕ) T := by
    intro s₁ _ s₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h_pow : 2 ^ (2 * (s₁ + 1)) ≤ 2 ^ (2 * s₂) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hz_lt := (h_bounds s₁ z hz₁).2
      have hz_ge := (h_bounds s₂ z hz₂).1
      omega
    · have h_pow : 2 ^ (2 * (s₂ + 1)) ≤ 2 ^ (2 * s₁) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hz_lt := (h_bounds s₂ z hz₂).2
      have hz_ge := (h_bounds s₁ z hz₁).1
      omega
  have h_sub : S.biUnion T ⊆ B * B := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨s, _, hzs⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzs
  rw [← Finset.card_biUnion h_disj]
  exact Finset.card_le_card h_sub

/-- Prime-Free Maximal Smooth-Divisor Simultaneous Disjointness: for any `W : Finset ℕ` and any
divisor `d > 0`, let `D = W.filter (fun y => d ∣ y)` and `L = W \ D`. If every `y ∈ D` satisfies
`Nat.Coprime (y / d) d`, then `Disjoint (L + D) (D + D)` in `W + W` and `Disjoint (L * D) (D * D)`
in `W * W` simultaneously around `D`. -/
theorem disjoint_add_and_mul_of_dvd_coprime_div (W : Finset ℕ) (d : ℕ) (hd_pos : 0 < d)
    (hcop : ∀ y ∈ W, d ∣ y → Nat.Coprime (y / d) d) :
    let D := W.filter (fun y => d ∣ y)
    let L := W \ D
    Disjoint (L + D) (D + D) ∧ Disjoint (L * D) (D * D) ∧
      (L + D).card + (D + D).card ≤ (W + W).card ∧
      (L * D).card + (D * D).card ≤ (W * W).card := by
  intro D L
  have hD_sub : D ⊆ W := Finset.filter_subset _ _
  have hL_sub : L ⊆ W := Finset.sdiff_subset
  have h_disj_add : Disjoint (L + D) (D + D) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases Finset.mem_add.mp hz₁ with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_add.mp hz₂ with ⟨y₁, hy₁, y₂, hy₂, heq⟩
    have hx_ndvd : ¬(d ∣ x) := fun hd =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hd⟩)
    have hy_dvd : d ∣ y := (Finset.mem_filter.mp hy).2
    have hy₁_dvd : d ∣ y₁ := (Finset.mem_filter.mp hy₁).2
    have hy₂_dvd : d ∣ y₂ := (Finset.mem_filter.mp hy₂).2
    have hz_dvd : d ∣ x + y := heq ▸ Nat.dvd_add hy₁_dvd hy₂_dvd
    exact hx_ndvd ((Nat.dvd_add_iff_left hy_dvd).mpr hz_dvd)
  have h_disj_mul : Disjoint (L * D) (D * D) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases Finset.mem_mul.mp hz₁ with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_mul.mp hz₂ with ⟨y₁, hy₁, y₂, hy₂, heq⟩
    have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
    have hx_ndvd : ¬(d ∣ x) := fun hd =>
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxW, hd⟩)
    rcases Finset.mem_filter.mp hy with ⟨hyW, hy_dvd⟩
    have hy₁_dvd : d ∣ y₁ := (Finset.mem_filter.mp hy₁).2
    have hy₂_dvd : d ∣ y₂ := (Finset.mem_filter.mp hy₂).2
    have hy_eq : d * (y / d) = y := Nat.mul_div_cancel' hy_dvd
    have hcop_d : Nat.Coprime (y / d) d := hcop y hyW hy_dvd
    have hdd_dvd : d * d ∣ d * (x * (y / d)) := by
      have h_mul_eq : d * (x * (y / d)) = x * y := by
        calc
          d * (x * (y / d)) = x * (d * (y / d)) := by ring
          _ = x * y := by rw [hy_eq]
      rw [h_mul_eq, ← heq]
      exact mul_dvd_mul hy₁_dvd hy₂_dvd
    have hd_dvd_prod : d ∣ x * (y / d) := Nat.dvd_of_mul_dvd_mul_left hd_pos hdd_dvd
    exact hx_ndvd (hcop_d.symm.dvd_of_dvd_mul_right hd_dvd_prod)
  have h_add_card : (L + D).card + (D + D).card ≤ (W + W).card := by
    rw [← Finset.card_union_of_disjoint h_disj_add]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.add_subset_add hL_sub hD_sub) (Finset.add_subset_add hD_sub hD_sub))
  have h_mul_card : (L * D).card + (D * D).card ≤ (W * W).card := by
    rw [← Finset.card_union_of_disjoint h_disj_mul]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.mul_subset_mul hL_sub hD_sub) (Finset.mul_subset_mul hD_sub hD_sub))
  exact ⟨h_disj_add, h_disj_mul, h_add_card, h_mul_card⟩

/-- Quadratic-Modulus Multiplicative Fiber Bound: if `0 < M`, `Nat.Coprime r₀ M`, every `w ∈ W`
satisfies `w % M = r₀ % M`, and `x + y < M * M` for all `x, y ∈ W`, then every multiplicative
fiber of `W ×ˢ W` has size at most `2`, and `W.card * W.card ≤ (W * W).card * 2`. -/
theorem card_le_card_mul_mul_two_of_mod_eq_and_add_lt_sq (W : Finset ℕ) (M r₀ : ℕ)
    (_hM : 0 < M) (hcop : Nat.Coprime r₀ M)
    (hW : ∀ w ∈ W, w % M = r₀ % M)
    (h_lt : ∀ x ∈ W, ∀ y ∈ W, x + y < M * M) :
    W.card * W.card ≤ (W * W).card * 2 := by
  let r := r₀ % M
  have hr_cop : Nat.Coprime r M := by
    rwa [Nat.Coprime, ← Nat.gcd_rec M r₀, Nat.gcd_comm]
  have hr_cop_sq : Nat.Coprime (M * M) r :=
    (hr_cop.mul_right hr_cop).symm
  have h_quad : ∀ x ∈ W, ∀ y ∈ W, ((x * y + r * r) % (M * M)) = (((x + y) * r) % (M * M)) := by
    intro x hx y hy
    have hxm : x % M = r := hW x hx
    have hym : y % M = r := hW y hy
    have hx_div : x = M * (x / M) + r := by
      have h := (Nat.div_add_mod x M).symm
      rwa [hxm] at h
    have hy_div : y = M * (y / M) + r := by
      have h := (Nat.div_add_mod y M).symm
      rwa [hym] at h
    have h_id : x * y + r * r = (x + y) * r + (M * M) * ((x / M) * (y / M)) := by
      calc
        x * y + r * r
          = (M * (x / M) + r) * (M * (y / M) + r) + r * r := by rw [← hx_div, ← hy_div]
        _ = ((M * (x / M) + r) + (M * (y / M) + r)) * r + (M * M) * ((x / M) * (y / M)) := by ring
        _ = (x + y) * r + (M * M) * ((x / M) * (y / M)) := by rw [← hx_div, ← hy_div]
    rw [h_id, Nat.add_mul_mod_self_left]
  refine card_mul_le_card_mul_of_fiber_le W W 2 fun z hz => ?_
  rcases Finset.mem_mul.mp hz with ⟨a, ha, b, hb, rfl⟩
  let F := (W ×ˢ W).filter (fun p => p.1 * p.2 = a * b)
  have h_sub : F ⊆ {(a, b), (b, a)} := by
    intro ⟨x, y⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hxyW, hmul⟩
    rcases Finset.mem_product.mp hxyW with ⟨hxW, hyW⟩
    dsimp at hmul
    have h_mod_eq : ((x + y) * r) % (M * M) = ((a + b) * r) % (M * M) := by
      rw [← h_quad x hxW y hyW, ← h_quad a ha b hb, hmul]
    have h_sum_mod : (x + y) % (M * M) = (a + b) % (M * M) :=
      Nat.ModEq.cancel_right_of_coprime hr_cop_sq h_mod_eq
    have h_sum_eq : x + y = a + b := by
      rwa [Nat.mod_eq_of_lt (h_lt x hxW y hyW), Nat.mod_eq_of_lt (h_lt a ha b hb)] at h_sum_mod
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    exact eq_of_add_eq_and_mul_eq h_sum_eq hmul
  exact (Finset.card_le_card h_sub).trans Finset.card_le_two

/-- Maximal Smooth-GCD Simultaneous Peeling & Block Theorem: for any nonempty `W : Finset ℕ` with
`∀ w ∈ W, 0 < w ∧ w < 2 ^ m` and any `a : ℕ`, let `d = (W.image (fun w => Nat.gcd w (a ^ m))).max'`
be the maximum `a`-smooth divisor in `W`, `D = W.filter (fun y => d ∣ y)`, and `L = W \ D`. Then:
1. `D = W.filter (fun y => Nat.gcd y (a ^ m) = d)` and `D.Nonempty`,
2. `Disjoint (L + D) (D + D)` and `Disjoint (L * D) (D * D)`,
3. `(L + D).card + (D + D).card ≤ (W + W).card` and `(L * D).card + (D * D).card ≤ (W * W).card`,
4. If `∀ d₂ ∈ L.image (fun x => Nat.gcd x d), (L.filter (fun x => Nat.gcd x d = d₂)).card * D.card ≤ 2 * K * K`,
   then `L.card * D.card ≤ 2 * K * ((L + D).card + (L * D).card)`. -/
theorem disjoint_add_and_mul_of_max_gcd_pow (W : Finset ℕ) (hW_ne : W.Nonempty)
    (a m K : ℕ) (hW : ∀ w ∈ W, 0 < w ∧ w < 2 ^ m) :
    let G := W.image (fun w => Nat.gcd w (a ^ m))
    let d := G.max' (hW_ne.image _)
    let D := W.filter (fun y => d ∣ y)
    let L := W \ D
    D = W.filter (fun y => Nat.gcd y (a ^ m) = d) ∧
    D.Nonempty ∧
    Disjoint (L + D) (D + D) ∧ Disjoint (L * D) (D * D) ∧
    (L + D).card + (D + D).card ≤ (W + W).card ∧
    (L * D).card + (D * D).card ≤ (W * W).card ∧
    ((∀ d₂ ∈ L.image (fun x => Nat.gcd x d),
        (L.filter (fun x => Nat.gcd x d = d₂)).card * D.card ≤ 2 * K * K) →
      L.card * D.card ≤ 2 * K * ((L + D).card + (L * D).card)) := by
  intro G d D L
  have hd_mem : d ∈ G := Finset.max'_mem G (hW_ne.image _)
  rcases Finset.mem_image.mp hd_mem with ⟨w₀, hw₀W, hw₀_eq⟩
  have hw₀_pos : 0 < w₀ := (hW w₀ hw₀W).1
  have hd_pos : 0 < d := hw₀_eq ▸ Nat.gcd_pos_of_pos_left (a ^ m) hw₀_pos
  have hd_dvd_am : d ∣ a ^ m := hw₀_eq ▸ Nat.gcd_dvd_right w₀ (a ^ m)
  have hD_eq : D = W.filter (fun y => Nat.gcd y (a ^ m) = d) := by
    ext y
    simp only [D, Finset.mem_filter]
    refine ⟨fun ⟨hyW, hy_dvd⟩ => ⟨hyW, ?_⟩, fun ⟨hyW, hy_eq⟩ => ⟨hyW, hy_eq ▸ Nat.gcd_dvd_left y (a ^ m)⟩⟩
    have hd_dvd_gcd : d ∣ Nat.gcd y (a ^ m) := Nat.dvd_gcd hy_dvd hd_dvd_am
    have hy_pos : 0 < Nat.gcd y (a ^ m) := Nat.gcd_pos_of_pos_left (a ^ m) (hW y hyW).1
    have hd_le : d ≤ Nat.gcd y (a ^ m) := Nat.le_of_dvd hy_pos hd_dvd_gcd
    have h_le_d : Nat.gcd y (a ^ m) ≤ d :=
      Finset.le_max' G (Nat.gcd y (a ^ m)) (Finset.mem_image_of_mem _ hyW)
    exact le_antisymm h_le_d hd_le
  have hD_ne : D.Nonempty := ⟨w₀, hD_eq ▸ Finset.mem_filter.mpr ⟨hw₀W, hw₀_eq⟩⟩
  have hcop : ∀ y ∈ W, d ∣ y → Nat.Coprime (y / d) d := by
    intro y hyW hy_dvd
    have hyD : y ∈ W.filter (fun y => Nat.gcd y (a ^ m) = d) :=
      hD_eq ▸ Finset.mem_filter.mpr ⟨hyW, hy_dvd⟩
    have hy_gcd : Nat.gcd y (a ^ m) = d := (Finset.mem_filter.mp hyD).2
    have hcop_am : Nat.Coprime (y / Nat.gcd y (a ^ m)) (a ^ m) :=
      coprime_div_gcd_pow_of_lt_two_pow (hW y hyW).1 (hW y hyW).2
    rw [hy_gcd] at hcop_am
    exact hcop_am.coprime_dvd_right hd_dvd_am
  rcases disjoint_add_and_mul_of_dvd_coprime_div W d hd_pos hcop with
    ⟨h_disj_add, h_disj_mul, h_add_card, h_mul_card⟩
  refine ⟨hD_eq, hD_ne, h_disj_add, h_disj_mul, h_add_card, h_mul_card, fun hK => ?_⟩
  refine card_mul_le_card_add_add_card_mul_of_dvd_gcd L D 1 d K zero_lt_one hd_pos
    (fun x _ => ⟨one_dvd x, Nat.coprime_one_right _⟩)
    (fun y hy => ⟨(Finset.mem_filter.mp hy).2, hcop y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2⟩)
    (fun d₂ hd₂ d₁ hd₁ => ?_)
  rcases Finset.mem_image.mp hd₁ with ⟨y, _, rfl⟩
  have h_sub : D.filter (fun y' => Nat.gcd y' 1 = Nat.gcd y 1) ⊆ D := Finset.filter_subset _ _
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card h_sub)).trans (hK d₂ hd₂)

/-- Internal GCD Submultiplicativity under Coprime Factorization: if `d ∣ x` and
`Nat.Coprime (x / d) d`, then for any `B : Finset ℕ`,
`(B.image (fun z => Nat.gcd z x)).card ≤
  (B.image (fun z => Nat.gcd z d)).card * (B.image (fun z => Nat.gcd z (x / d))).card`. -/
theorem card_image_gcd_le_mul_of_coprime_div (B : Finset ℕ) (x d : ℕ)
    (hd : d ∣ x) (hcop : Nat.Coprime (x / d) d) :
    (B.image (fun z => Nat.gcd z x)).card ≤
      (B.image (fun z => Nat.gcd z d)).card *
        (B.image (fun z => Nat.gcd z (x / d))).card := by
  let u := x / d
  have hx_eq : d * u = x := Nat.mul_div_cancel' hd
  let φ : ℕ → ℕ × ℕ := fun g => (Nat.gcd g d, Nat.gcd g u)
  have h_id : ∀ z : ℕ, Nat.gcd (Nat.gcd z x) d * Nat.gcd (Nat.gcd z x) u = Nat.gcd z x := by
    intro z
    have h1 : Nat.gcd (Nat.gcd z x) d = Nat.gcd z d := by
      rw [Nat.gcd_assoc, Nat.gcd_eq_right hd]
    have h2 : Nat.gcd (Nat.gcd z x) u = Nat.gcd z u := by
      rw [Nat.gcd_assoc, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)]
    rw [h1, h2, ← hx_eq]
    exact (hcop.symm.gcd_mul z).symm
  have h_sub : (B.image (fun z => Nat.gcd z x)).image φ ⊆
      (B.image (fun z => Nat.gcd z d)) ×ˢ (B.image (fun z => Nat.gcd z u)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨g, hg, rfl⟩
    rcases Finset.mem_image.mp hg with ⟨z, hzB, rfl⟩
    have h1 : Nat.gcd (Nat.gcd z x) d = Nat.gcd z d := by
      rw [Nat.gcd_assoc, Nat.gcd_eq_right hd]
    have h2 : Nat.gcd (Nat.gcd z x) u = Nat.gcd z u := by
      rw [Nat.gcd_assoc, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd)]
    dsimp [φ]
    rw [h1, h2]
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hzB, Finset.mem_image_of_mem _ hzB⟩
  have h_inj : Set.InjOn φ (B.image (fun z => Nat.gcd z x) : Set ℕ) := by
    intro g₁ hg₁ g₂ hg₂ heq
    rcases Finset.mem_image.mp hg₁ with ⟨z₁, _, rfl⟩
    rcases Finset.mem_image.mp hg₂ with ⟨z₂, _, rfl⟩
    have heq₁ : Nat.gcd (Nat.gcd z₁ x) d = Nat.gcd (Nat.gcd z₂ x) d := congr_arg Prod.fst heq
    have heq₂ : Nat.gcd (Nat.gcd z₁ x) u = Nat.gcd (Nat.gcd z₂ x) u := congr_arg Prod.snd heq
    rw [← h_id z₁, ← h_id z₂, heq₁, heq₂]
  rw [← Finset.card_image_of_injOn h_inj, ← Finset.card_product]
  exact Finset.card_le_card h_sub

/-- Rough-Part GCD Multiplicative Fiber Bound: for any `B : Finset ℕ` with `∀ y ∈ B, 0 < y ∧ y < 2 ^ m`
and any `a d₀ D : ℕ` (`0 < d₀`), if every `x ∈ B` has at most `D` internal GCD-divisors in `B` for its
`a`-rough part `x / Nat.gcd x (a ^ m)`, then
`B.card * (B.filter (fun y => Nat.gcd y (a ^ m) = d₀)).card ≤ (B * B).card * (D * D)`. -/
theorem card_mul_card_filter_gcd_pow_le_card_mul_mul_rough_gcd_sq
    (B : Finset ℕ) (a m d₀ D : ℕ) (hd₀ : 0 < d₀)
    (hB : ∀ y ∈ B, 0 < y ∧ y < 2 ^ m)
    (hD : ∀ x ∈ B, (B.image (fun z => Nat.gcd z (x / Nat.gcd x (a ^ m)))).card ≤ D) :
    B.card * (B.filter (fun y => Nat.gcd y (a ^ m) = d₀)).card ≤ (B * B).card * (D * D) := by
  let Y := B.filter (fun y => Nat.gcd y (a ^ m) = d₀)
  let G := B.image (fun x => Nat.gcd x (a ^ m))
  let F : ℕ → Finset ℕ := fun d => B.filter (fun x => Nat.gcd x (a ^ m) = d)
  have h_part : ∑ d ∈ G, (F d).card = B.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, G, F, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨Nat.gcd x (a ^ m), ⟨x, hx, rfl⟩, hx, rfl⟩⟩
    · intro d₁ _ d₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      exact (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2
  have h_gcd_eq : ∀ x ∈ B, ∀ y ∈ B, Nat.gcd x (a ^ m) = Nat.gcd y (a ^ m) →
      Nat.gcd x y = Nat.gcd x (a ^ m) * Nat.gcd x (y / Nat.gcd y (a ^ m)) := by
    intro x hxB y hyB h_eq
    let d := Nat.gcd y (a ^ m)
    let u := y / d
    have hy_dvd : d ∣ y := Nat.gcd_dvd_left y (a ^ m)
    have hx_dvd : d ∣ x := by
      change Nat.gcd y (a ^ m) ∣ x
      rw [← h_eq]
      exact Nat.gcd_dvd_left x (a ^ m)
    have hy_eq : d * u = y := Nat.mul_div_cancel' hy_dvd
    have hcop : Nat.Coprime u d := by
      have hcop_am : Nat.Coprime (y / Nat.gcd y (a ^ m)) (a ^ m) :=
        coprime_div_gcd_pow_of_lt_two_pow (hB y hyB).1 (hB y hyB).2
      exact hcop_am.coprime_dvd_right (Nat.gcd_dvd_right y (a ^ m))
    have h_gcd_d : Nat.gcd x d = d := Nat.gcd_eq_right hx_dvd
    calc
      Nat.gcd x y = Nat.gcd x (d * u) := by rw [hy_eq]
      _ = Nat.gcd x d * Nat.gcd x u := hcop.symm.gcd_mul x
      _ = d * Nat.gcd x u := by rw [h_gcd_d]
      _ = Nat.gcd x (a ^ m) * Nat.gcd x (y / Nat.gcd y (a ^ m)) := by rw [h_eq]
  have h_block : ∀ d ∈ G, (F d).card * Y.card ≤ ((F d) * Y).card * (D * D) := by
    intro d _
    refine card_mul_le_card_mul_of_fiber_le (F d) Y (D * D) fun z hz => ?_
    rcases Finset.mem_mul.mp hz with ⟨x₀, hx₀, y₀, hy₀, rfl⟩
    have hx₀B : x₀ ∈ B := (Finset.mem_filter.mp hx₀).1
    have hy₀B : y₀ ∈ B := (Finset.mem_filter.mp hy₀).1
    have hx₀_d : Nat.gcd x₀ (a ^ m) = d := (Finset.mem_filter.mp hx₀).2
    have hy₀_d : Nat.gcd y₀ (a ^ m) = d₀ := (Finset.mem_filter.mp hy₀).2
    let u₀ := x₀ / Nat.gcd x₀ (a ^ m)
    let v₀ := y₀ / Nat.gcd y₀ (a ^ m)
    let P_z := ((F d) ×ˢ Y).filter (fun p => p.1 * p.2 = x₀ * y₀)
    let g : ℕ × ℕ → ℕ × ℕ := fun p => (Nat.gcd p.1 u₀, Nat.gcd p.2 v₀)
    have h_sub : P_z.image g ⊆
        (B.image (fun z => Nat.gcd z u₀)) ×ˢ (B.image (fun z => Nat.gcd z v₀)) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨x, y⟩, hp, rfl⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,
         Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1⟩
    have h_inj : Set.InjOn g (P_z : Set (ℕ × ℕ)) := by
      intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
      rcases Finset.mem_filter.mp hp₁ with ⟨hxy₁, hmul₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨hxy₂, hmul₂⟩
      rcases Finset.mem_product.mp hxy₁ with ⟨hx₁, hy₁⟩
      rcases Finset.mem_product.mp hxy₂ with ⟨hx₂, hy₂⟩
      dsimp at hmul₁ hmul₂
      have hx₁B : x₁ ∈ B := (Finset.mem_filter.mp hx₁).1
      have hy₁B : y₁ ∈ B := (Finset.mem_filter.mp hy₁).1
      have hx₂B : x₂ ∈ B := (Finset.mem_filter.mp hx₂).1
      have hy₂B : y₂ ∈ B := (Finset.mem_filter.mp hy₂).1
      have hx₁_d : Nat.gcd x₁ (a ^ m) = d := (Finset.mem_filter.mp hx₁).2
      have hy₁_d : Nat.gcd y₁ (a ^ m) = d₀ := (Finset.mem_filter.mp hy₁).2
      have hx₂_d : Nat.gcd x₂ (a ^ m) = d := (Finset.mem_filter.mp hx₂).2
      have hy₂_d : Nat.gcd y₂ (a ^ m) = d₀ := (Finset.mem_filter.mp hy₂).2
      have heq_u : Nat.gcd x₁ u₀ = Nat.gcd x₂ u₀ := congr_arg Prod.fst heq
      have heq_v : Nat.gcd y₁ v₀ = Nat.gcd y₂ v₀ := congr_arg Prod.snd heq
      have h_gcd_x : Nat.gcd x₁ x₀ = Nat.gcd x₂ x₀ := by
        rw [h_gcd_eq x₁ hx₁B x₀ hx₀B (hx₁_d.trans hx₀_d.symm),
          h_gcd_eq x₂ hx₂B x₀ hx₀B (hx₂_d.trans hx₀_d.symm), hx₁_d, hx₂_d, heq_u]
      have h_gcd_y : Nat.gcd y₁ y₀ = Nat.gcd y₂ y₀ := by
        rw [h_gcd_eq y₁ hy₁B y₀ hy₀B (hy₁_d.trans hy₀_d.symm),
          h_gcd_eq y₂ hy₂B y₀ hy₀B (hy₂_d.trans hy₀_d.symm), hy₁_d, hy₂_d, heq_v]
      have h_rel₁ := mul_gcd_eq_gcd_mul_of_mul_eq x₀ y₀ x₁ y₁ (hB y₁ hy₁B).1 hmul₁
      have h_rel₂ := mul_gcd_eq_gcd_mul_of_mul_eq x₀ y₀ x₂ y₂ (hB y₂ hy₂B).1 hmul₂
      have hy₀_pos : 0 < y₀ := (hB y₀ hy₀B).1
      have hg_pos : 0 < Nat.gcd y₁ y₀ := Nat.gcd_pos_of_pos_right y₁ hy₀_pos
      have hx_eq : x₁ = x₂ := by
        apply Nat.eq_of_mul_eq_mul_right hg_pos
        rw [h_rel₁, h_gcd_x, h_gcd_y, ← h_rel₂]
      subst hx_eq
      have hx₁_pos : 0 < x₁ := (hB x₁ hx₁B).1
      have hy_eq : y₁ = y₂ := Nat.eq_of_mul_eq_mul_left hx₁_pos (hmul₁.trans hmul₂.symm)
      subst hy_eq
      rfl
    rw [← Finset.card_image_of_injOn h_inj]
    exact (Finset.card_le_card h_sub).trans
      ((Finset.card_product _ _).le.trans (Nat.mul_le_mul (hD x₀ hx₀B) (hD y₀ hy₀B)))
  calc
    B.card * Y.card = (∑ d ∈ G, (F d).card) * Y.card := by rw [← h_part]
    _ = ∑ d ∈ G, (F d).card * Y.card := Finset.sum_mul _ _ _
    _ ≤ ∑ d ∈ G, ((F d) * Y).card * (D * D) := Finset.sum_le_sum h_block
    _ = (∑ d ∈ G, ((F d) * Y).card) * (D * D) := (Finset.sum_mul _ _ _).symm
    _ ≤ (B * B).card * (D * D) :=
      Nat.mul_le_mul_right (D * D) (sum_card_mul_ge_of_gcd_pow_mode B a m d₀ hd₀ hB)

/-- Prime-Step GCD Dichotomy: for any `w M p : ℕ` with `p.Prime`,
`Nat.gcd w (M * p)` is either `Nat.gcd w M` or `Nat.gcd w M * p`. -/
theorem gcd_mul_prime_eq_or (w M p : ℕ) (hp : p.Prime) :
    Nat.gcd w (M * p) = Nat.gcd w M ∨ Nat.gcd w (M * p) = Nat.gcd w M * p := by
  let d := Nat.gcd w M
  let d' := Nat.gcd w (M * p)
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · left
    have hw0 : w = 0 := Nat.eq_zero_of_gcd_eq_zero_left hd0
    have hM0 : M = 0 := Nat.eq_zero_of_gcd_eq_zero_right hd0
    dsimp [d, d'] at hd0 ⊢
    rw [hw0, hM0, zero_mul]
  · have hd_dvd_d' : d ∣ d' :=
      Nat.dvd_gcd (Nat.gcd_dvd_left w M) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right w M) p)
    have hd'_dvd_dp : d' ∣ d * p := by
      have h1 : d' ∣ w * p := dvd_mul_of_dvd_left (Nat.gcd_dvd_left w (M * p)) p
      have h2 : d' ∣ M * p := Nat.gcd_dvd_right w (M * p)
      have h3 : d' ∣ Nat.gcd (w * p) (M * p) := Nat.dvd_gcd h1 h2
      rwa [Nat.gcd_mul_right w p M] at h3
    rcases hd_dvd_d' with ⟨q, hq⟩
    have hq_dvd_p : q ∣ p := by
      apply Nat.dvd_of_mul_dvd_mul_left hd_pos
      rw [← hq]
      exact hd'_dvd_dp
    rcases (Nat.dvd_prime hp).mp hq_dvd_p with rfl | hq_eq
    · left
      change d' = d
      rw [hq, mul_one]
    · right
      rw [hq_eq] at hq
      exact hq

/-- Prime-Step GCD Doubling Bound: multiplying a modulus `M` by any prime `p` at most doubles the
number of distinct GCDs with elements of `W`. -/
theorem card_image_gcd_mul_prime_le_two_mul (W : Finset ℕ) (M p : ℕ) (hp : p.Prime) :
    (W.image (fun w => Nat.gcd w (M * p))).card ≤
      2 * (W.image (fun w => Nat.gcd w M)).card := by
  let G := W.image (fun w => Nat.gcd w M)
  have h_sub : W.image (fun w => Nat.gcd w (M * p)) ⊆ G ∪ G.image (fun d => d * p) := by
    intro d' hd'
    rcases Finset.mem_image.mp hd' with ⟨w, hwW, rfl⟩
    rcases gcd_mul_prime_eq_or w M p hp with h_eq | h_eq
    · exact Finset.mem_union_left _ (h_eq ▸ Finset.mem_image_of_mem _ hwW)
    · exact Finset.mem_union_right _
        (h_eq ▸ Finset.mem_image_of_mem (fun d => d * p) (Finset.mem_image_of_mem _ hwW))
  calc
    (W.image (fun w => Nat.gcd w (M * p))).card
      ≤ (G ∪ G.image (fun d => d * p)).card := Finset.card_le_card h_sub
    _ ≤ G.card + (G.image (fun d => d * p)).card := Finset.card_union_le _ _
    _ ≤ G.card + G.card := Nat.add_le_add_left Finset.card_image_le G.card
    _ = 2 * G.card := (two_mul G.card).symm

/-- Universal Smooth-Residue Simultaneous Disjointness: for any `W : Finset ℕ` and `d m r : ℕ` with
`0 < d`, `0 < m`, `Nat.Coprime r m`, and `∀ y ∈ W, d ∣ y → (y / d) % m = r % m → Nat.Coprime (y / d) d`,
letting `D = W.filter (fun y => d ∣ y ∧ (y / d) % m = r % m)` and `L = W \ D`, we have BOTH
`Disjoint (L + D) (D + D)` in `W + W` AND `Disjoint (L * D) (D * D)` in `W * W`. -/
theorem disjoint_add_and_mul_of_dvd_and_mod_eq (W : Finset ℕ) (d m r : ℕ)
    (hd_pos : 0 < d) (hm_pos : 0 < m) (hcop_r : Nat.Coprime r m)
    (hcop_d : ∀ y ∈ W, d ∣ y → (y / d) % m = r % m → Nat.Coprime (y / d) d) :
    let D := W.filter (fun y => d ∣ y ∧ (y / d) % m = r % m)
    let L := W \ D
    Disjoint (L + D) (D + D) ∧ Disjoint (L * D) (D * D) ∧
      (L + D).card + (D + D).card ≤ (W + W).card ∧
      (L * D).card + (D * D).card ≤ (W * W).card := by
  intro D L
  let r₀ := r % m
  have hr₀_lt : r₀ < m := Nat.mod_lt r hm_pos
  have hr₀_mod : r₀ % m = r₀ := Nat.mod_eq_of_lt hr₀_lt
  have hcop_mr₀ : Nat.Coprime m r₀ := by
    dsimp [r₀]
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec m r]
    exact hcop_r.symm
  have hD_sub : D ⊆ W := Finset.filter_subset _ _
  have hL_sub : L ⊆ W := Finset.sdiff_subset
  have h_disj_add : Disjoint (L + D) (D + D) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases Finset.mem_add.mp hz₁ with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_add.mp hz₂ with ⟨y₁, hy₁, y₂, hy₂, heq⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxW, hx_notD⟩
    rcases Finset.mem_filter.mp hy with ⟨_, hy_dvd, hy_mod⟩
    rcases Finset.mem_filter.mp hy₁ with ⟨_, hy₁_dvd, hy₁_mod⟩
    rcases Finset.mem_filter.mp hy₂ with ⟨_, hy₂_dvd, hy₂_mod⟩
    have hz_dvd : d ∣ x + y := heq ▸ Nat.dvd_add hy₁_dvd hy₂_dvd
    have hx_dvd : d ∣ x := (Nat.dvd_add_iff_left hy_dvd).mpr hz_dvd
    have hx_eq : d * (x / d) = x := Nat.mul_div_cancel' hx_dvd
    have hy_eq : d * (y / d) = y := Nat.mul_div_cancel' hy_dvd
    have hy₁_eq : d * (y₁ / d) = y₁ := Nat.mul_div_cancel' hy₁_dvd
    have hy₂_eq : d * (y₂ / d) = y₂ := Nat.mul_div_cancel' hy₂_dvd
    have h_div_sum : x / d + y / d = y₁ / d + y₂ / d := by
      apply Nat.eq_of_mul_eq_mul_left hd_pos
      calc
        d * (x / d + y / d) = d * (x / d) + d * (y / d) := Nat.mul_add d (x / d) (y / d)
        _ = x + y := by rw [hx_eq, hy_eq]
        _ = y₁ + y₂ := heq.symm
        _ = d * (y₁ / d) + d * (y₂ / d) := by rw [hy₁_eq, hy₂_eq]
        _ = d * (y₁ / d + y₂ / d) := (Nat.mul_add d (y₁ / d) (y₂ / d)).symm
    let a := x / d
    let b := y / d
    let c₁ := y₁ / d
    let c₂ := y₂ / d
    have ha_div := Nat.div_add_mod a m
    have hb_div := Nat.div_add_mod b m
    have hc₁_div := Nat.div_add_mod c₁ m
    have hc₂_div := Nat.div_add_mod c₂ m
    change b % m = r₀ at hy_mod
    change c₁ % m = r₀ at hy₁_mod
    change c₂ % m = r₀ at hy₂_mod
    rw [hy_mod] at hb_div
    rw [hy₁_mod] at hc₁_div
    rw [hy₂_mod] at hc₂_div
    have h_lin : a % m + m * (a / m + b / m) = r₀ + m * (c₁ / m + c₂ / m) := by
      have h_ab : a + b = c₁ + c₂ := h_div_sum
      have h_m1 : m * (a / m + b / m) = m * (a / m) + m * (b / m) := Nat.mul_add m (a / m) (b / m)
      have h_m2 : m * (c₁ / m + c₂ / m) = m * (c₁ / m) + m * (c₂ / m) := Nat.mul_add m (c₁ / m) (c₂ / m)
      omega
    have ha_mod : a % m = r₀ := by
      have h1 : (a % m + m * (a / m + b / m)) % m = a % m := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt a hm_pos)]
      have h2 : (r₀ + m * (c₁ / m + c₂ / m)) % m = r₀ := by
        rw [Nat.add_mul_mod_self_left, hr₀_mod]
      rw [← h1, h_lin, h2]
    exact hx_notD (Finset.mem_filter.mpr ⟨hxW, hx_dvd, ha_mod⟩)
  have h_disj_mul : Disjoint (L * D) (D * D) := by
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
    rcases Finset.mem_mul.mp hz₁ with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_mul.mp hz₂ with ⟨y₁, hy₁, y₂, hy₂, heq⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxW, hx_notD⟩
    rcases Finset.mem_filter.mp hy with ⟨hyW, hy_dvd, hy_mod⟩
    rcases Finset.mem_filter.mp hy₁ with ⟨_, hy₁_dvd, hy₁_mod⟩
    rcases Finset.mem_filter.mp hy₂ with ⟨_, hy₂_dvd, hy₂_mod⟩
    have hy_eq : d * (y / d) = y := Nat.mul_div_cancel' hy_dvd
    have hy₁_eq : d * (y₁ / d) = y₁ := Nat.mul_div_cancel' hy₁_dvd
    have hy₂_eq : d * (y₂ / d) = y₂ := Nat.mul_div_cancel' hy₂_dvd
    have hdd_dvd : d * d ∣ d * (x * (y / d)) := by
      have h_mul_eq : d * (x * (y / d)) = x * y := by
        calc
          d * (x * (y / d)) = x * (d * (y / d)) := by ring
          _ = x * y := by rw [hy_eq]
      rw [h_mul_eq, ← heq]
      exact mul_dvd_mul hy₁_dvd hy₂_dvd
    have hd_dvd_prod : d ∣ x * (y / d) := Nat.dvd_of_mul_dvd_mul_left hd_pos hdd_dvd
    have hx_dvd : d ∣ x := (hcop_d y hyW hy_dvd hy_mod).symm.dvd_of_dvd_mul_right hd_dvd_prod
    have hx_eq : d * (x / d) = x := Nat.mul_div_cancel' hx_dvd
    have h_div_mul : (x / d) * (y / d) = (y₁ / d) * (y₂ / d) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd_pos hd_pos)
      calc
        (d * d) * ((x / d) * (y / d)) = (d * (x / d)) * (d * (y / d)) := by ring
        _ = x * y := by rw [hx_eq, hy_eq]
        _ = y₁ * y₂ := heq.symm
        _ = (d * (y₁ / d)) * (d * (y₂ / d)) := by rw [hy₁_eq, hy₂_eq]
        _ = (d * d) * ((y₁ / d) * (y₂ / d)) := by ring
    have h_mod_mul : ((x / d) * r₀) % m = (r₀ * r₀) % m := by
      calc
        ((x / d) * r₀) % m = (((x / d) % m) * (r₀ % m)) % m := Nat.mul_mod (x / d) r₀ m
        _ = (((x / d) % m) * ((y / d) % m)) % m := by rw [hr₀_mod, hy_mod]
        _ = ((x / d) * (y / d)) % m := (Nat.mul_mod (x / d) (y / d) m).symm
        _ = ((y₁ / d) * (y₂ / d)) % m := by rw [h_div_mul]
        _ = (((y₁ / d) % m) * ((y₂ / d) % m)) % m := Nat.mul_mod (y₁ / d) (y₂ / d) m
        _ = ((r₀ % m) * (r₀ % m)) % m := by rw [hy₁_mod, hy₂_mod, hr₀_mod]
        _ = (r₀ * r₀) % m := (Nat.mul_mod r₀ r₀ m).symm
    have hx_mod_eq : (x / d) % m = r₀ % m :=
      Nat.ModEq.cancel_right_of_coprime hcop_mr₀ h_mod_mul
    rw [hr₀_mod] at hx_mod_eq
    exact hx_notD (Finset.mem_filter.mpr ⟨hxW, hx_dvd, hx_mod_eq⟩)
  have h_add_card : (L + D).card + (D + D).card ≤ (W + W).card := by
    rw [← Finset.card_union_of_disjoint h_disj_add]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.add_subset_add hL_sub hD_sub) (Finset.add_subset_add hD_sub hD_sub))
  have h_mul_card : (L * D).card + (D * D).card ≤ (W * W).card := by
    rw [← Finset.card_union_of_disjoint h_disj_mul]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.mul_subset_mul hL_sub hD_sub) (Finset.mul_subset_mul hD_sub hD_sub))
  exact ⟨h_disj_add, h_disj_mul, h_add_card, h_mul_card⟩

/-- Global Multiplicative Smooth-Rough Inequality: for any `B : Finset ℕ` with
`∀ y ∈ B, 0 < y ∧ y < 2 ^ m` and any `a D : ℕ`, if every `x ∈ B` has at most `D` internal
GCD-divisors in `B` for its `a`-rough part `x / Nat.gcd x (a ^ m)`, then
`B.card * B.card ≤ (B.image (fun x => Nat.gcd x (a ^ m))).card * (B * B).card * (D * D)`. -/
theorem card_sq_le_card_gcd_pow_mul_card_mul_mul_rough_gcd_sq
    (B : Finset ℕ) (a m D : ℕ)
    (hB : ∀ y ∈ B, 0 < y ∧ y < 2 ^ m)
    (hD : ∀ x ∈ B, (B.image (fun z => Nat.gcd z (x / Nat.gcd x (a ^ m)))).card ≤ D) :
    B.card * B.card ≤ (B.image (fun x => Nat.gcd x (a ^ m))).card * (B * B).card * (D * D) := by
  let G := B.image (fun x => Nat.gcd x (a ^ m))
  let F : ℕ → Finset ℕ := fun d => B.filter (fun x => Nat.gcd x (a ^ m) = d)
  have h_part : ∑ d ∈ G, (F d).card = B.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, G, F, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨Nat.gcd x (a ^ m), ⟨x, hx, rfl⟩, hx, rfl⟩⟩
    · intro d₁ _ d₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      exact (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2
  have h_step : ∀ d₀ ∈ G, B.card * (F d₀).card ≤ (B * B).card * (D * D) := by
    intro d₀ hd₀
    rcases Finset.mem_image.mp hd₀ with ⟨y₀, hy₀B, rfl⟩
    have hd₀_pos : 0 < Nat.gcd y₀ (a ^ m) :=
      Nat.gcd_pos_of_pos_left (a ^ m) (hB y₀ hy₀B).1
    exact card_mul_card_filter_gcd_pow_le_card_mul_mul_rough_gcd_sq B a m (Nat.gcd y₀ (a ^ m)) D
      hd₀_pos hB hD
  calc
    B.card * B.card = B.card * (∑ d₀ ∈ G, (F d₀).card) := by rw [← h_part]
    _ = ∑ d₀ ∈ G, B.card * (F d₀).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _d₀ ∈ G, (B * B).card * (D * D) := Finset.sum_le_sum h_step
    _ = G.card * ((B * B).card * (D * D)) := by rw [Finset.sum_const, smul_eq_mul]
    _ = G.card * (B * B).card * (D * D) := by ring

/-- Universal Smooth-Residue Slice Decomposition Theorem: for any `W : Finset ℕ` and
`d₀ m r₀ K : ℕ` with `0 < d₀`, `0 < m`, `Nat.Coprime r₀ m`, and
`∀ y ∈ W, d₀ ∣ y → (y / d₀) % m = r₀ % m → Nat.Coprime (y / d₀) d₀`,
let `D = W.filter (fun y => d₀ ∣ y ∧ (y / d₀) % m = r₀ % m)` and
`τ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x d₀, (x / Nat.gcd x d₀) % m)`.
Then the slices `W_p = W.filter (fun x => τ x = p)` (`p ∈ W.image τ`) have BOTH pairwise disjoint
sumsets `W_p + D` in `W + D` AND pairwise disjoint product sets `W_p * D` in `W * D`, and if
`∀ p ∈ W.image τ, W_p.card * D.card ≤ 2 * K * K`, then
`W.card * D.card ≤ 2 * K * ((W + D).card + (W * D).card)`. -/
theorem card_mul_le_card_add_add_card_mul_of_dvd_and_mod_eq (W : Finset ℕ) (d₀ m r₀ K : ℕ)
    (hd₀_pos : 0 < d₀) (hm_pos : 0 < m) (hcop_r : Nat.Coprime r₀ m)
    (hcop_d : ∀ y ∈ W, d₀ ∣ y → (y / d₀) % m = r₀ % m → Nat.Coprime (y / d₀) d₀) :
    let D := W.filter (fun y => d₀ ∣ y ∧ (y / d₀) % m = r₀ % m)
    let τ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x d₀, (x / Nat.gcd x d₀) % m)
    let I := W.image τ
    (∀ p ∈ I, (W.filter (fun x => τ x = p)).card * D.card ≤ 2 * K * K) →
      W.card * D.card ≤ 2 * K * ((W + D).card + (W * D).card) := by
  intro D τ I hK
  let r := r₀ % m
  have hr_lt : r < m := Nat.mod_lt r₀ hm_pos
  have hr_mod : r % m = r := Nat.mod_eq_of_lt hr_lt
  have hcop_mr : Nat.Coprime m r := by
    dsimp [r]
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec m r₀]
    exact hcop_r.symm
  let W_f : ℕ × ℕ → Finset ℕ := fun p => W.filter (fun x => τ x = p)
  have hW_sum : ∑ p ∈ I, (W_f p).card = W.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, I, W_f, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨τ x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
    · intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      exact (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2
  have h_gcd_add : ∀ x y : ℕ, d₀ ∣ y → Nat.gcd (x + y) d₀ = Nat.gcd x d₀ := by
    intro x y hy
    refine Nat.dvd_antisymm ?_ ?_
    · have h1 : Nat.gcd (x + y) d₀ ∣ x + y := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd (x + y) d₀ ∣ d₀ := Nat.gcd_dvd_right _ _
      exact Nat.dvd_gcd ((Nat.dvd_add_left (dvd_trans h2 hy)).mp h1) h2
    · have h1 : Nat.gcd x d₀ ∣ x := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd x d₀ ∣ d₀ := Nat.gcd_dvd_right _ _
      exact Nat.dvd_gcd (Nat.dvd_add h1 (dvd_trans h2 hy)) h2
  have h_disj_add : Set.PairwiseDisjoint (I : Set (ℕ × ℕ)) (fun p => W_f p + D) := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_add.mp hz₁ with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    rcases Finset.mem_add.mp hz₂ with ⟨x₂, hx₂, y₂, hy₂, heq⟩
    rcases Finset.mem_filter.mp hx₁ with ⟨_, hτ₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨_, hτ₂⟩
    rcases Finset.mem_filter.mp hy₁ with ⟨_, hy₁_dvd, hy₁_mod⟩
    rcases Finset.mem_filter.mp hy₂ with ⟨_, hy₂_dvd, hy₂_mod⟩
    have hd_eq : Nat.gcd x₁ d₀ = Nat.gcd x₂ d₀ := by
      rw [← h_gcd_add x₁ y₁ hy₁_dvd, ← h_gcd_add x₂ y₂ hy₂_dvd, heq]
    let d₁ := Nat.gcd x₁ d₀
    have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right x₁ hd₀_pos
    have hd₁_dvd_d₀ : d₁ ∣ d₀ := Nat.gcd_dvd_right x₁ d₀
    have hx₁_dvd : d₁ ∣ x₁ := Nat.gcd_dvd_left x₁ d₀
    have hx₂_dvd : d₁ ∣ x₂ := by
      change Nat.gcd x₁ d₀ ∣ x₂
      rw [hd_eq]
      exact Nat.gcd_dvd_left x₂ d₀
    let q₁ := d₀ / d₁
    have hq₁_eq : d₁ * q₁ = d₀ := Nat.mul_div_cancel' hd₁_dvd_d₀
    have hx₁_eq : d₁ * (x₁ / d₁) = x₁ := Nat.mul_div_cancel' hx₁_dvd
    have hx₂_eq : d₁ * (x₂ / d₁) = x₂ := Nat.mul_div_cancel' hx₂_dvd
    have hy₁_eq : d₀ * (y₁ / d₀) = y₁ := Nat.mul_div_cancel' hy₁_dvd
    have hy₂_eq : d₀ * (y₂ / d₀) = y₂ := Nat.mul_div_cancel' hy₂_dvd
    have h_div_sum : x₁ / d₁ + q₁ * (y₁ / d₀) = x₂ / d₁ + q₁ * (y₂ / d₀) := by
      apply Nat.eq_of_mul_eq_mul_left hd₁_pos
      calc
        d₁ * (x₁ / d₁ + q₁ * (y₁ / d₀))
          = d₁ * (x₁ / d₁) + (d₁ * q₁) * (y₁ / d₀) := by ring
        _ = x₁ + d₀ * (y₁ / d₀) := by rw [hx₁_eq, hq₁_eq]
        _ = x₁ + y₁ := by rw [hy₁_eq]
        _ = x₂ + y₂ := heq.symm
        _ = x₂ + d₀ * (y₂ / d₀) := by rw [hy₂_eq]
        _ = d₁ * (x₂ / d₁) + (d₁ * q₁) * (y₂ / d₀) := by rw [hx₂_eq, hq₁_eq]
        _ = d₁ * (x₂ / d₁ + q₁ * (y₂ / d₀)) := by ring
    let u := (x₁ / d₁) % m
    let v := (x₂ / d₁) % m
    let w := (q₁ * (y₁ / d₀)) % m
    have hw_eq : (q₁ * (y₂ / d₀)) % m = w := by
      dsimp [w]
      rw [Nat.mul_mod q₁ (y₂ / d₀) m, hy₂_mod, ← hy₁_mod, ← Nat.mul_mod q₁ (y₁ / d₀) m]
    have h_sum_mod : (u + w) % m = (v + w) % m := by
      dsimp [u, v, w]
      rw [← Nat.add_mod, h_div_sum, Nat.add_mod, hw_eq]
    have hu_lt : u < m := Nat.mod_lt (x₁ / d₁) hm_pos
    have hv_lt : v < m := Nat.mod_lt (x₂ / d₁) hm_pos
    have hw_lt : w < m := Nat.mod_lt (q₁ * (y₁ / d₀)) hm_pos
    have hu_case : (u + w) % m = u + w ∨ (u + w) % m + m = u + w := by
      by_cases h : u + w < m
      · left; exact Nat.mod_eq_of_lt h
      · right
        have h_ge : m ≤ u + w := Nat.le_of_not_lt h
        have h_lt : u + w - m < m := by omega
        have h_sub : (u + w) % m = u + w - m := by
          rw [Nat.mod_eq_sub_mod h_ge]
          exact Nat.mod_eq_of_lt h_lt
        omega
    have hv_case : (v + w) % m = v + w ∨ (v + w) % m + m = v + w := by
      by_cases h : v + w < m
      · left; exact Nat.mod_eq_of_lt h
      · right
        have h_ge : m ≤ v + w := Nat.le_of_not_lt h
        have h_lt : v + w - m < m := by omega
        have h_sub : (v + w) % m = v + w - m := by
          rw [Nat.mod_eq_sub_mod h_ge]
          exact Nat.mod_eq_of_lt h_lt
        omega
    have ha_mod : (x₁ / d₁) % m = (x₂ / d₁) % m := by
      change u = v
      rcases hu_case with hu1 | hu2 <;> rcases hv_case with hv1 | hv2 <;> omega
    have hτ_eq : τ x₁ = τ x₂ := by
      dsimp [τ]
      rw [← hd_eq]
      exact Prod.ext rfl ha_mod
    exact hτ₁.symm.trans (hτ_eq.trans hτ₂)
  have h_gcd_mul_sq : ∀ x : ℕ, ∀ y ∈ D, Nat.gcd (x * y) (d₀ * d₀) = Nat.gcd x d₀ * d₀ := by
    intro x y hy
    rcases Finset.mem_filter.mp hy with ⟨hyW, hy_dvd, hy_mod⟩
    let d := Nat.gcd x d₀
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right x hd₀_pos
    have hd_dvd_x : d ∣ x := Nat.gcd_dvd_left x d₀
    have hd_dvd_d₀ : d ∣ d₀ := Nat.gcd_dvd_right x d₀
    let u := x / d
    let q := d₀ / d
    let v := y / d₀
    have hx_eq : d * u = x := Nat.mul_div_cancel' hd_dvd_x
    have hd₀_eq : d * q = d₀ := Nat.mul_div_cancel' hd_dvd_d₀
    have hy_eq : d₀ * v = y := Nat.mul_div_cancel' hy_dvd
    have hcop_uq : Nat.Coprime u q := Nat.coprime_div_gcd_div_gcd hd_pos
    have hcop_vd₀ : Nat.Coprime v d₀ := hcop_d y hyW hy_dvd hy_mod
    have hcop_vq : Nat.Coprime v q := hcop_vd₀.coprime_dvd_right (Nat.div_dvd_of_dvd hd_dvd_d₀)
    have hcop_uv_q : Nat.Coprime (u * v) q := hcop_uq.mul_left hcop_vq
    have h_xy : x * y = (d * d₀) * (u * v) := by
      calc
        x * y = (d * u) * (d₀ * v) := by rw [hx_eq, hy_eq]
        _ = (d * d₀) * (u * v) := by ring
    have h_d₀_sq : d₀ * d₀ = (d * d₀) * q := by
      calc
        d₀ * d₀ = (d * q) * d₀ := by nth_rw 1 [← hd₀_eq]
        _ = (d * d₀) * q := by ring
    rw [h_xy, h_d₀_sq, Nat.gcd_mul_left, hcop_uv_q.gcd_eq_one, mul_one]
  have h_disj_mul : Set.PairwiseDisjoint (I : Set (ℕ × ℕ)) (fun p => W_f p * D) := by
    intro p₁ _ p₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_mul.mp hz₁ with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
    rcases Finset.mem_mul.mp hz₂ with ⟨x₂, hx₂, y₂, hy₂, heq⟩
    rcases Finset.mem_filter.mp hx₁ with ⟨_, hτ₁⟩
    rcases Finset.mem_filter.mp hx₂ with ⟨_, hτ₂⟩
    have hd_mul_eq : Nat.gcd x₁ d₀ * d₀ = Nat.gcd x₂ d₀ * d₀ := by
      rw [← h_gcd_mul_sq x₁ y₁ hy₁, ← h_gcd_mul_sq x₂ y₂ hy₂, heq]
    have hd_eq : Nat.gcd x₁ d₀ = Nat.gcd x₂ d₀ :=
      Nat.eq_of_mul_eq_mul_right hd₀_pos hd_mul_eq
    let d₁ := Nat.gcd x₁ d₀
    have hd₁_pos : 0 < d₁ := Nat.gcd_pos_of_pos_right x₁ hd₀_pos
    have hx₁_dvd : d₁ ∣ x₁ := Nat.gcd_dvd_left x₁ d₀
    have hx₂_dvd : d₁ ∣ x₂ := by
      change Nat.gcd x₁ d₀ ∣ x₂
      rw [hd_eq]
      exact Nat.gcd_dvd_left x₂ d₀
    rcases Finset.mem_filter.mp hy₁ with ⟨_, hy₁_dvd, hy₁_mod⟩
    rcases Finset.mem_filter.mp hy₂ with ⟨_, hy₂_dvd, hy₂_mod⟩
    have hx₁_eq : d₁ * (x₁ / d₁) = x₁ := Nat.mul_div_cancel' hx₁_dvd
    have hx₂_eq : d₁ * (x₂ / d₁) = x₂ := Nat.mul_div_cancel' hx₂_dvd
    have hy₁_eq : d₀ * (y₁ / d₀) = y₁ := Nat.mul_div_cancel' hy₁_dvd
    have hy₂_eq : d₀ * (y₂ / d₀) = y₂ := Nat.mul_div_cancel' hy₂_dvd
    have h_div_mul : (x₁ / d₁) * (y₁ / d₀) = (x₂ / d₁) * (y₂ / d₀) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd₁_pos hd₀_pos)
      calc
        (d₁ * d₀) * ((x₁ / d₁) * (y₁ / d₀)) = (d₁ * (x₁ / d₁)) * (d₀ * (y₁ / d₀)) := by ring
        _ = x₁ * y₁ := by rw [hx₁_eq, hy₁_eq]
        _ = x₂ * y₂ := heq.symm
        _ = (d₁ * (x₂ / d₁)) * (d₀ * (y₂ / d₀)) := by rw [hx₂_eq, hy₂_eq]
        _ = (d₁ * d₀) * ((x₂ / d₁) * (y₂ / d₀)) := by ring
    have h_mod_mul : ((x₁ / d₁) * r) % m = ((x₂ / d₁) * r) % m := by
      calc
        ((x₁ / d₁) * r) % m = (((x₁ / d₁) % m) * (r % m)) % m := Nat.mul_mod (x₁ / d₁) r m
        _ = (((x₁ / d₁) % m) * ((y₁ / d₀) % m)) % m := by rw [hr_mod, hy₁_mod]
        _ = ((x₁ / d₁) * (y₁ / d₀)) % m := (Nat.mul_mod (x₁ / d₁) (y₁ / d₀) m).symm
        _ = ((x₂ / d₁) * (y₂ / d₀)) % m := by rw [h_div_mul]
        _ = (((x₂ / d₁) % m) * ((y₂ / d₀) % m)) % m := Nat.mul_mod (x₂ / d₁) (y₂ / d₀) m
        _ = (((x₂ / d₁) % m) * (r % m)) % m := by rw [hy₂_mod, hr_mod]
        _ = ((x₂ / d₁) * r) % m := (Nat.mul_mod (x₂ / d₁) r m).symm
    have ha_mod : (x₁ / d₁) % m = (x₂ / d₁) % m :=
      Nat.ModEq.cancel_right_of_coprime hcop_mr h_mod_mul
    have hτ_eq : τ x₁ = τ x₂ := by
      dsimp [τ]
      rw [← hd_eq]
      exact Prod.ext rfl ha_mod
    exact hτ₁.symm.trans (hτ_eq.trans hτ₂)
  have h_add_sum : ∑ p ∈ I, ((W_f p) + D).card ≤ (W + D).card := by
    rw [← Finset.card_biUnion h_disj_add]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨p, _, hzp⟩
    exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.Subset.refl D) hzp
  have h_mul_sum : ∑ p ∈ I, ((W_f p) * D).card ≤ (W * D).card := by
    rw [← Finset.card_biUnion h_disj_mul]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨p, _, hzp⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.Subset.refl D) hzp
  have h_step : ∀ p ∈ I, (W_f p).card * D.card ≤ 2 * K * (((W_f p) + D).card + ((W_f p) * D).card) := by
    intro p hp
    exact card_mul_le_card_add_add_card_mul_of_le_sq (W_f p) D K (hK p hp)
  have h_sum := Finset.sum_le_sum h_step
  rw [← Finset.sum_mul, hW_sum, ← Finset.mul_sum, Finset.sum_add_distrib] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left (2 * K) (Nat.add_le_add h_add_sum h_mul_sum))

/-- Diagonal Smooth-GCD Product-Set Disjointness: for any `B : Finset ℕ` with
`∀ y ∈ B, 0 < y ∧ y < 2 ^ m` and any `a : ℕ`, the diagonal product sets
`(B.filter (fun x => Nat.gcd x (a ^ m) = d)) * (B.filter (fun x => Nat.gcd x (a ^ m) = d))`
(`d ∈ B.image (fun x => Nat.gcd x (a ^ m))`) are pairwise disjoint subsets of `B * B`. -/
theorem sum_card_mul_ge_of_gcd_pow_diag (B : Finset ℕ) (a m : ℕ)
    (hB : ∀ y ∈ B, 0 < y ∧ y < 2 ^ m) :
    ∑ d ∈ B.image (fun x => Nat.gcd x (a ^ m)),
      ((B.filter (fun x => Nat.gcd x (a ^ m) = d)) *
        (B.filter (fun x => Nat.gcd x (a ^ m) = d))).card ≤ (B * B).card := by
  let G := B.image (fun x => Nat.gcd x (a ^ m))
  let F : ℕ → Finset ℕ := fun d => B.filter (fun x => Nat.gcd x (a ^ m) = d)
  let S : ℕ → Finset ℕ := fun d => F d * F d
  have h_sig : ∀ d ∈ G, ∀ z ∈ S d, Nat.gcd z ((a ^ m) * (a ^ m)) = d * d := by
    intro d _ z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxB, hxd⟩
    rcases Finset.mem_filter.mp hy with ⟨hyB, hyd⟩
    have hcop_x : Nat.Coprime (x / Nat.gcd x (a ^ m)) (a ^ m) :=
      coprime_div_gcd_pow_of_lt_two_pow (hB x hxB).1 (hB x hxB).2
    have hcop_y : Nat.Coprime (y / Nat.gcd y (a ^ m)) (a ^ m) :=
      coprime_div_gcd_pow_of_lt_two_pow (hB y hyB).1 (hB y hyB).2
    rw [gcd_mul_sq_eq_gcd_mul_gcd_of_coprime_div hcop_x hcop_y, hxd, hyd]
  have h_disj : Set.PairwiseDisjoint (G : Set ℕ) S := by
    intro d₁ hd₁ d₂ hd₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have heq : d₁ * d₁ = d₂ * d₂ := (h_sig d₁ hd₁ z hz₁).symm.trans (h_sig d₂ hd₂ z hz₂)
    exact Nat.mul_self_inj.mp heq
  have h_sub : G.biUnion S ⊆ B * B := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨d, _, hzd⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzd
  rw [← Finset.card_biUnion h_disj]
  exact Finset.card_le_card h_sub

/-- Prime-Power Divisibility-Chain Sum-Product Theorem: for any `B : Finset ℕ` with
`∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and any prime `p`, combining `card_sq_le_card_add_of_dvd_chain_le`
along `M r = p ^ r` with `card_gcd_pow_mul_card_filter_le_card_mul` yields unconditionally
`(B.image (fun x => Nat.gcd x (p ^ m))).card * (B.card * B.card) ≤
  (B * B).card * (B.card + 2 * (B + B).card)`. -/
theorem card_gcd_pow_mul_card_sq_le_card_add_mul_card_mul (B : Finset ℕ) (p m : ℕ)
    (hp : p.Prime) (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m) :
    (B.image (fun x => Nat.gcd x (p ^ m))).card * (B.card * B.card) ≤
      (B * B).card * (B.card + 2 * (B + B).card) := by
  let M : ℕ → ℕ := fun i => p ^ i
  let L : ℕ → Finset ℕ := fun i => B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))
  let K := (Finset.range m).sup (fun i => (L i).card)
  have hdvd : ∀ i j, i ≤ j → M i ∣ M j := fun i j hij => pow_dvd_pow p hij
  have hB0 : ∀ x ∈ B, M 0 ∣ x := fun x _ => one_dvd x
  have hBm : ∀ x ∈ B, ¬(M m ∣ x) := by
    intro x hx hdvd_m
    have hx_pos : 0 < x := (hB x hx).1
    have hx_lt : x < 2 ^ m := (hB x hx).2
    have h2_le_p : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
    have hpm_le_x : p ^ m ≤ x := Nat.le_of_dvd hx_pos hdvd_m
    omega
  have hK : ∀ i < m, (L i).card ≤ K := by
    intro i hi
    exact Finset.le_sup (f := fun i => (L i).card) (Finset.mem_range.mpr hi)
  have h_chain := card_sq_le_card_add_of_dvd_chain_le B M hdvd m K hB0 hBm hK
  let G := B.image (fun x => Nat.gcd x (p ^ m))
  have h_L_sub : ∀ i < m, L i ⊆ B.filter (fun y => Nat.gcd y (p ^ m) = p ^ i) := by
    intro i hi x hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, h_dvd_i, h_ndvd_succ⟩
    refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
    have hg_dvd_pm : Nat.gcd x (p ^ m) ∣ p ^ m := Nat.gcd_dvd_right x (p ^ m)
    rcases (Nat.dvd_prime_pow hp).mp hg_dvd_pm with ⟨k, hk_le, hg_eq⟩
    have hpi_dvd_g : p ^ i ∣ Nat.gcd x (p ^ m) :=
      Nat.dvd_gcd h_dvd_i (pow_dvd_pow p (Nat.le_of_lt hi))
    rw [hg_eq] at hpi_dvd_g
    have hi_le_k : i ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpi_dvd_g
    have hk_le_i : k ≤ i := by
      by_contra h_gt
      have hi1_le_k : i + 1 ≤ k := by omega
      have h_dvd_g : p ^ (i + 1) ∣ Nat.gcd x (p ^ m) := by
        rw [hg_eq]
        exact pow_dvd_pow p hi1_le_k
      exact h_ndvd_succ (dvd_trans h_dvd_g (Nat.gcd_dvd_left x (p ^ m)))
    have hk_eq : k = i := le_antisymm hk_le_i hi_le_k
    rw [hg_eq, hk_eq]
  have h_GK_le : G.card * K ≤ (B * B).card := by
    rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
    · rw [hK0, mul_zero]
      exact Nat.zero_le _
    · have h_sup_mem : ∃ i ∈ Finset.range m, (L i).card = K := by
        by_contra h_none
        push Not at h_none
        have h_lt : K < K := by
          have h_le : K ≤ K - 1 := by
            refine Finset.sup_le fun i hi => ?_
            have h_le_i : (L i).card ≤ K := Finset.le_sup (f := fun i => (L i).card) hi
            have h_ne_i : (L i).card ≠ K := h_none i hi
            omega
          omega
        omega
      rcases h_sup_mem with ⟨i, hi_mem, hi_eq⟩
      have hi_lt : i < m := Finset.mem_range.mp hi_mem
      have hpi_pos : 0 < p ^ i := pow_pos hp.pos i
      rw [← hi_eq]
      calc
        G.card * (L i).card
          ≤ G.card * (B.filter (fun y => Nat.gcd y (p ^ m) = p ^ i)).card :=
            Nat.mul_le_mul_left G.card (Finset.card_le_card (h_L_sub i hi_lt))
        _ ≤ (B * B).card := card_gcd_pow_mul_card_filter_le_card_mul B p m (p ^ i) hpi_pos hB
  calc
    G.card * (B.card * B.card)
      ≤ G.card * (K * (B.card + 2 * (B + B).card)) := Nat.mul_le_mul_left G.card h_chain
    _ = (G.card * K) * (B.card + 2 * (B + B).card) := (mul_assoc _ _ _).symm
    _ ≤ (B * B).card * (B.card + 2 * (B + B).card) :=
      Nat.mul_le_mul_right (B.card + 2 * (B + B).card) h_GK_le

/-- Scale-Invariant Layer-Count Injectivity Theorem: along any divisibility chain `M : ℕ → ℕ`
(`∀ i j, i ≤ j → M i ∣ M j`), the number of nonempty layers
`L i = W.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))` for `i < r` is at most
`(W.image (fun x => Nat.gcd x (M r))).card`, completely independent of `r` and `max W`. -/
theorem card_filter_nonempty_le_card_image_gcd (W : Finset ℕ) (M : ℕ → ℕ) (r : ℕ)
    (hdvd : ∀ i j, i ≤ j → M i ∣ M j) :
    ((Finset.range r).filter (fun i =>
      (W.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))).Nonempty)).card ≤
      (W.image (fun x => Nat.gcd x (M r))).card := by
  let L : ℕ → Finset ℕ := fun i => W.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))
  let I := (Finset.range r).filter (fun i => (L i).Nonempty)
  let f : ℕ → ℕ := fun i =>
    if h : (L i).Nonempty then Nat.gcd (h.choose) (M r) else 0
  have hf_mem : ∀ i ∈ I, f i ∈ W.image (fun x => Nat.gcd x (M r)) := by
    intro i hi
    have h_ne : (L i).Nonempty := (Finset.mem_filter.mp hi).2
    have hx_mem : h_ne.choose ∈ L i := h_ne.choose_spec
    have hxW : h_ne.choose ∈ W := (Finset.mem_filter.mp hx_mem).1
    dsimp [f]
    rw [dif_pos h_ne]
    exact Finset.mem_image_of_mem _ hxW
  have hf_prop : ∀ i ∈ I, M i ∣ f i ∧ ¬(M (i + 1) ∣ f i) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_r, h_ne⟩
    have hi_lt : i < r := Finset.mem_range.mp hi_r
    have hx_mem : h_ne.choose ∈ L i := h_ne.choose_spec
    rcases Finset.mem_filter.mp hx_mem with ⟨_, h_dvd_i, h_ndvd_succ⟩
    dsimp [f]
    rw [dif_pos h_ne]
    refine ⟨Nat.dvd_gcd h_dvd_i (hdvd i r (Nat.le_of_lt hi_lt)), fun h_contra => ?_⟩
    exact h_ndvd_succ (dvd_trans h_contra (Nat.gcd_dvd_left _ (M r)))
  have h_inj : Set.InjOn f (I : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso
      have h1 := (hf_prop i₁ hi₁).2
      have h2 := (hf_prop i₂ hi₂).1
      rw [heq] at h1
      exact h1 (dvd_trans (hdvd (i₁ + 1) i₂ hlt) h2)
    · rfl
    · exfalso
      have h1 := (hf_prop i₂ hi₂).2
      have h2 := (hf_prop i₁ hi₁).1
      rw [← heq] at h1
      exact h1 (dvd_trans (hdvd (i₂ + 1) i₁ hgt) h2)
  have h_sub : I.image f ⊆ W.image (fun x => Nat.gcd x (M r)) := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    exact hf_mem i hi
  rw [← Finset.card_image_of_injOn h_inj]
  exact Finset.card_le_card h_sub

/-- Odd-Prime Tree 3-Way Simultaneous Additive and Multiplicative Disjointness:
if `p.Prime`, `p % 2 = 1`, `1 ≤ k`, `Nat.Coprime r₀ p`, and `∀ w ∈ W, w % (p ^ k) = r₀ % (p ^ k)`,
then for any two distinct children `0 ≤ i₀ < i₁ < p` at level `k + 1`, with `r = r₀ % (p ^ k)`,
`A₀ = W.filter (fun w => w % (p ^ (k + 1)) = r + (p ^ k) * i₀)`, and
`A₁ = W.filter (fun w => w % (p ^ (k + 1)) = r + (p ^ k) * i₁)`, the three sumsets
`A₀ + A₀`, `A₁ + A₁`, `A₀ + A₁` are pairwise disjoint in `W + W` AND the three product sets
`A₀ * A₀`, `A₁ * A₁`, `A₀ * A₁` are pairwise disjoint in `W * W`. -/
theorem disjoint_add_and_mul_of_coprime_mod_prime_pow (W : Finset ℕ) (p k r₀ i₀ i₁ : ℕ)
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hcop : Nat.Coprime r₀ p)
    (hi₀₁ : i₀ < i₁) (hi₁p : i₁ < p)
    (hW : ∀ w ∈ W, w % (p ^ k) = r₀ % (p ^ k)) :
    let M := p ^ k
    let M' := p ^ (k + 1)
    let r := r₀ % M
    let A₀ := W.filter (fun w => w % M' = r + M * i₀)
    let A₁ := W.filter (fun w => w % M' = r + M * i₁)
    Disjoint (A₀ + A₀) (A₁ + A₁) ∧
      Disjoint (A₀ + A₁) ((A₀ + A₀) ∪ (A₁ + A₁)) ∧
      Disjoint (A₀ * A₀) (A₁ * A₁) ∧
      Disjoint (A₀ * A₁) ((A₀ * A₀) ∪ (A₁ * A₁)) ∧
      (A₀ + A₀).card + (A₁ + A₁).card + (A₀ + A₁).card ≤ (W + W).card ∧
      (A₀ * A₀).card + (A₁ * A₁).card + (A₀ * A₁).card ≤ (W * W).card := by
  intro M M' r A₀ A₁
  have hp_pos : 0 < p := hp.pos
  have hM_pos : 0 < M := pow_pos hp_pos k
  have hM'_eq : M' = M * p := pow_succ p k
  have hM'_pos : 0 < M' := pow_pos hp_pos (k + 1)
  have hp_dvd_M : p ∣ M := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    exact ⟨p ^ k', pow_succ' p k'⟩
  have hcop_r_p : Nat.Coprime r p := by
    have h_mod : r % p = r₀ % p := Nat.mod_mod_of_dvd r₀ hp_dvd_M
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec p r, h_mod, ← Nat.gcd_rec p r₀, Nat.gcd_comm]
    exact hcop
  have hcop_M'_r : Nat.Coprime M' r := (hcop_r_p.pow_right (k + 1)).symm
  have hcop_2_p : Nat.Coprime 2 p := by
    refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => ?_
    have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
    omega
  have hA₀_sub : A₀ ⊆ W := Finset.filter_subset _ _
  have hA₁_sub : A₁ ⊆ W := Finset.filter_subset _ _
  have h_add_A₀ : ∀ z ∈ A₀ + A₀, z % M' = (2 * r + M * (2 * i₀)) % M' := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx_mod : x % M' = r + M * i₀ := (Finset.mem_filter.mp hx).2
    have hy_mod : y % M' = r + M * i₀ := (Finset.mem_filter.mp hy).2
    have h_eq : (r + M * i₀) + (r + M * i₀) = 2 * r + M * (2 * i₀) := by ring
    rw [Nat.add_mod, hx_mod, hy_mod, h_eq]
  have h_add_A₁ : ∀ z ∈ A₁ + A₁, z % M' = (2 * r + M * (2 * i₁)) % M' := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx_mod : x % M' = r + M * i₁ := (Finset.mem_filter.mp hx).2
    have hy_mod : y % M' = r + M * i₁ := (Finset.mem_filter.mp hy).2
    have h_eq : (r + M * i₁) + (r + M * i₁) = 2 * r + M * (2 * i₁) := by ring
    rw [Nat.add_mod, hx_mod, hy_mod, h_eq]
  have h_add_A₀₁ : ∀ z ∈ A₀ + A₁, z % M' = (2 * r + M * (i₀ + i₁)) % M' := by
    intro z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx_mod : x % M' = r + M * i₀ := (Finset.mem_filter.mp hx).2
    have hy_mod : y % M' = r + M * i₁ := (Finset.mem_filter.mp hy).2
    have h_eq : (r + M * i₀) + (r + M * i₁) = 2 * r + M * (i₀ + i₁) := by ring
    rw [Nat.add_mod, hx_mod, hy_mod, h_eq]
  have h_mod_ne_of_lt : ∀ a b : ℕ, a ≤ b → ¬(p ∣ b - a) →
      (2 * r + M * a) % M' ≠ (2 * r + M * b) % M' := by
    intro a b hle hndvd heq
    apply hndvd
    have h1 := Nat.div_add_mod (2 * r + M * a) M'
    have h2 := Nat.div_add_mod (2 * r + M * b) M'
    have h_le_M : 2 * r + M * a ≤ 2 * r + M * b :=
      Nat.add_le_add_left (Nat.mul_le_mul_left M hle) (2 * r)
    have hM'_dvd : M' ∣ (2 * r + M * b) - (2 * r + M * a) := by
      refine ⟨(2 * r + M * b) / M' - (2 * r + M * a) / M', ?_⟩
      rw [Nat.mul_sub]
      omega
    have h_sub_eq : (2 * r + M * b) - (2 * r + M * a) = M * (b - a) := by
      rw [Nat.add_sub_add_left, ← Nat.mul_sub]
    rw [h_sub_eq, hM'_eq] at hM'_dvd
    exact Nat.dvd_of_mul_dvd_mul_left hM_pos hM'_dvd
  have h_ndvd_diff : ¬(p ∣ i₁ - i₀) := by
    intro hdvd
    have h_zero : i₁ - i₀ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have h_ndvd_two_diff : ¬(p ∣ 2 * i₁ - 2 * i₀) := by
    intro hdvd
    rw [← Nat.mul_sub] at hdvd
    exact h_ndvd_diff (hcop_2_p.symm.dvd_of_dvd_mul_left hdvd)
  have h_ne_00_11 : (2 * r + M * (2 * i₀)) % M' ≠ (2 * r + M * (2 * i₁)) % M' :=
    h_mod_ne_of_lt (2 * i₀) (2 * i₁) (by omega) h_ndvd_two_diff
  have h_ne_00_01 : (2 * r + M * (2 * i₀)) % M' ≠ (2 * r + M * (i₀ + i₁)) % M' := by
    refine h_mod_ne_of_lt (2 * i₀) (i₀ + i₁) (by omega) ?_
    have h_eq : i₀ + i₁ - 2 * i₀ = i₁ - i₀ := by omega
    rwa [h_eq]
  have h_ne_01_11 : (2 * r + M * (i₀ + i₁)) % M' ≠ (2 * r + M * (2 * i₁)) % M' := by
    refine h_mod_ne_of_lt (i₀ + i₁) (2 * i₁) (by omega) ?_
    have h_eq : 2 * i₁ - (i₀ + i₁) = i₁ - i₀ := by omega
    rwa [h_eq]
  have h_disj_add_01 : Disjoint (A₀ + A₀) (A₁ + A₁) := by
    refine Finset.disjoint_left.mpr fun z hz₀ hz₁ => ?_
    exact h_ne_00_11 ((h_add_A₀ z hz₀).symm.trans (h_add_A₁ z hz₁))
  have h_disj_add_cross : Disjoint (A₀ + A₁) ((A₀ + A₀) ∪ (A₁ + A₁)) := by
    refine Finset.disjoint_left.mpr fun z hz_cross hz_diag => ?_
    rcases Finset.mem_union.mp hz_diag with hz₀ | hz₁
    · exact h_ne_00_01 ((h_add_A₀ z hz₀).symm.trans (h_add_A₀₁ z hz_cross))
    · exact h_ne_01_11 ((h_add_A₀₁ z hz_cross).symm.trans (h_add_A₁ z hz₁))
  have h_quad_id : ∀ x ∈ W, ∀ y ∈ W, (x * y + r * r) % M' = ((x + y) * r) % M' := by
    intro x hx y hy
    have hx_eq : M * (x / M) + r = x := by
      dsimp [r, M]
      rw [← hW x hx]
      exact Nat.div_add_mod x (p ^ k)
    have hy_eq : M * (y / M) + r = y := by
      dsimp [r, M]
      rw [← hW y hy]
      exact Nat.div_add_mod y (p ^ k)
    rcases hp_dvd_M with ⟨m', hm'⟩
    have h_alg : x * y + r * r = (x + y) * r + M' * (m' * ((x / M) * (y / M))) := by
      calc
        x * y + r * r = (M * (x / M) + r) * (M * (y / M) + r) + r * r := by
          nth_rw 1 [← hx_eq, ← hy_eq]
        _ = (M * (x / M) + r + (M * (y / M) + r)) * r + M * M * ((x / M) * (y / M)) := by ring
        _ = (x + y) * r + M * (p * m') * ((x / M) * (y / M)) := by
          rw [hx_eq, hy_eq]
          nth_rw 2 [hm']
        _ = (x + y) * r + (M * p) * (m' * ((x / M) * (y / M))) := by ring
        _ = (x + y) * r + M' * (m' * ((x / M) * (y / M))) := by rw [← hM'_eq]
    rw [h_alg, Nat.add_mul_mod_self_left]
  have h_mul_A₀ : ∀ z ∈ A₀ * A₀, (z + r * r) % M' = ((2 * r + M * (2 * i₀)) * r) % M' := by
    intro z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    have h_sum_mem : x + y ∈ A₀ + A₀ := Finset.add_mem_add hx hy
    rw [h_quad_id x (hA₀_sub hx) y (hA₀_sub hy), Nat.mul_mod,
      h_add_A₀ (x + y) h_sum_mem, ← Nat.mul_mod]
  have h_mul_A₁ : ∀ z ∈ A₁ * A₁, (z + r * r) % M' = ((2 * r + M * (2 * i₁)) * r) % M' := by
    intro z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    have h_sum_mem : x + y ∈ A₁ + A₁ := Finset.add_mem_add hx hy
    rw [h_quad_id x (hA₁_sub hx) y (hA₁_sub hy), Nat.mul_mod,
      h_add_A₁ (x + y) h_sum_mem, ← Nat.mul_mod]
  have h_mul_A₀₁ : ∀ z ∈ A₀ * A₁, (z + r * r) % M' = ((2 * r + M * (i₀ + i₁)) * r) % M' := by
    intro z hz
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    have h_sum_mem : x + y ∈ A₀ + A₁ := Finset.add_mem_add hx hy
    rw [h_quad_id x (hA₀_sub hx) y (hA₁_sub hy), Nat.mul_mod,
      h_add_A₀₁ (x + y) h_sum_mem, ← Nat.mul_mod]
  have h_disj_mul_01 : Disjoint (A₀ * A₀) (A₁ * A₁) := by
    refine Finset.disjoint_left.mpr fun z hz₀ hz₁ => ?_
    have h_eq := (h_mul_A₀ z hz₀).symm.trans (h_mul_A₁ z hz₁)
    exact h_ne_00_11 (Nat.ModEq.cancel_right_of_coprime hcop_M'_r h_eq)
  have h_disj_mul_cross : Disjoint (A₀ * A₁) ((A₀ * A₀) ∪ (A₁ * A₁)) := by
    refine Finset.disjoint_left.mpr fun z hz_cross hz_diag => ?_
    rcases Finset.mem_union.mp hz_diag with hz₀ | hz₁
    · have h_eq := (h_mul_A₀ z hz₀).symm.trans (h_mul_A₀₁ z hz_cross)
      exact h_ne_00_01 (Nat.ModEq.cancel_right_of_coprime hcop_M'_r h_eq)
    · have h_eq := (h_mul_A₀₁ z hz_cross).symm.trans (h_mul_A₁ z hz₁)
      exact h_ne_01_11 (Nat.ModEq.cancel_right_of_coprime hcop_M'_r h_eq)
  have h_add_card : (A₀ + A₀).card + (A₁ + A₁).card + (A₀ + A₁).card ≤ (W + W).card := by
    have h_u1 : ((A₀ + A₀) ∪ (A₁ + A₁)).card = (A₀ + A₀).card + (A₁ + A₁).card :=
      Finset.card_union_of_disjoint h_disj_add_01
    have h_u2 : ((A₀ + A₁) ∪ ((A₀ + A₀) ∪ (A₁ + A₁))).card =
        (A₀ + A₁).card + ((A₀ + A₀).card + (A₁ + A₁).card) := by
      rw [Finset.card_union_of_disjoint h_disj_add_cross, h_u1]
    have h_sub : (A₀ + A₁) ∪ ((A₀ + A₀) ∪ (A₁ + A₁)) ⊆ W + W :=
      Finset.union_subset (Finset.add_subset_add hA₀_sub hA₁_sub)
        (Finset.union_subset (Finset.add_subset_add hA₀_sub hA₀_sub)
          (Finset.add_subset_add hA₁_sub hA₁_sub))
    have h_le := Finset.card_le_card h_sub
    omega
  have h_mul_card : (A₀ * A₀).card + (A₁ * A₁).card + (A₀ * A₁).card ≤ (W * W).card := by
    have h_u1 : ((A₀ * A₀) ∪ (A₁ * A₁)).card = (A₀ * A₀).card + (A₁ * A₁).card :=
      Finset.card_union_of_disjoint h_disj_mul_01
    have h_u2 : ((A₀ * A₁) ∪ ((A₀ * A₀) ∪ (A₁ * A₁))).card =
        (A₀ * A₁).card + ((A₀ * A₀).card + (A₁ * A₁).card) := by
      rw [Finset.card_union_of_disjoint h_disj_mul_cross, h_u1]
    have h_sub : (A₀ * A₁) ∪ ((A₀ * A₀) ∪ (A₁ * A₁)) ⊆ W * W :=
      Finset.union_subset (Finset.mul_subset_mul hA₀_sub hA₁_sub)
        (Finset.union_subset (Finset.mul_subset_mul hA₀_sub hA₀_sub)
          (Finset.mul_subset_mul hA₁_sub hA₁_sub))
    have h_le := Finset.card_le_card h_sub
    omega
  exact ⟨h_disj_add_01, h_disj_add_cross, h_disj_mul_01, h_disj_mul_cross, h_add_card, h_mul_card⟩

/-- Compressed Prime-Step Divisibility-Chain Product Disjointness: if `M : ℕ → ℕ` is a divisibility
chain (`∀ i j, i ≤ j → M i ∣ M j`) and for each `i < r`, `p i` is prime with `d i * p i ∣ M (i + 1)`
and every `x ∈ L i = B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))` satisfies `d i ∣ x` and
`¬(d i * p i ∣ x)`, then the diagonal product sets `L i * L i` (`i < r`) are pairwise disjoint
subsets of `B * B`. -/
theorem sum_card_mul_ge_of_compressed_prime_chain (B : Finset ℕ) (M d p : ℕ → ℕ) (r : ℕ)
    (hdvd : ∀ i j, i ≤ j → M i ∣ M j)
    (hp : ∀ i < r, (p i).Prime ∧ 0 < d i ∧ d i * p i ∣ M (i + 1))
    (hL_div : ∀ i < r, ∀ x ∈ B, M i ∣ x → ¬(M (i + 1) ∣ x) → d i ∣ x ∧ ¬(d i * p i ∣ x)) :
    ∑ i ∈ Finset.range r,
      ((B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))) *
        (B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x)))).card ≤ (B * B).card := by
  let L : ℕ → Finset ℕ := fun i => B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))
  let S : ℕ → Finset ℕ := fun i => L i * L i
  have h_not_dvd : ∀ i < r, ∀ z ∈ S i, ¬(d i * d i * p i ∣ z) := by
    intro i hi z hz hdvd_z
    rcases hp i hi with ⟨hpi, hdi_pos, _⟩
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxB, hx_Mi, hx_nMi1⟩
    rcases Finset.mem_filter.mp hy with ⟨hyB, hy_Mi, hy_nMi1⟩
    rcases hL_div i hi x hxB hx_Mi hx_nMi1 with ⟨hdx, hndpx⟩
    rcases hL_div i hi y hyB hy_Mi hy_nMi1 with ⟨hdy, hndpy⟩
    have hx_eq : d i * (x / d i) = x := Nat.mul_div_cancel' hdx
    have hy_eq : d i * (y / d i) = y := Nat.mul_div_cancel' hdy
    have hnp_x : ¬(p i ∣ x / d i) := by
      intro hp_x
      apply hndpx
      rw [← hx_eq]
      exact mul_dvd_mul_left (d i) hp_x
    have hnp_y : ¬(p i ∣ y / d i) := by
      intro hp_y
      apply hndpy
      rw [← hy_eq]
      exact mul_dvd_mul_left (d i) hp_y
    have h_prod : (d i * d i) * ((x / d i) * (y / d i)) = x * y := by
      calc
        (d i * d i) * ((x / d i) * (y / d i)) = (d i * (x / d i)) * (d i * (y / d i)) := by ring
        _ = x * y := by rw [hx_eq, hy_eq]
    rw [← h_prod] at hdvd_z
    have hp_dvd_uv : p i ∣ (x / d i) * (y / d i) :=
      Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hdi_pos hdi_pos) hdvd_z
    rcases hpi.dvd_mul.mp hp_dvd_uv with h1 | h2
    · exact hnp_x h1
    · exact hnp_y h2
  have h_yes_dvd : ∀ i j, i < j → j < r → ∀ z ∈ S j, d i * d i * p i ∣ z := by
    intro i j hij hjr z hz
    rcases hp i (lt_trans hij hjr) with ⟨_, _, hdp_dvd⟩
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    have hx_Mj : M j ∣ x := (Finset.mem_filter.mp hx).2.1
    have hy_Mj : M j ∣ y := (Finset.mem_filter.mp hy).2.1
    have h_dp_Mj : d i * p i ∣ M j := dvd_trans hdp_dvd (hdvd (i + 1) j hij)
    have hx_dp : d i * p i ∣ x := dvd_trans h_dp_Mj hx_Mj
    have hy_d : d i ∣ y := dvd_trans (dvd_mul_right (d i) (p i)) (dvd_trans h_dp_Mj hy_Mj)
    have h_mul : (d i * p i) * d i ∣ x * y := mul_dvd_mul hx_dp hy_d
    have h_eq : (d i * p i) * d i = d i * d i * p i := by ring
    rwa [h_eq] at h_mul
  have h_disj : Set.PairwiseDisjoint (Finset.range r : Set ℕ) S := by
    intro i hi j hj hne
    have hi_lt : i < r := Finset.mem_range.mp hi
    have hj_lt : j < r := Finset.mem_range.mp hj
    refine Finset.disjoint_left.mpr fun z hzi hzj => ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h_not_dvd i hi_lt z hzi (h_yes_dvd i j hlt hj_lt z hzj)
    · exact h_not_dvd j hj_lt z hzj (h_yes_dvd j i hgt hi_lt z hzi)
  have h_sub : (Finset.range r).biUnion S ⊆ B * B := by
    intro z hz
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzi
  rw [← Finset.card_biUnion h_disj]
  exact Finset.card_le_card h_sub

/-- Divisibility-Chain Residue-Slice Pair Decomposition Theorem: for any `B : Finset ℕ` and
divisibility chain `M : ℕ → ℕ` (`∀ i j, i ≤ j → M i ∣ M j`) with `∀ x ∈ B, M 0 ∣ x` and
`∀ x ∈ B, ¬(M r ∣ x)`, if for every `i < r` with `(B.filter (fun y => M (i + 1) ∣ y)).Nonempty`,
every residue slice of `L i = B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))` modulo `M (i + 1)`
has cardinality at most `K`, then
`B.card * B.card ≤ ∑ i ∈ Finset.range r, (L i).card * (L i).card + 2 * K * (B + B).card`. -/
theorem card_sq_le_sum_card_sq_add_card_add_of_dvd_chain (B : Finset ℕ) (M : ℕ → ℕ)
    (hdvd : ∀ i j, i ≤ j → M i ∣ M j) (r K : ℕ)
    (hM_pos : ∀ i < r, 0 < M (i + 1))
    (hB0 : ∀ x ∈ B, M 0 ∣ x) (hBr : ∀ x ∈ B, ¬(M r ∣ x))
    (hK : ∀ i < r, (B.filter (fun y => M (i + 1) ∣ y)).Nonempty →
      ∀ c < M (i + 1),
        ((B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))).filter
          (fun x => x % M (i + 1) = c)).card ≤ K) :
    B.card * B.card ≤
      ∑ i ∈ Finset.range r,
        (B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))).card *
          (B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))).card +
        2 * K * (B + B).card := by
  let L : ℕ → Finset ℕ := fun i => B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))
  let Y : ℕ → Finset ℕ := fun i => B.filter (fun y => M i ∣ y)
  let S : ℕ → Finset ℕ := fun i => L i + Y (i + 1)
  have hY_split : ∀ i, (Y i).card = (L i).card + (Y (i + 1)).card := by
    intro i
    have h_disj : Disjoint (L i) (Y (i + 1)) := by
      refine Finset.disjoint_left.mpr fun x hxL hxY => ?_
      exact (Finset.mem_filter.mp hxL).2.2 (Finset.mem_filter.mp hxY).2
    have h_union : L i ∪ Y (i + 1) = Y i := by
      ext x
      simp only [L, Y, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hxB, h1, _⟩ | ⟨hxB, h2⟩)
        · exact ⟨hxB, h1⟩
        · exact ⟨hxB, dvd_trans (hdvd i (i + 1) (Nat.le_succ i)) h2⟩
      · rintro ⟨hxB, h1⟩
        by_cases h2 : M (i + 1) ∣ x
        · exact Or.inr ⟨hxB, h2⟩
        · exact Or.inl ⟨hxB, h1, h2⟩
    rw [← h_union, Finset.card_union_of_disjoint h_disj]
  have h_prod_le : ∀ i < r, (L i).card * (Y (i + 1)).card ≤ K * (S i).card := by
    intro i hi
    rcases (Y (i + 1)).eq_empty_or_nonempty with hemp | hY_ne
    · rw [hemp, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    · have hMi1_pos : 0 < M (i + 1) := hM_pos i hi
      let X_c : ℕ → Finset ℕ := fun c => (L i).filter (fun x => x % M (i + 1) = c)
      have h_part := sum_card_filter_mod_eq (L i) (M (i + 1)) hMi1_pos
      have hY_mod : ∀ y ∈ Y (i + 1), y % M (i + 1) = 0 % M (i + 1) := by
        intro y hy
        rw [Nat.zero_mod]
        exact Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hy).2
      have h_disj_add := sum_card_add_ge_of_mod_eq_right (L i) (Y (i + 1)) (M (i + 1)) 0 hY_mod
      have h_slice : ∀ c ∈ Finset.range (M (i + 1)),
          (X_c c).card * (Y (i + 1)).card ≤ K * (X_c c + Y (i + 1)).card := by
        intro c hc
        rcases (X_c c).eq_empty_or_nonempty with hX_emp | ⟨x₀, hx₀⟩
        · rw [hX_emp, Finset.card_empty, Nat.zero_mul]
          exact Nat.zero_le _
        · have h_sub : (Y (i + 1)).image (fun y => x₀ + y) ⊆ X_c c + Y (i + 1) := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
            exact Finset.add_mem_add hx₀ hy
          have h_inj : Set.InjOn (fun y => x₀ + y) (Y (i + 1) : Set ℕ) := by
            intro y₁ _ y₂ _ heq
            dsimp at heq
            omega
          have hY_le : (Y (i + 1)).card ≤ (X_c c + Y (i + 1)).card := by
            rw [← Finset.card_image_of_injOn h_inj]
            exact Finset.card_le_card h_sub
          exact Nat.mul_le_mul (hK i hi hY_ne c (Finset.mem_range.mp hc)) hY_le
      calc
        (L i).card * (Y (i + 1)).card
          = (∑ c ∈ Finset.range (M (i + 1)), (X_c c).card) * (Y (i + 1)).card := by rw [← h_part]
        _ = ∑ c ∈ Finset.range (M (i + 1)), (X_c c).card * (Y (i + 1)).card := Finset.sum_mul _ _ _
        _ ≤ ∑ c ∈ Finset.range (M (i + 1)), K * (X_c c + Y (i + 1)).card := Finset.sum_le_sum h_slice
        _ = K * ∑ c ∈ Finset.range (M (i + 1)), (X_c c + Y (i + 1)).card := (Finset.mul_sum _ _ _).symm
        _ ≤ K * (S i).card := Nat.mul_le_mul_left K h_disj_add
  have h_ind : ∀ k ≤ r,
      (Y 0).card * (Y 0).card ≤
        ∑ i ∈ Finset.range k, (L i).card * (L i).card +
          2 * K * ∑ i ∈ Finset.range k, (S i).card +
          (Y k).card * (Y k).card := by
    intro k hk
    induction' k with k ih
    · simp
    · have hk_lt : k < r := hk
      have h_prev := ih (Nat.le_of_succ_le hk)
      have hYk := hY_split k
      have h_prod := h_prod_le k hk_lt
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [hYk] at h_prev
      nlinarith
  have h_sq_r := h_ind r le_rfl
  have hY0_eq : Y 0 = B := by
    ext x
    simp only [Y, Finset.mem_filter, and_iff_left_iff_imp]
    exact hB0 x
  have hYr_eq : Y r = ∅ := by
    ext x
    simp only [Y, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact hBr x
  rw [hY0_eq, hYr_eq, Finset.card_empty, Nat.mul_zero, Nat.add_zero] at h_sq_r
  have h_chain : ∑ i ∈ Finset.range r, (S i).card ≤ (B + B).card :=
    sum_card_add_ge_of_dvd_chain B B M hdvd r
  exact h_sq_r.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * K) h_chain) _)

/-- Universal Bilateral Modulo Product-Image Lower Bound: for any `X, Y : Finset ℕ` and any
`m₁, m₂ : ℕ` (with no coprimality or positivity assumption) such that `∀ x ∈ X, m₁ ∣ x` and
`∀ y ∈ Y, m₂ ∣ y`, we have
`(X.image (fun x => x % m₂)).card * (Y.image (fun y => y % m₁)).card ≤ (X + Y).card`. -/
theorem card_mod_mul_card_mod_le_card_add_of_dvd (X Y : Finset ℕ) (m₁ m₂ : ℕ)
    (hX : ∀ x ∈ X, m₁ ∣ x) (hY : ∀ y ∈ Y, m₂ ∣ y) :
    (X.image (fun x => x % m₂)).card * (Y.image (fun y => y % m₁)).card ≤ (X + Y).card := by
  let Φ : ℕ → ℕ × ℕ := fun z => (z % m₂, z % m₁)
  have h_sub : (X.image (fun x => x % m₂)) ×ˢ (Y.image (fun y => y % m₁)) ⊆ (X + Y).image Φ := by
    intro ⟨c₂, c₁⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hc₂, hc₁⟩
    rcases Finset.mem_image.mp hc₂ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hc₁ with ⟨y, hy, rfl⟩
    rcases hX x hx with ⟨q₁, hq₁⟩
    rcases hY y hy with ⟨q₂, hq₂⟩
    refine Finset.mem_image.mpr ⟨x + y, Finset.add_mem_add hx hy, ?_⟩
    dsimp [Φ]
    have h1 : (x + y) % m₂ = x % m₂ := by
      rw [hq₂]
      exact Nat.add_mul_mod_self_left x m₂ q₂
    have h2 : (x + y) % m₁ = y % m₁ := by
      rw [add_comm x y, hq₁]
      exact Nat.add_mul_mod_self_left y m₁ q₁
    exact Prod.ext h1 h2
  calc
    (X.image (fun x => x % m₂)).card * (Y.image (fun y => y % m₁)).card
      = ((X.image (fun x => x % m₂)) ×ˢ (Y.image (fun y => y % m₁))).card :=
        (Finset.card_product _ _).symm
    _ ≤ ((X + Y).image Φ).card := Finset.card_le_card h_sub
    _ ≤ (X + Y).card := Finset.card_image_le

/-- LCM Modulo Upgrade on Divisible Sets: if every `x ∈ X` is divisible by `m₁`, then two elements
of `X` are congruent modulo `m₂` if and only if they are congruent modulo `Nat.lcm m₁ m₂`, so
`(X.image (fun x => x % Nat.lcm m₁ m₂)).card = (X.image (fun x => x % m₂)).card`. -/
theorem card_image_mod_lcm_eq_of_dvd (X : Finset ℕ) (m₁ m₂ : ℕ)
    (hX : ∀ x ∈ X, m₁ ∣ x) :
    (X.image (fun x => x % Nat.lcm m₁ m₂)).card = (X.image (fun x => x % m₂)).card := by
  let L := Nat.lcm m₁ m₂
  have h_mod_eq : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ % m₂ = x₂ % m₂ → x₁ % L = x₂ % L := by
    intro x₁ hx₁ x₂ hx₂ hmod
    have h_le : ∀ a b : ℕ, a ≤ b → m₁ ∣ a → m₁ ∣ b → a % m₂ = b % m₂ → a % L = b % L := by
      intro a b hab hm₁a hm₁b hm₂ab
      have hdvd₁ : m₁ ∣ b - a := Nat.dvd_sub hm₁b hm₁a
      have hdvd₂ : m₂ ∣ b - a := by
        refine ⟨b / m₂ - a / m₂, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₂
        have hb := Nat.div_add_mod b m₂
        omega
      have hL_dvd : L ∣ b - a := Nat.lcm_dvd hdvd₁ hdvd₂
      rcases hL_dvd with ⟨q, hq⟩
      have hb_eq : b = a + L * q := by omega
      rw [hb_eq, Nat.add_mul_mod_self_left]
    rcases le_total x₁ x₂ with hle | hle
    · exact h_le x₁ x₂ hle (hX x₁ hx₁) (hX x₂ hx₂) hmod
    · exact (h_le x₂ x₁ hle (hX x₂ hx₂) (hX x₁ hx₁) hmod.symm).symm
  have h_img_eq : (X.image (fun x => x % L)).image (fun r => r % m₂) = X.image (fun x => x % m₂) := by
    ext c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨r, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (Nat.mod_mod_of_dvd x (Nat.dvd_lcm_right m₁ m₂)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x % L, ⟨x, hx, rfl⟩, Nat.mod_mod_of_dvd x (Nat.dvd_lcm_right m₁ m₂)⟩
  have h_inj : Set.InjOn (fun r => r % m₂) (X.image (fun x => x % L) : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    rcases Finset.mem_image.mp hr₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨x₂, hx₂, rfl⟩
    dsimp at heq
    rw [Nat.mod_mod_of_dvd x₁ (Nat.dvd_lcm_right m₁ m₂),
      Nat.mod_mod_of_dvd x₂ (Nat.dvd_lcm_right m₁ m₂)] at heq
    exact h_mod_eq x₁ hx₁ x₂ hx₂ heq
  rw [← h_img_eq, Finset.card_image_of_injOn h_inj]

/-- Universal Bilateral LCM-Modulo Sumset Lower Bound: for any `X, Y : Finset ℕ` and any `m₁, m₂ : ℕ`
such that `∀ x ∈ X, m₁ ∣ x` and `∀ y ∈ Y, m₂ ∣ y`, with `L = Nat.lcm m₁ m₂`, we have
`(X.image (fun x => x % L)).card * (Y.image (fun y => y % L)).card ≤ (X + Y).card`. -/
theorem card_mod_lcm_mul_card_mod_lcm_le_card_add_of_dvd (X Y : Finset ℕ) (m₁ m₂ : ℕ)
    (hX : ∀ x ∈ X, m₁ ∣ x) (hY : ∀ y ∈ Y, m₂ ∣ y) :
    (X.image (fun x => x % Nat.lcm m₁ m₂)).card *
      (Y.image (fun y => y % Nat.lcm m₁ m₂)).card ≤ (X + Y).card := by
  rw [card_image_mod_lcm_eq_of_dvd X m₁ m₂ hX,
    Nat.lcm_comm m₁ m₂, card_image_mod_lcm_eq_of_dvd Y m₂ m₁ hY]
  exact card_mod_mul_card_mod_le_card_add_of_dvd X Y m₁ m₂ hX hY

/-- Universal Square-Difference Simultaneous Sum-Product Foliation Theorem:
for any finite set of pairs `P : Finset (ℕ × ℕ)` and `M K : ℕ` with `0 < M` and
`∀ p ∈ P, p.1 % M = p.2 % M` (with no coprimality or single-residue-class assumption),
the identity `(x + y)² - 4xy = (x - y)² ≡ 0 (mod M²)` forces
`((x + y) * (x + y)) % (M * M) = (4 * (x * y)) % (M * M)` for all `(x, y) ∈ P`.
Consequently, the `M²` fibers `P_c = {p ∈ P : (4 * (p.1 * p.2)) % (M * M) = c}` have
pairwise disjoint sumsets AND pairwise disjoint product sets, so if every fiber `P_c`
has size `≤ 2 * K * K`, then
`P.card ≤ 2 * K * ((P.image (+)).card + (P.image (*)).card)`. -/
theorem card_le_card_add_add_card_mul_mul_two_of_mod_eq_universal
    (P : Finset (ℕ × ℕ)) (M K : ℕ) (hM : 0 < M)
    (hP : ∀ p ∈ P, p.1 % M = p.2 % M)
    (hK : ∀ c < M * M, (P.filter (fun p => (4 * (p.1 * p.2)) % (M * M) = c)).card ≤ 2 * K * K) :
    P.card ≤ 2 * K *
      ((P.image (fun p => p.1 + p.2)).card + (P.image (fun p => p.1 * p.2)).card) := by
  let M2 := M * M
  have hM2 : 0 < M2 := Nat.mul_pos hM hM
  let P_fib : ℕ → Finset (ℕ × ℕ) := fun c => P.filter (fun p => (4 * (p.1 * p.2)) % M2 = c)
  let S_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ Finset.range M2, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (Finset.range M2 : Set ℕ) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : (Finset.range M2).biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, P_fib, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨(4 * (p.1 * p.2)) % M2, Nat.mod_lt _ hM2, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_sq_mod : ∀ x y : ℕ, x % M = y % M → ((x + y) * (x + y)) % M2 = (4 * (x * y)) % M2 := by
    intro x y hxy_mod
    let r := x % M
    have hx_eq : M * (x / M) + r = x := Nat.div_add_mod x M
    have hy_eq : M * (y / M) + r = y := by
      dsimp [r]
      rw [hxy_mod]
      exact Nat.div_add_mod y M
    have h_alg : (x + y) * (x + y) + M2 * (4 * (x / M) * (y / M)) =
        4 * (x * y) + M2 * ((x / M + y / M) * (x / M + y / M)) := by
      dsimp [M2]
      calc
        (x + y) * (x + y) + (M * M) * (4 * (x / M) * (y / M))
          = (M * (x / M) + r + (M * (y / M) + r)) * (M * (x / M) + r + (M * (y / M) + r)) +
              (M * M) * (4 * (x / M) * (y / M)) := by
            nth_rw 1 [← hx_eq, ← hy_eq]
            nth_rw 2 [← hx_eq, ← hy_eq]
        _ = 4 * ((M * (x / M) + r) * (M * (y / M) + r)) +
              (M * M) * ((x / M + y / M) * (x / M + y / M)) := by ring
        _ = 4 * (x * y) + (M * M) * ((x / M + y / M) * (x / M + y / M)) := by
            rw [hx_eq, hy_eq]
    have h1 : ((x + y) * (x + y) + M2 * (4 * (x / M) * (y / M))) % M2 = ((x + y) * (x + y)) % M2 :=
      Nat.add_mul_mod_self_left _ M2 _
    have h2 : (4 * (x * y) + M2 * ((x / M + y / M) * (x / M + y / M))) % M2 = (4 * (x * y)) % M2 :=
      Nat.add_mul_mod_self_left _ M2 _
    rw [← h1, h_alg, h2]
  have h_S_disj : Set.PairwiseDisjoint (Finset.range M2 : Set ℕ) S_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hc₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hc₂⟩
    have hs₁ := h_sq_mod p₁.1 p₁.2 (hP p₁ hp₁P)
    have hs₂ := h_sq_mod p₂.1 p₂.2 (hP p₂ hp₂P)
    rw [← hc₁, ← hs₁, ← hc₂, ← hs₂, heq]
  have h_S_sum : ∑ c ∈ Finset.range M2, (S_fib c).card ≤ (P.image (fun p => p.1 + p.2)).card := by
    rw [← Finset.card_biUnion h_S_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_M_disj : Set.PairwiseDisjoint (Finset.range M2 : Set ℕ) M_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    have hc₁ : (4 * (p₁.1 * p₁.2)) % M2 = c₁ := (Finset.mem_filter.mp hp₁).2
    have hc₂ : (4 * (p₂.1 * p₂.2)) % M2 = c₂ := (Finset.mem_filter.mp hp₂).2
    rw [← hc₁, ← hc₂, heq]
  have h_M_sum : ∑ c ∈ Finset.range M2, (M_fib c).card ≤ (P.image (fun p => p.1 * p.2)).card := by
    rw [← Finset.card_biUnion h_M_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_step : ∀ c ∈ Finset.range M2, (P_fib c).card ≤ 2 * K * ((S_fib c).card + (M_fib c).card) := by
    intro c hc
    exact card_le_card_add_add_card_mul_mul_two_of_le_sq (P_fib c) K
      (hK c (Finset.mem_range.mp hc))
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum, Finset.sum_add_distrib] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left (2 * K) (Nat.add_le_add h_S_sum h_M_sum))

/-- Exact symmetric difference-square identity in `ℕ`: for all `x, y : ℕ`,
`(x + y) * (x + y) = 4 * (x * y) + (x - y + (y - x)) * (x - y + (y - x))`. -/
theorem sq_add_eq_four_mul_add_sq_symm_sub (x y : ℕ) :
    (x + y) * (x + y) = 4 * (x * y) + (x - y + (y - x)) * (x - y + (y - x)) := by
  rcases le_total x y with hle | hle
  · have h1 : x - y = 0 := Nat.sub_eq_zero_of_le hle
    let d := y - x
    have hy : y = x + d := (Nat.add_sub_of_le hle).symm
    rw [h1, zero_add]
    change (x + y) * (x + y) = 4 * (x * y) + d * d
    rw [hy]
    ring
  · have h1 : y - x = 0 := Nat.sub_eq_zero_of_le hle
    let d := x - y
    have hx : x = y + d := (Nat.add_sub_of_le hle).symm
    rw [h1, add_zero]
    change (x + y) * (x + y) = 4 * (x * y) + d * d
    rw [hx]
    ring

/-- Universal Difference-Square Simultaneous Sum-Product Foliation Theorem:
for any finite set of pairs `P : Finset (ℕ × ℕ)` and `Q r K : ℕ` with `0 < Q`, if every pair
`p ∈ P` has `((p.1 - p.2 + (p.2 - p.1))^2) % Q = r % Q`, then
`((p.1 + p.2) * (p.1 + p.2)) % Q = (4 * (p.1 * p.2) + r) % Q` for all `p ∈ P`.
Consequently, the `Q` fibers `P_c = {p ∈ P : (4 * (p.1 * p.2) + r) % Q = c}` have pairwise
disjoint sumsets AND pairwise disjoint product sets, so if every fiber `P_c` has size `≤ 2 * K * K`,
then `P.card ≤ 2 * K * ((P.image (+)).card + (P.image (*)).card)`. -/
theorem card_le_card_add_add_card_mul_mul_two_of_diff_sq_mod_eq
    (P : Finset (ℕ × ℕ)) (Q r K : ℕ) (hQ : 0 < Q)
    (hP : ∀ p ∈ P, ((p.1 - p.2 + (p.2 - p.1)) * (p.1 - p.2 + (p.2 - p.1))) % Q = r % Q)
    (hK : ∀ c < Q, (P.filter (fun p => (4 * (p.1 * p.2) + r) % Q = c)).card ≤ 2 * K * K) :
    P.card ≤ 2 * K *
      ((P.image (fun p => p.1 + p.2)).card + (P.image (fun p => p.1 * p.2)).card) := by
  let P_fib : ℕ → Finset (ℕ × ℕ) := fun c => P.filter (fun p => (4 * (p.1 * p.2) + r) % Q = c)
  let S_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ Finset.range Q, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : (Finset.range Q).biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, P_fib, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨(4 * (p.1 * p.2) + r) % Q, Nat.mod_lt _ hQ, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_sq_mod : ∀ p ∈ P, ((p.1 + p.2) * (p.1 + p.2)) % Q = (4 * (p.1 * p.2) + r) % Q := by
    intro p hp
    rw [sq_add_eq_four_mul_add_sq_symm_sub p.1 p.2, Nat.add_mod, hP p hp, ← Nat.add_mod]
  have h_S_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) S_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hc₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hc₂⟩
    have hs₁ := h_sq_mod p₁ hp₁P
    have hs₂ := h_sq_mod p₂ hp₂P
    rw [← hc₁, ← hs₁, ← hc₂, ← hs₂, heq]
  have h_S_sum : ∑ c ∈ Finset.range Q, (S_fib c).card ≤ (P.image (fun p => p.1 + p.2)).card := by
    rw [← Finset.card_biUnion h_S_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_M_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) M_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    have hc₁ : (4 * (p₁.1 * p₁.2) + r) % Q = c₁ := (Finset.mem_filter.mp hp₁).2
    have hc₂ : (4 * (p₂.1 * p₂.2) + r) % Q = c₂ := (Finset.mem_filter.mp hp₂).2
    rw [← hc₁, ← hc₂, heq]
  have h_M_sum : ∑ c ∈ Finset.range Q, (M_fib c).card ≤ (P.image (fun p => p.1 * p.2)).card := by
    rw [← Finset.card_biUnion h_M_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_step : ∀ c ∈ Finset.range Q, (P_fib c).card ≤ 2 * K * ((S_fib c).card + (M_fib c).card) := by
    intro c hc
    exact card_le_card_add_add_card_mul_mul_two_of_le_sq (P_fib c) K
      (hK c (Finset.mem_range.mp hc))
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum, Finset.sum_add_distrib] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left (2 * K) (Nat.add_le_add h_S_sum h_M_sum))

/-- Linear-in-`L` Difference-Square Sumset Bound: if every pair `p ∈ P` satisfies
`((p.1 - p.2 + (p.2 - p.1))^2) % Q = r % Q` (`0 < Q`) and every fiber
`P_c = {p ∈ P : (4 * (p.1 * p.2) + r) % Q = c}` has at most `L` distinct products in `P_c.image (*)`,
then `P.card ≤ 2 * L * (P.image (+)).card`. -/
theorem card_le_card_add_mul_max_mul_of_diff_sq_mod_eq
    (P : Finset (ℕ × ℕ)) (Q r L : ℕ) (hQ : 0 < Q)
    (hP : ∀ p ∈ P, ((p.1 - p.2 + (p.2 - p.1)) * (p.1 - p.2 + (p.2 - p.1))) % Q = r % Q)
    (hL : ∀ c < Q,
      ((P.filter (fun p => (4 * (p.1 * p.2) + r) % Q = c)).image (fun p => p.1 * p.2)).card ≤ L) :
    P.card ≤ 2 * L * (P.image (fun p => p.1 + p.2)).card := by
  let P_fib : ℕ → Finset (ℕ × ℕ) := fun c => P.filter (fun p => (4 * (p.1 * p.2) + r) % Q = c)
  let S_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ Finset.range Q, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : (Finset.range Q).biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, P_fib, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨(4 * (p.1 * p.2) + r) % Q, Nat.mod_lt _ hQ, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_sq_mod : ∀ p ∈ P, ((p.1 + p.2) * (p.1 + p.2)) % Q = (4 * (p.1 * p.2) + r) % Q := by
    intro p hp
    rw [sq_add_eq_four_mul_add_sq_symm_sub p.1 p.2, Nat.add_mod, hP p hp, ← Nat.add_mod]
  have h_S_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) S_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hc₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hc₂⟩
    have hs₁ := h_sq_mod p₁ hp₁P
    have hs₂ := h_sq_mod p₂ hp₂P
    rw [← hc₁, ← hs₁, ← hc₂, ← hs₂, heq]
  have h_S_sum : ∑ c ∈ Finset.range Q, (S_fib c).card ≤ (P.image (fun p => p.1 + p.2)).card := by
    rw [← Finset.card_biUnion h_S_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_step : ∀ c ∈ Finset.range Q, (P_fib c).card ≤ (2 * L) * (S_fib c).card := by
    intro c hc
    have h1 : (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 :=
      card_le_card_add_mul_card_mul_mul_two (P_fib c)
    have h2 : (M_fib c).card ≤ L := hL c (Finset.mem_range.mp hc)
    calc
      (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 := h1
      _ ≤ (S_fib c).card * L * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left _ h2)
      _ = (2 * L) * (S_fib c).card := by ring
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left (2 * L) h_S_sum)

/-- Linear-in-`L` Difference-Square Product-Set Bound: if every pair `p ∈ P` satisfies
`((p.1 - p.2 + (p.2 - p.1))^2) % Q = r % Q` (`0 < Q`) and every fiber
`P_c = {p ∈ P : (4 * (p.1 * p.2) + r) % Q = c}` has at most `L` distinct sums in `P_c.image (+)`,
then `P.card ≤ 2 * L * (P.image (*)).card`. -/
theorem card_le_card_mul_mul_max_add_of_diff_sq_mod_eq
    (P : Finset (ℕ × ℕ)) (Q r L : ℕ) (hQ : 0 < Q)
    (_hP : ∀ p ∈ P, ((p.1 - p.2 + (p.2 - p.1)) * (p.1 - p.2 + (p.2 - p.1))) % Q = r % Q)
    (hL : ∀ c < Q,
      ((P.filter (fun p => (4 * (p.1 * p.2) + r) % Q = c)).image (fun p => p.1 + p.2)).card ≤ L) :
    P.card ≤ 2 * L * (P.image (fun p => p.1 * p.2)).card := by
  let P_fib : ℕ → Finset (ℕ × ℕ) := fun c => P.filter (fun p => (4 * (p.1 * p.2) + r) % Q = c)
  let S_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ Finset.range Q, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : (Finset.range Q).biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, P_fib, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨(4 * (p.1 * p.2) + r) % Q, Nat.mod_lt _ hQ, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_M_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) M_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    have hc₁ : (4 * (p₁.1 * p₁.2) + r) % Q = c₁ := (Finset.mem_filter.mp hp₁).2
    have hc₂ : (4 * (p₂.1 * p₂.2) + r) % Q = c₂ := (Finset.mem_filter.mp hp₂).2
    rw [← hc₁, ← hc₂, heq]
  have h_M_sum : ∑ c ∈ Finset.range Q, (M_fib c).card ≤ (P.image (fun p => p.1 * p.2)).card := by
    rw [← Finset.card_biUnion h_M_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_step : ∀ c ∈ Finset.range Q, (P_fib c).card ≤ (2 * L) * (M_fib c).card := by
    intro c hc
    have h1 : (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 :=
      card_le_card_add_mul_card_mul_mul_two (P_fib c)
    have h2 : (S_fib c).card ≤ L := hL c (Finset.mem_range.mp hc)
    calc
      (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 := h1
      _ ≤ L * (M_fib c).card * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ h2)
      _ = (2 * L) * (M_fib c).card := by ring
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left (2 * L) h_M_sum)

/-- Square-Root Scale Multiplicative Lower Bound: if `0 < M`, `Nat.Coprime r₀ M`,
`∀ x ∈ X, x % M = r₀ % M`, and `∀ x ∈ X, ∀ y ∈ X, x + y < M * M` (so `M` only needs to exceed
`√(2 * max(X))`), then every sum fiber `x + y = c` maps into a distinct product residue class
modulo `M * M`, yielding `X.card * X.card ≤ 2 * (X * X).card`. -/
theorem card_sq_le_card_mul_mul_two_of_mod_eq_and_add_lt_sq
    (X : Finset ℕ) (M r₀ : ℕ) (hM : 0 < M) (hcop : Nat.Coprime r₀ M)
    (hX : ∀ x ∈ X, x % M = r₀ % M)
    (h_lt : ∀ x ∈ X, ∀ y ∈ X, x + y < M * M) :
    X.card * X.card ≤ 2 * (X * X).card := by
  let P := X ×ˢ X
  let M2 := M * M
  have hM2 : 0 < M2 := Nat.mul_pos hM hM
  let r := r₀ % M
  have hcop_r : Nat.Coprime r M := by
    dsimp [r]
    rwa [Nat.Coprime, ← Nat.gcd_rec M r₀, Nat.gcd_comm]
  have hcop_M2 : Nat.Coprime r M2 := hcop_r.mul_right hcop_r
  let P_fib : ℕ → Finset (ℕ × ℕ) := fun c => P.filter (fun p => (p.1 + p.2) % M2 = c)
  let S_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ Finset.range M2, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (Finset.range M2 : Set ℕ) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : (Finset.range M2).biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, P_fib, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨(p.1 + p.2) % M2, Nat.mod_lt _ hM2, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_S_le_one : ∀ c < M2, (S_fib c).card ≤ 1 := by
    intro c _
    refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hc₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hc₂⟩
    rcases Finset.mem_product.mp hp₁P with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp hp₂P with ⟨hx₂, hy₂⟩
    have hlt₁ : p₁.1 + p₁.2 < M2 := h_lt p₁.1 hx₁ p₁.2 hy₁
    have hlt₂ : p₂.1 + p₂.2 < M2 := h_lt p₂.1 hx₂ p₂.2 hy₂
    rw [Nat.mod_eq_of_lt hlt₁] at hc₁
    rw [Nat.mod_eq_of_lt hlt₂] at hc₂
    exact hc₁.trans hc₂.symm
  have h_M_sig : ∀ c ∈ Finset.range M2, ∀ z ∈ M_fib c, (z + r * r) % M2 = (c * r) % M2 := by
    intro c hc z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_filter.mp hxy with ⟨hxyP, hsum_mod⟩
    dsimp at hsum_mod ⊢
    rcases Finset.mem_product.mp hxyP with ⟨hxX, hyX⟩
    have hx_mod := hX x hxX
    have hy_mod := hX y hyX
    have hx_eq : M * (x / M) + r = x := by
      dsimp [r]
      rw [← hx_mod]
      exact Nat.div_add_mod x M
    have hy_eq : M * (y / M) + r = y := by
      dsimp [r]
      rw [← hy_mod]
      exact Nat.div_add_mod y M
    have h_alg : x * y + r * r = (x + y) * r + M2 * ((x / M) * (y / M)) := by
      dsimp [M2]
      calc
        x * y + r * r = (M * (x / M) + r) * (M * (y / M) + r) + r * r := by
          nth_rw 1 [← hx_eq, ← hy_eq]
        _ = (M * (x / M) + r + (M * (y / M) + r)) * r + (M * M) * ((x / M) * (y / M)) := by ring
        _ = (x + y) * r + (M * M) * ((x / M) * (y / M)) := by rw [hx_eq, hy_eq]
    have hc_mod : c % M2 = c := Nat.mod_eq_of_lt (Finset.mem_range.mp hc)
    calc
      (x * y + r * r) % M2 = ((x + y) * r + M2 * ((x / M) * (y / M))) % M2 := by rw [h_alg]
      _ = ((x + y) * r) % M2 := Nat.add_mul_mod_self_left ((x + y) * r) M2 ((x / M) * (y / M))
      _ = (((x + y) % M2) * (r % M2)) % M2 := Nat.mul_mod (x + y) r M2
      _ = ((c % M2) * (r % M2)) % M2 := by rw [hsum_mod, hc_mod]
      _ = (c * r) % M2 := (Nat.mul_mod c r M2).symm
  have h_M_disj : Set.PairwiseDisjoint (Finset.range M2 : Set ℕ) M_fib := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have h_mod : (c₁ * r) % M2 = (c₂ * r) % M2 :=
      (h_M_sig c₁ hc₁ z hz₁).symm.trans (h_M_sig c₂ hc₂ z hz₂)
    have hc₁_lt : c₁ < M2 := Finset.mem_range.mp (Finset.mem_coe.mp hc₁)
    have hc₂_lt : c₂ < M2 := Finset.mem_range.mp (Finset.mem_coe.mp hc₂)
    rcases le_total c₁ c₂ with hle | hle
    · have h_sub_mul : (c₂ - c₁) * r = c₂ * r - c₁ * r := Nat.sub_mul c₂ c₁ r
      have h_dvd_prod : M2 ∣ (c₂ - c₁) * r := by
        have h₁ := Nat.div_add_mod (c₁ * r) M2
        have h₂ := Nat.div_add_mod (c₂ * r) M2
        have h_le_mul : c₁ * r ≤ c₂ * r := Nat.mul_le_mul_right r hle
        refine ⟨c₂ * r / M2 - c₁ * r / M2, ?_⟩
        rw [h_sub_mul, Nat.mul_sub]
        omega
      have h_dvd : M2 ∣ c₂ - c₁ := hcop_M2.symm.dvd_of_dvd_mul_right h_dvd_prod
      have h_zero : c₂ - c₁ = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd (by omega)
      omega
    · have h_sub_mul : (c₁ - c₂) * r = c₁ * r - c₂ * r := Nat.sub_mul c₁ c₂ r
      have h_dvd_prod : M2 ∣ (c₁ - c₂) * r := by
        have h₁ := Nat.div_add_mod (c₁ * r) M2
        have h₂ := Nat.div_add_mod (c₂ * r) M2
        have h_le_mul : c₂ * r ≤ c₁ * r := Nat.mul_le_mul_right r hle
        refine ⟨c₁ * r / M2 - c₂ * r / M2, ?_⟩
        rw [h_sub_mul, Nat.mul_sub]
        omega
      have h_dvd : M2 ∣ c₁ - c₂ := hcop_M2.symm.dvd_of_dvd_mul_right h_dvd_prod
      have h_zero : c₁ - c₂ = 0 := Nat.eq_zero_of_dvd_of_lt h_dvd (by omega)
      omega
  have h_M_sum : ∑ c ∈ Finset.range M2, (M_fib c).card ≤ (X * X).card := by
    rw [← Finset.card_biUnion h_M_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    rcases Finset.mem_image.mp hzc with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  have h_step : ∀ c ∈ Finset.range M2, (P_fib c).card ≤ 2 * (M_fib c).card := by
    intro c hc
    have h1 : (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 :=
      card_le_card_add_mul_card_mul_mul_two (P_fib c)
    have h2 : (S_fib c).card ≤ 1 := h_S_le_one c (Finset.mem_range.mp hc)
    calc
      (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 := h1
      _ ≤ 1 * (M_fib c).card * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ h2)
      _ = 2 * (M_fib c).card := by ring
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum] at h_sum
  have hP_card : P.card = X.card * X.card := Finset.card_product X X
  rw [← hP_card]
  exact h_sum.trans (Nat.mul_le_mul_left 2 h_M_sum)

/-- Bilateral CRT Quadratic Congruence Identity: for any `Q₁ Q₂ r x y : ℕ` such that
`x % Q₁ = r % Q₁` and `y % Q₂ = r % Q₂`, we have `(Q₁ * Q₂) ∣ (x - r)(y - r)`, which in `ℕ`
takes the exact subtraction-free form
`(x * y + r * r) % (Q₁ * Q₂) = ((x + y) * r) % (Q₁ * Q₂)`. -/
theorem mul_add_sq_mod_mul_eq_add_mul_mod_mul (Q₁ Q₂ r x y : ℕ)
    (hx : x % Q₁ = r % Q₁) (hy : y % Q₂ = r % Q₂) :
    (x * y + r * r) % (Q₁ * Q₂) = ((x + y) * r) % (Q₁ * Q₂) := by
  let A := x / Q₁
  let B_q := r / Q₁
  let C := y / Q₂
  let D := r / Q₂
  have hx_eq : Q₁ * A + r = x + Q₁ * B_q := by
    dsimp [A, B_q]
    have h1 := Nat.div_add_mod x Q₁
    have h2 := Nat.div_add_mod r Q₁
    omega
  have hy_eq : Q₂ * C + r = y + Q₂ * D := by
    dsimp [C, D]
    have h1 := Nat.div_add_mod y Q₂
    have h2 := Nat.div_add_mod r Q₂
    omega
  let E := x * (Q₂ * D) + y * (Q₁ * B_q) + (Q₁ * B_q + Q₂ * D) * r + (Q₁ * Q₂) * (B_q * D)
  have h_cancel :
      x * y + r * r + (Q₁ * Q₂) * (A * D + B_q * C) + E =
        (x + y) * r + (Q₁ * Q₂) * (A * C + B_q * D) + E := by
    dsimp [E]
    calc
      x * y + r * r + (Q₁ * Q₂) * (A * D + B_q * C) +
          (x * (Q₂ * D) + y * (Q₁ * B_q) + (Q₁ * B_q + Q₂ * D) * r + (Q₁ * Q₂) * (B_q * D))
        = (x + Q₁ * B_q) * (y + Q₂ * D) + r * r +
            (Q₁ * A + r) * (Q₂ * D) + (Q₁ * B_q) * (Q₂ * C + r) := by ring
      _ = (Q₁ * A + r) * (Q₂ * C + r) + r * r +
            (x + Q₁ * B_q) * (Q₂ * D) + (Q₁ * B_q) * (y + Q₂ * D) := by
          rw [← hx_eq, ← hy_eq]
      _ = (Q₁ * A + r + (Q₂ * C + r)) * r + (Q₁ * Q₂) * (A * C + B_q * D) +
            x * (Q₂ * D) + y * (Q₁ * B_q) + (Q₁ * Q₂) * (B_q * D) := by ring
      _ = (x + Q₁ * B_q + (y + Q₂ * D)) * r + (Q₁ * Q₂) * (A * C + B_q * D) +
            x * (Q₂ * D) + y * (Q₁ * B_q) + (Q₁ * Q₂) * (B_q * D) := by
          rw [hx_eq, hy_eq]
      _ = (x + y) * r + (Q₁ * Q₂) * (A * C + B_q * D) +
            (x * (Q₂ * D) + y * (Q₁ * B_q) + (Q₁ * B_q + Q₂ * D) * r + (Q₁ * Q₂) * (B_q * D)) := by
          ring
  have h_alg :
      x * y + r * r + (Q₁ * Q₂) * (A * D + B_q * C) =
        (x + y) * r + (Q₁ * Q₂) * (A * C + B_q * D) :=
    Nat.add_right_cancel h_cancel
  have h1 : (x * y + r * r + (Q₁ * Q₂) * (A * D + B_q * C)) % (Q₁ * Q₂) =
      (x * y + r * r) % (Q₁ * Q₂) :=
    Nat.add_mul_mod_self_left _ (Q₁ * Q₂) _
  have h2 : ((x + y) * r + (Q₁ * Q₂) * (A * C + B_q * D)) % (Q₁ * Q₂) =
      ((x + y) * r) % (Q₁ * Q₂) :=
    Nat.add_mul_mod_self_left _ (Q₁ * Q₂) _
  rw [← h1, h_alg, h2]

/-- Bilateral CRT Sum-Product Foliation Theorem: for any `P : Finset (ℕ × ℕ)` and `Q₁ Q₂ r K : ℕ`
with `0 < Q₁`, `0 < Q₂`, `Nat.Coprime r (Q₁ * Q₂)`, and `∀ p ∈ P, p.1 % Q₁ = r % Q₁ ∧ p.2 % Q₂ = r % Q₂`,
if every fiber `P_c = {p ∈ P : (p.1 + p.2) % (Q₁ * Q₂) = c}` (`c < Q₁ * Q₂`) has size `≤ 2 * K * K`,
then `P.card ≤ 2 * K * ((P.image (+)).card + (P.image (*)).card)`. -/
theorem card_le_card_add_add_card_mul_mul_two_of_mod_eq_bilateral
    (P : Finset (ℕ × ℕ)) (Q₁ Q₂ r K : ℕ)
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hcop : Nat.Coprime r (Q₁ * Q₂))
    (hP : ∀ p ∈ P, p.1 % Q₁ = r % Q₁ ∧ p.2 % Q₂ = r % Q₂)
    (hK : ∀ c < Q₁ * Q₂, (P.filter (fun p => (p.1 + p.2) % (Q₁ * Q₂) = c)).card ≤ 2 * K * K) :
    P.card ≤ 2 * K *
      ((P.image (fun p => p.1 + p.2)).card + (P.image (fun p => p.1 * p.2)).card) := by
  let Q := Q₁ * Q₂
  have hQ : 0 < Q := Nat.mul_pos hQ₁ hQ₂
  let P_fib : ℕ → Finset (ℕ × ℕ) := fun c => P.filter (fun p => (p.1 + p.2) % Q = c)
  let S_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ Finset.range Q, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : (Finset.range Q).biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, P_fib, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨(p.1 + p.2) % Q, Nat.mod_lt _ hQ, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_S_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) S_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    have hc₁ : (p₁.1 + p₁.2) % Q = c₁ := (Finset.mem_filter.mp hp₁).2
    have hc₂ : (p₂.1 + p₂.2) % Q = c₂ := (Finset.mem_filter.mp hp₂).2
    rw [← hc₁, ← hc₂, heq]
  have h_S_sum : ∑ c ∈ Finset.range Q, (S_fib c).card ≤ (P.image (fun p => p.1 + p.2)).card := by
    rw [← Finset.card_biUnion h_S_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_M_sig : ∀ c ∈ Finset.range Q, ∀ z ∈ M_fib c, (z + r * r) % Q = (c * r) % Q := by
    intro c hc z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_filter.mp hxy with ⟨hxyP, hsum_mod⟩
    dsimp at hsum_mod ⊢
    rcases hP (x, y) hxyP with ⟨hx_mod, hy_mod⟩
    have h_id := mul_add_sq_mod_mul_eq_add_mul_mod_mul Q₁ Q₂ r x y hx_mod hy_mod
    have hc_mod : c % Q = c := Nat.mod_eq_of_lt (Finset.mem_range.mp hc)
    calc
      (x * y + r * r) % Q = ((x + y) * r) % Q := h_id
      _ = (((x + y) % Q) * (r % Q)) % Q := Nat.mul_mod (x + y) r Q
      _ = ((c % Q) * (r % Q)) % Q := by rw [hsum_mod, hc_mod]
      _ = (c * r) % Q := (Nat.mul_mod c r Q).symm
  have h_M_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) M_fib := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have h_mod : (c₁ * r) % Q = (c₂ * r) % Q :=
      (h_M_sig c₁ hc₁ z hz₁).symm.trans (h_M_sig c₂ hc₂ z hz₂)
    have hc₁_lt : c₁ < Q := Finset.mem_range.mp (Finset.mem_coe.mp hc₁)
    have hc₂_lt : c₂ < Q := Finset.mem_range.mp (Finset.mem_coe.mp hc₂)
    have h_eq : c₁ % Q = c₂ % Q := Nat.ModEq.cancel_right_of_coprime hcop.symm h_mod
    rwa [Nat.mod_eq_of_lt hc₁_lt, Nat.mod_eq_of_lt hc₂_lt] at h_eq
  have h_M_sum : ∑ c ∈ Finset.range Q, (M_fib c).card ≤ (P.image (fun p => p.1 * p.2)).card := by
    rw [← Finset.card_biUnion h_M_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_step : ∀ c ∈ Finset.range Q, (P_fib c).card ≤ 2 * K * ((S_fib c).card + (M_fib c).card) := by
    intro c hc
    exact card_le_card_add_add_card_mul_mul_two_of_le_sq (P_fib c) K
      (hK c (Finset.mem_range.mp hc))
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum, Finset.sum_add_distrib] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left (2 * K) (Nat.add_le_add h_S_sum h_M_sum))

/-- Bilateral CRT Square-Root Scale Multiplicative Lower Bound: for any `X Y : Finset ℕ` and
`Q₁ Q₂ r : ℕ` with `0 < Q₁`, `0 < Q₂`, `Nat.Coprime r (Q₁ * Q₂)`,
`∀ x ∈ X, x % Q₁ = r % Q₁`, `∀ y ∈ Y, y % Q₂ = r % Q₂`, and `∀ x ∈ X, ∀ y ∈ Y, x + y < Q₁ * Q₂`,
every sum fiber `x + y = c` on `X ×ˢ Y` maps into a distinct product residue class modulo `Q₁ * Q₂`,
yielding `X.card * Y.card ≤ 2 * (X * Y).card`. -/
theorem card_mul_le_card_mul_mul_two_of_mod_eq_bilateral_and_add_lt
    (X Y : Finset ℕ) (Q₁ Q₂ r : ℕ)
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hcop : Nat.Coprime r (Q₁ * Q₂))
    (hX : ∀ x ∈ X, x % Q₁ = r % Q₁) (hY : ∀ y ∈ Y, y % Q₂ = r % Q₂)
    (h_lt : ∀ x ∈ X, ∀ y ∈ Y, x + y < Q₁ * Q₂) :
    X.card * Y.card ≤ 2 * (X * Y).card := by
  let P := X ×ˢ Y
  let Q := Q₁ * Q₂
  have hQ : 0 < Q := Nat.mul_pos hQ₁ hQ₂
  let P_fib : ℕ → Finset (ℕ × ℕ) := fun c => P.filter (fun p => (p.1 + p.2) % Q = c)
  let S_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : ℕ → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ Finset.range Q, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : (Finset.range Q).biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_range, P_fib, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨(p.1 + p.2) % Q, Nat.mod_lt _ hQ, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_S_le_one : ∀ c < Q, (S_fib c).card ≤ 1 := by
    intro c _
    refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hc₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hc₂⟩
    rcases Finset.mem_product.mp hp₁P with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp hp₂P with ⟨hx₂, hy₂⟩
    have hlt₁ : p₁.1 + p₁.2 < Q := h_lt p₁.1 hx₁ p₁.2 hy₁
    have hlt₂ : p₂.1 + p₂.2 < Q := h_lt p₂.1 hx₂ p₂.2 hy₂
    rw [Nat.mod_eq_of_lt hlt₁] at hc₁
    rw [Nat.mod_eq_of_lt hlt₂] at hc₂
    exact hc₁.trans hc₂.symm
  have h_M_sig : ∀ c ∈ Finset.range Q, ∀ z ∈ M_fib c, (z + r * r) % Q = (c * r) % Q := by
    intro c hc z hz
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_filter.mp hxy with ⟨hxyP, hsum_mod⟩
    dsimp at hsum_mod ⊢
    rcases Finset.mem_product.mp hxyP with ⟨hxX, hyY⟩
    have h_id := mul_add_sq_mod_mul_eq_add_mul_mod_mul Q₁ Q₂ r x y (hX x hxX) (hY y hyY)
    have hc_mod : c % Q = c := Nat.mod_eq_of_lt (Finset.mem_range.mp hc)
    calc
      (x * y + r * r) % Q = ((x + y) * r) % Q := h_id
      _ = (((x + y) % Q) * (r % Q)) % Q := Nat.mul_mod (x + y) r Q
      _ = ((c % Q) * (r % Q)) % Q := by rw [hsum_mod, hc_mod]
      _ = (c * r) % Q := (Nat.mul_mod c r Q).symm
  have h_M_disj : Set.PairwiseDisjoint (Finset.range Q : Set ℕ) M_fib := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    have h_mod : (c₁ * r) % Q = (c₂ * r) % Q :=
      (h_M_sig c₁ hc₁ z hz₁).symm.trans (h_M_sig c₂ hc₂ z hz₂)
    have hc₁_lt : c₁ < Q := Finset.mem_range.mp (Finset.mem_coe.mp hc₁)
    have hc₂_lt : c₂ < Q := Finset.mem_range.mp (Finset.mem_coe.mp hc₂)
    have h_eq : c₁ % Q = c₂ % Q := Nat.ModEq.cancel_right_of_coprime hcop.symm h_mod
    rwa [Nat.mod_eq_of_lt hc₁_lt, Nat.mod_eq_of_lt hc₂_lt] at h_eq
  have h_M_sum : ∑ c ∈ Finset.range Q, (M_fib c).card ≤ (X * Y).card := by
    rw [← Finset.card_biUnion h_M_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    rcases Finset.mem_image.mp hzc with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  have h_step : ∀ c ∈ Finset.range Q, (P_fib c).card ≤ 2 * (M_fib c).card := by
    intro c hc
    have h1 : (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 :=
      card_le_card_add_mul_card_mul_mul_two (P_fib c)
    have h2 : (S_fib c).card ≤ 1 := h_S_le_one c (Finset.mem_range.mp hc)
    calc
      (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 := h1
      _ ≤ 1 * (M_fib c).card * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ h2)
      _ = 2 * (M_fib c).card := by ring
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum] at h_sum
  have hP_card : P.card = X.card * Y.card := Finset.card_product X Y
  rw [← hP_card]
  exact h_sum.trans (Nat.mul_le_mul_left 2 h_M_sum)

/-- Bilateral Coprime Rectangular Sum-Product Theorem: if `0 < Q₁`, `0 < Q₂`, `Nat.Coprime Q₁ Q₂`,
`Nat.Coprime r (Q₁ * Q₂)`, `∀ x ∈ X, x % Q₁ = r % Q₁`, and `∀ y ∈ Y, y % Q₂ = r % Q₂`, then
fixing `(x + y) % (Q₁ * Q₂) = c` uniquely determines BOTH `x % (Q₁ * Q₂)` and `y % (Q₁ * Q₂)` by CRT.
Consequently, if every residue slice of `X` and `Y` modulo `Q₁ * Q₂` has cardinality at most `K`,
every fiber `P_c` has size `≤ K * K ≤ 2 * K * K`, yielding
`X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card)`. -/
theorem card_mul_le_card_add_add_card_mul_of_coprime_mod_eq_bilateral
    (X Y : Finset ℕ) (Q₁ Q₂ r K : ℕ)
    (hQ₁ : 0 < Q₁) (hQ₂ : 0 < Q₂) (hcop_Q : Nat.Coprime Q₁ Q₂)
    (hcop_r : Nat.Coprime r (Q₁ * Q₂))
    (hX : ∀ x ∈ X, x % Q₁ = r % Q₁) (hY : ∀ y ∈ Y, y % Q₂ = r % Q₂)
    (hKX : ∀ a < Q₁ * Q₂, (X.filter (fun x => x % (Q₁ * Q₂) = a)).card ≤ K)
    (hKY : ∀ b < Q₁ * Q₂, (Y.filter (fun y => y % (Q₁ * Q₂) = b)).card ≤ K) :
    X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card) := by
  let P := X ×ˢ Y
  let Q := Q₁ * Q₂
  have hQ : 0 < Q := Nat.mul_pos hQ₁ hQ₂
  have h_crt_eq : ∀ u v : ℕ, u % Q₁ = v % Q₁ → u % Q₂ = v % Q₂ → u % Q = v % Q := by
    intro u v h1 h2
    have h_le : ∀ a b : ℕ, a ≤ b → a % Q₁ = b % Q₁ → a % Q₂ = b % Q₂ → a % Q = b % Q := by
      intro a b hab hm1 hm2
      have hd1 : Q₁ ∣ b - a := by
        refine ⟨b / Q₁ - a / Q₁, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a Q₁
        have hb := Nat.div_add_mod b Q₁
        omega
      have hd2 : Q₂ ∣ b - a := by
        refine ⟨b / Q₂ - a / Q₂, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a Q₂
        have hb := Nat.div_add_mod b Q₂
        omega
      rcases hcop_Q.mul_dvd_of_dvd_of_dvd hd1 hd2 with ⟨q, hq⟩
      have hb_eq : b = a + Q * q := by
        dsimp [Q]
        omega
      rw [hb_eq, Nat.add_mul_mod_self_left]
    rcases le_total u v with hle | hle
    · exact h_le u v hle h1 h2
    · exact (h_le v u hle h1.symm h2.symm).symm
  have h_add_cancel_right_mod : ∀ a₁ a₂ b₁ b₂ m : ℕ, 0 < m →
      (a₁ + b₁) % m = (a₂ + b₂) % m → b₁ % m = b₂ % m → a₁ % m = a₂ % m := by
    intro a₁ a₂ b₁ b₂ m hm hsum hbmod
    have h1 := Nat.div_add_mod a₁ m
    have h2 := Nat.div_add_mod a₂ m
    have h3 := Nat.div_add_mod b₁ m
    have h4 := Nat.div_add_mod b₂ m
    have h_eq1 : (a₁ + b₁) % m = (a₁ % m + b₁ % m) % m := Nat.add_mod a₁ b₁ m
    have h_eq2 : (a₂ + b₂) % m = (a₂ % m + b₁ % m) % m := by
      rw [Nat.add_mod a₂ b₂ m, hbmod]
    have h_mod_eq : (a₁ % m + b₁ % m) % m = (a₂ % m + b₁ % m) % m := by
      rw [← h_eq1, hsum, h_eq2]
    have ha₁_lt : a₁ % m < m := Nat.mod_lt a₁ hm
    have ha₂_lt : a₂ % m < m := Nat.mod_lt a₂ hm
    have h5 := Nat.div_add_mod (a₁ % m + b₁ % m) m
    have h6 := Nat.div_add_mod (a₂ % m + b₁ % m) m
    rcases le_total (a₁ % m) (a₂ % m) with hle | hle
    · have hdvd : m ∣ a₂ % m - a₁ % m := by
        refine ⟨(a₂ % m + b₁ % m) / m - (a₁ % m + b₁ % m) / m, ?_⟩
        rw [Nat.mul_sub]
        omega
      have h0 : a₂ % m - a₁ % m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : m ∣ a₁ % m - a₂ % m := by
        refine ⟨(a₁ % m + b₁ % m) / m - (a₂ % m + b₁ % m) / m, ?_⟩
        rw [Nat.mul_sub]
        omega
      have h0 : a₁ % m - a₂ % m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  have hK : ∀ c < Q, (P.filter (fun p => (p.1 + p.2) % Q = c)).card ≤ 2 * K * K := by
    intro c _
    let F := P.filter (fun p => (p.1 + p.2) % Q = c)
    change F.card ≤ 2 * K * K
    rcases F.eq_empty_or_nonempty with hemp | ⟨⟨x₀, y₀⟩, hp₀⟩
    · rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · rcases Finset.mem_filter.mp hp₀ with ⟨hp₀P, hc₀⟩
      rcases Finset.mem_product.mp hp₀P with ⟨hx₀, hy₀⟩
      let a₀ := x₀ % Q
      let b₀ := y₀ % Q
      have ha₀ : a₀ < Q := Nat.mod_lt x₀ hQ
      have hb₀ : b₀ < Q := Nat.mod_lt y₀ hQ
      have h_sub : F ⊆ (X.filter (fun x => x % Q = a₀)) ×ˢ (Y.filter (fun y => y % Q = b₀)) := by
        intro ⟨x, y⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hc⟩
        rcases Finset.mem_product.mp hpP with ⟨hx, hy⟩
        dsimp at hc₀ hc
        have hsum_Q₁ : (x + y) % Q₁ = (x₀ + y₀) % Q₁ := by
          rw [← Nat.mod_mod_of_dvd (x + y) (dvd_mul_right Q₁ Q₂), hc,
            ← hc₀, Nat.mod_mod_of_dvd (x₀ + y₀) (dvd_mul_right Q₁ Q₂)]
        have hsum_Q₂ : (x + y) % Q₂ = (x₀ + y₀) % Q₂ := by
          rw [← Nat.mod_mod_of_dvd (x + y) (dvd_mul_left Q₂ Q₁), hc,
            ← hc₀, Nat.mod_mod_of_dvd (x₀ + y₀) (dvd_mul_left Q₂ Q₁)]
        have hx_Q₁ : x % Q₁ = x₀ % Q₁ := (hX x hx).trans (hX x₀ hx₀).symm
        have hy_Q₂ : y % Q₂ = y₀ % Q₂ := (hY y hy).trans (hY y₀ hy₀).symm
        have hx_Q₂ : x % Q₂ = x₀ % Q₂ :=
          h_add_cancel_right_mod x x₀ y y₀ Q₂ hQ₂ hsum_Q₂ hy_Q₂
        have hy_Q₁ : y % Q₁ = y₀ % Q₁ := by
          rw [add_comm x y, add_comm x₀ y₀] at hsum_Q₁
          exact h_add_cancel_right_mod y y₀ x x₀ Q₁ hQ₁ hsum_Q₁ hx_Q₁
        have hx_Q : x % Q = a₀ := h_crt_eq x x₀ hx_Q₁ hx_Q₂
        have hy_Q : y % Q = b₀ := h_crt_eq y y₀ hy_Q₁ hy_Q₂
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hx_Q⟩, Finset.mem_filter.mpr ⟨hy, hy_Q⟩⟩
      calc
        F.card ≤ ((X.filter (fun x => x % Q = a₀)) ×ˢ (Y.filter (fun y => y % Q = b₀))).card :=
          Finset.card_le_card h_sub
        _ = (X.filter (fun x => x % Q = a₀)).card * (Y.filter (fun y => y % Q = b₀)).card :=
          Finset.card_product _ _
        _ ≤ K * K := Nat.mul_le_mul (hKX a₀ ha₀) (hKY b₀ hb₀)
        _ ≤ 2 * K * K := by nlinarith
  have hP_mod : ∀ p ∈ P, p.1 % Q₁ = r % Q₁ ∧ p.2 % Q₂ = r % Q₂ := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact ⟨hX p.1 hx, hY p.2 hy⟩
  have h_main := card_le_card_add_add_card_mul_mul_two_of_mod_eq_bilateral
    P Q₁ Q₂ r K hQ₁ hQ₂ hcop_r hP_mod hK
  have hP_card : P.card = X.card * Y.card := Finset.card_product X Y
  have h_add_sub : P.image (fun p => p.1 + p.2) ⊆ X + Y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact Finset.add_mem_add hx hy
  have h_mul_sub : P.image (fun p => p.1 * p.2) ⊆ X * Y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  rw [← hP_card]
  exact h_main.trans (Nat.mul_le_mul_left (2 * K)
    (Nat.add_le_add (Finset.card_le_card h_add_sub) (Finset.card_le_card h_mul_sub)))

/-- Universal Translation-Invariant Bilateral LCM-Modulo Sumset Lower Bound:
for any `X Y : Finset ℕ` and any `m₁ m₂ r₁ r₂ : ℕ` with `0 < m₁`, `0 < m₂`,
`∀ x ∈ X, x % m₁ = r₁ % m₁`, and `∀ y ∈ Y, y % m₂ = r₂ % m₂` (with no coprimality assumption),
letting `L = Nat.lcm m₁ m₂`, we have
`(X.image (fun x => x % L)).card * (Y.image (fun y => y % L)).card ≤ (X + Y).card`. -/
theorem card_mod_lcm_mul_card_mod_lcm_le_card_add_of_mod_eq
    (X Y : Finset ℕ) (m₁ m₂ r₁ r₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hX : ∀ x ∈ X, x % m₁ = r₁ % m₁) (hY : ∀ y ∈ Y, y % m₂ = r₂ % m₂) :
    (X.image (fun x => x % Nat.lcm m₁ m₂)).card *
      (Y.image (fun y => y % Nat.lcm m₁ m₂)).card ≤ (X + Y).card := by
  let L := Nat.lcm m₁ m₂
  let Φ : ℕ → ℕ × ℕ := fun z => (z % m₂, z % m₁)
  let fX : ℕ → ℕ := fun a => (a + r₂) % m₂
  let fY : ℕ → ℕ := fun b => (r₁ + b) % m₁
  let IX := (X.image (fun x => x % L)).image fX
  let IY := (Y.image (fun y => y % L)).image fY
  have h_sub : IX ×ˢ IY ⊆ (X + Y).image Φ := by
    intro ⟨c₂, c₁⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hc₂, hc₁⟩
    rcases Finset.mem_image.mp hc₂ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hc₁ with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    refine Finset.mem_image.mpr ⟨x + y, Finset.add_mem_add hx hy, ?_⟩
    dsimp [Φ, fX, fY]
    have h1 : (x + y) % m₂ = (x % L + r₂) % m₂ := by
      have hxL : (x % L) % m₂ = x % m₂ := Nat.mod_mod_of_dvd x (Nat.dvd_lcm_right m₁ m₂)
      rw [Nat.add_mod x y m₂, hY y hy, ← hxL, ← Nat.add_mod (x % L) r₂ m₂]
    have h2 : (x + y) % m₁ = (r₁ + y % L) % m₁ := by
      have hyL : (y % L) % m₁ = y % m₁ := Nat.mod_mod_of_dvd y (Nat.dvd_lcm_left m₁ m₂)
      rw [Nat.add_mod x y m₁, hX x hx, ← hyL, ← Nat.add_mod r₁ (y % L) m₁]
    exact Prod.ext h1 h2
  have h_lcm_eq : ∀ u v k₁ k₂ : ℕ, u % k₁ = v % k₁ → u % k₂ = v % k₂ →
      u % Nat.lcm k₁ k₂ = v % Nat.lcm k₁ k₂ := by
    intro u v k₁ k₂ h1 h2
    have h_le : ∀ a b : ℕ, a ≤ b → a % k₁ = b % k₁ → a % k₂ = b % k₂ →
        a % Nat.lcm k₁ k₂ = b % Nat.lcm k₁ k₂ := by
      intro a b _ hm1 hm2
      have hd1 : k₁ ∣ b - a := by
        refine ⟨b / k₁ - a / k₁, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a k₁
        have hb := Nat.div_add_mod b k₁
        omega
      have hd2 : k₂ ∣ b - a := by
        refine ⟨b / k₂ - a / k₂, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a k₂
        have hb := Nat.div_add_mod b k₂
        omega
      rcases Nat.lcm_dvd hd1 hd2 with ⟨q, hq⟩
      have hb_eq : b = a + Nat.lcm k₁ k₂ * q := by omega
      rw [hb_eq, Nat.add_mul_mod_self_left]
    rcases le_total u v with hle | hle
    · exact h_le u v hle h1 h2
    · exact (h_le v u hle h1.symm h2.symm).symm
  have h_cancel_mod : ∀ a₁ a₂ c m : ℕ, 0 < m → (a₁ + c) % m = (a₂ + c) % m → a₁ % m = a₂ % m := by
    intro a₁ a₂ c m hm heq
    have h_eq1 : (a₁ % m + c % m) % m = (a₂ % m + c % m) % m := by
      rw [← Nat.add_mod a₁ c m, heq, Nat.add_mod a₂ c m]
    have ha₁_lt : a₁ % m < m := Nat.mod_lt a₁ hm
    have ha₂_lt : a₂ % m < m := Nat.mod_lt a₂ hm
    have h1 := Nat.div_add_mod (a₁ % m + c % m) m
    have h2 := Nat.div_add_mod (a₂ % m + c % m) m
    rcases le_total (a₁ % m) (a₂ % m) with hle | hle
    · have hdvd : m ∣ a₂ % m - a₁ % m := by
        refine ⟨(a₂ % m + c % m) / m - (a₁ % m + c % m) / m, ?_⟩
        rw [Nat.mul_sub]
        omega
      have h0 : a₂ % m - a₁ % m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : m ∣ a₁ % m - a₂ % m := by
        refine ⟨(a₁ % m + c % m) / m - (a₂ % m + c % m) / m, ?_⟩
        rw [Nat.mul_sub]
        omega
      have h0 : a₁ % m - a₂ % m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  have h_injX : Set.InjOn fX (X.image (fun x => x % L) : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ heq
    rcases Finset.mem_image.mp ha₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨x₂, hx₂, rfl⟩
    dsimp [fX] at heq
    have hm₂_eq : (x₁ % L) % m₂ = (x₂ % L) % m₂ :=
      h_cancel_mod (x₁ % L) (x₂ % L) r₂ m₂ hm₂ heq
    rw [Nat.mod_mod_of_dvd x₁ (Nat.dvd_lcm_right m₁ m₂),
      Nat.mod_mod_of_dvd x₂ (Nat.dvd_lcm_right m₁ m₂)] at hm₂_eq
    have hm₁_eq : x₁ % m₁ = x₂ % m₁ := (hX x₁ hx₁).trans (hX x₂ hx₂).symm
    exact h_lcm_eq x₁ x₂ m₁ m₂ hm₁_eq hm₂_eq
  have h_injY : Set.InjOn fY (Y.image (fun y => y % L) : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    rcases Finset.mem_image.mp hb₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨y₂, hy₂, rfl⟩
    dsimp [fY] at heq
    rw [add_comm r₁ (y₁ % L), add_comm r₁ (y₂ % L)] at heq
    have hm₁_eq : (y₁ % L) % m₁ = (y₂ % L) % m₁ :=
      h_cancel_mod (y₁ % L) (y₂ % L) r₁ m₁ hm₁ heq
    rw [Nat.mod_mod_of_dvd y₁ (Nat.dvd_lcm_left m₁ m₂),
      Nat.mod_mod_of_dvd y₂ (Nat.dvd_lcm_left m₁ m₂)] at hm₁_eq
    have hm₂_eq : y₁ % m₂ = y₂ % m₂ := (hY y₁ hy₁).trans (hY y₂ hy₂).symm
    exact h_lcm_eq y₁ y₂ m₁ m₂ hm₁_eq hm₂_eq
  have hIX_card : IX.card = (X.image (fun x => x % L)).card := Finset.card_image_of_injOn h_injX
  have hIY_card : IY.card = (Y.image (fun y => y % L)).card := Finset.card_image_of_injOn h_injY
  calc
    (X.image (fun x => x % L)).card * (Y.image (fun y => y % L)).card
      = IX.card * IY.card := by rw [hIX_card, hIY_card]
    _ = (IX ×ˢ IY).card := (Finset.card_product IX IY).symm
    _ ≤ ((X + Y).image Φ).card := Finset.card_le_card h_sub
    _ ≤ (X + Y).card := Finset.card_image_le

/-- Universal Multiplicative Bilateral LCM-Modulo Product-Set Lower Bound:
for any `X Y : Finset ℕ` and any `m₁ m₂ r₁ r₂ : ℕ` with `0 < m₁`, `0 < m₂`,
`Nat.Coprime r₁ m₁`, `Nat.Coprime r₂ m₂`, `∀ x ∈ X, x % m₁ = r₁ % m₁`, and
`∀ y ∈ Y, y % m₂ = r₂ % m₂` (with no coprimality assumption between `m₁` and `m₂` and no
upper bound on `X` or `Y`), letting `L = Nat.lcm m₁ m₂`, we have
`(X.image (fun x => x % L)).card * (Y.image (fun y => y % L)).card ≤ (X * Y).card`. -/
theorem card_mod_lcm_mul_card_mod_lcm_le_card_mul_of_mod_eq
    (X Y : Finset ℕ) (m₁ m₂ r₁ r₂ : ℕ)
    (_hm₁ : 0 < m₁) (_hm₂ : 0 < m₂)
    (hcop₁ : Nat.Coprime r₁ m₁) (hcop₂ : Nat.Coprime r₂ m₂)
    (hX : ∀ x ∈ X, x % m₁ = r₁ % m₁) (hY : ∀ y ∈ Y, y % m₂ = r₂ % m₂) :
    (X.image (fun x => x % Nat.lcm m₁ m₂)).card *
      (Y.image (fun y => y % Nat.lcm m₁ m₂)).card ≤ (X * Y).card := by
  let L := Nat.lcm m₁ m₂
  let Φ : ℕ → ℕ × ℕ := fun z => (z % m₂, z % m₁)
  let fX : ℕ → ℕ := fun a => (a * r₂) % m₂
  let fY : ℕ → ℕ := fun b => (r₁ * b) % m₁
  let IX := (X.image (fun x => x % L)).image fX
  let IY := (Y.image (fun y => y % L)).image fY
  have h_sub : IX ×ˢ IY ⊆ (X * Y).image Φ := by
    intro ⟨c₂, c₁⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hc₂, hc₁⟩
    rcases Finset.mem_image.mp hc₂ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hc₁ with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    refine Finset.mem_image.mpr ⟨x * y, Finset.mul_mem_mul hx hy, ?_⟩
    dsimp [Φ, fX, fY]
    have h1 : (x * y) % m₂ = (x % L * r₂) % m₂ := by
      have hxL : (x % L) % m₂ = x % m₂ := Nat.mod_mod_of_dvd x (Nat.dvd_lcm_right m₁ m₂)
      rw [Nat.mul_mod x y m₂, hY y hy, ← hxL, ← Nat.mul_mod (x % L) r₂ m₂]
    have h2 : (x * y) % m₁ = (r₁ * (y % L)) % m₁ := by
      have hyL : (y % L) % m₁ = y % m₁ := Nat.mod_mod_of_dvd y (Nat.dvd_lcm_left m₁ m₂)
      rw [Nat.mul_mod x y m₁, hX x hx, ← hyL, ← Nat.mul_mod r₁ (y % L) m₁]
    exact Prod.ext h1 h2
  have h_lcm_eq : ∀ u v : ℕ, u % m₁ = v % m₁ → u % m₂ = v % m₂ → u % L = v % L := by
    intro u v h1 h2
    have h_le : ∀ a b : ℕ, a ≤ b → a % m₁ = b % m₁ → a % m₂ = b % m₂ → a % L = b % L := by
      intro a b _ hm1 hm2
      have hd1 : m₁ ∣ b - a := by
        refine ⟨b / m₁ - a / m₁, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₁
        have hb := Nat.div_add_mod b m₁
        omega
      have hd2 : m₂ ∣ b - a := by
        refine ⟨b / m₂ - a / m₂, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₂
        have hb := Nat.div_add_mod b m₂
        omega
      rcases Nat.lcm_dvd hd1 hd2 with ⟨q, hq⟩
      have hb_eq : b = a + L * q := by
        dsimp [L]
        omega
      rw [hb_eq, Nat.add_mul_mod_self_left]
    rcases le_total u v with hle | hle
    · exact h_le u v hle h1 h2
    · exact (h_le v u hle h1.symm h2.symm).symm
  have h_injX : Set.InjOn fX (X.image (fun x => x % L) : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ heq
    rcases Finset.mem_image.mp ha₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨x₂, hx₂, rfl⟩
    dsimp [fX] at heq
    have hm₂_eq : (x₁ % L) % m₂ = (x₂ % L) % m₂ :=
      Nat.ModEq.cancel_right_of_coprime hcop₂.symm heq
    rw [Nat.mod_mod_of_dvd x₁ (Nat.dvd_lcm_right m₁ m₂),
      Nat.mod_mod_of_dvd x₂ (Nat.dvd_lcm_right m₁ m₂)] at hm₂_eq
    have hm₁_eq : x₁ % m₁ = x₂ % m₁ := (hX x₁ hx₁).trans (hX x₂ hx₂).symm
    exact h_lcm_eq x₁ x₂ hm₁_eq hm₂_eq
  have h_injY : Set.InjOn fY (Y.image (fun y => y % L) : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    rcases Finset.mem_image.mp hb₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨y₂, hy₂, rfl⟩
    dsimp [fY] at heq
    rw [mul_comm r₁ (y₁ % L), mul_comm r₁ (y₂ % L)] at heq
    have hm₁_eq : (y₁ % L) % m₁ = (y₂ % L) % m₁ :=
      Nat.ModEq.cancel_right_of_coprime hcop₁.symm heq
    rw [Nat.mod_mod_of_dvd y₁ (Nat.dvd_lcm_left m₁ m₂),
      Nat.mod_mod_of_dvd y₂ (Nat.dvd_lcm_left m₁ m₂)] at hm₁_eq
    have hm₂_eq : y₁ % m₂ = y₂ % m₂ := (hY y₁ hy₁).trans (hY y₂ hy₂).symm
    exact h_lcm_eq y₁ y₂ hm₁_eq hm₂_eq
  have hIX_card : IX.card = (X.image (fun x => x % L)).card := Finset.card_image_of_injOn h_injX
  have hIY_card : IY.card = (Y.image (fun y => y % L)).card := Finset.card_image_of_injOn h_injY
  calc
    (X.image (fun x => x % L)).card * (Y.image (fun y => y % L)).card
      = IX.card * IY.card := by rw [hIX_card, hIY_card]
    _ = (IX ×ˢ IY).card := (Finset.card_product IX IY).symm
    _ ≤ ((X * Y).image Φ).card := Finset.card_le_card h_sub
    _ ≤ (X * Y).card := Finset.card_image_le

/-- Exact Bilateral LCM Scale Sumset Lower Bound: if `0 < m₁`, `0 < m₂`,
`∀ x ∈ X, x % m₁ = r₁ % m₁`, `∀ y ∈ Y, y % m₂ = r₂ % m₂`, and every element of `X` and `Y` is
strictly less than `Nat.lcm m₁ m₂`, then `X.card * Y.card ≤ (X + Y).card`. -/
theorem card_mul_le_card_add_of_mod_eq_and_lt_lcm
    (X Y : Finset ℕ) (m₁ m₂ r₁ r₂ : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hX : ∀ x ∈ X, x % m₁ = r₁ % m₁) (hY : ∀ y ∈ Y, y % m₂ = r₂ % m₂)
    (hX_lt : ∀ x ∈ X, x < Nat.lcm m₁ m₂) (hY_lt : ∀ y ∈ Y, y < Nat.lcm m₁ m₂) :
    X.card * Y.card ≤ (X + Y).card := by
  let L := Nat.lcm m₁ m₂
  have hX_img : (X.image (fun x => x % L)).card = X.card := by
    refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ heq => ?_
    change x₁ % L = x₂ % L at heq
    rw [Nat.mod_eq_of_lt (hX_lt x₁ hx₁), Nat.mod_eq_of_lt (hX_lt x₂ hx₂)] at heq
    exact heq
  have hY_img : (Y.image (fun y => y % L)).card = Y.card := by
    refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ heq => ?_
    change y₁ % L = y₂ % L at heq
    rw [Nat.mod_eq_of_lt (hY_lt y₁ hy₁), Nat.mod_eq_of_lt (hY_lt y₂ hy₂)] at heq
    exact heq
  rw [← hX_img, ← hY_img]
  exact card_mod_lcm_mul_card_mod_lcm_le_card_add_of_mod_eq X Y m₁ m₂ r₁ r₂ hm₁ hm₂ hX hY

/-- One-Sided LCM Scale Additive Injectivity Theorem: if `0 < m₁`, `0 < m₂`,
`∀ x ∈ X, x % m₁ = r₁ % m₁ ∧ x < Nat.lcm m₁ m₂`, and `∀ y ∈ Y, y % m₂ = r₂ % m₂`
(with no upper bound on `Y` and no coprimality assumption), then `(x, y) ↦ x + y` is injective
on `X ×ˢ Y`, yielding `X.card * Y.card ≤ (X + Y).card`. -/
theorem card_mul_le_card_add_of_mod_eq_and_lt_lcm_left
    (X Y : Finset ℕ) (m₁ m₂ r₁ r₂ : ℕ)
    (_hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hX : ∀ x ∈ X, x % m₁ = r₁ % m₁ ∧ x < Nat.lcm m₁ m₂)
    (hY : ∀ y ∈ Y, y % m₂ = r₂ % m₂) :
    X.card * Y.card ≤ (X + Y).card := by
  let L := Nat.lcm m₁ m₂
  have h_lcm_eq : ∀ u v : ℕ, u % m₁ = v % m₁ → u % m₂ = v % m₂ → u % L = v % L := by
    intro u v h1 h2
    have h_le : ∀ a b : ℕ, a ≤ b → a % m₁ = b % m₁ → a % m₂ = b % m₂ → a % L = b % L := by
      intro a b _ hm1 hm2
      have hd1 : m₁ ∣ b - a := by
        refine ⟨b / m₁ - a / m₁, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₁
        have hb := Nat.div_add_mod b m₁
        omega
      have hd2 : m₂ ∣ b - a := by
        refine ⟨b / m₂ - a / m₂, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₂
        have hb := Nat.div_add_mod b m₂
        omega
      rcases Nat.lcm_dvd hd1 hd2 with ⟨q, hq⟩
      have hb_eq : b = a + L * q := by
        dsimp [L]
        omega
      rw [hb_eq, Nat.add_mul_mod_self_left]
    rcases le_total u v with hle | hle
    · exact h_le u v hle h1 h2
    · exact (h_le v u hle h1.symm h2.symm).symm
  have h_inj : Set.InjOn (fun p : ℕ × ℕ => p.1 + p.2) ((X ×ˢ Y : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    dsimp at heq
    rcases Finset.mem_product.mp hp₁ with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hx₂, hy₂⟩
    have h_mod_sum : (x₁ % m₂ + r₂ % m₂) % m₂ = (x₂ % m₂ + r₂ % m₂) % m₂ := by
      calc
        (x₁ % m₂ + r₂ % m₂) % m₂ = (x₁ % m₂ + y₁ % m₂) % m₂ := by rw [hY y₁ hy₁]
        _ = (x₁ + y₁) % m₂ := (Nat.add_mod x₁ y₁ m₂).symm
        _ = (x₂ + y₂) % m₂ := by rw [heq]
        _ = (x₂ % m₂ + y₂ % m₂) % m₂ := Nat.add_mod x₂ y₂ m₂
        _ = (x₂ % m₂ + r₂ % m₂) % m₂ := by rw [hY y₂ hy₂]
    have hx₁_lt : x₁ % m₂ < m₂ := Nat.mod_lt x₁ hm₂
    have hx₂_lt : x₂ % m₂ < m₂ := Nat.mod_lt x₂ hm₂
    have h1 := Nat.div_add_mod (x₁ % m₂ + r₂ % m₂) m₂
    have h2 := Nat.div_add_mod (x₂ % m₂ + r₂ % m₂) m₂
    have hx_m₂ : x₁ % m₂ = x₂ % m₂ := by
      rcases le_total (x₁ % m₂) (x₂ % m₂) with hle | hle
      · have hdvd : m₂ ∣ x₂ % m₂ - x₁ % m₂ := by
          refine ⟨(x₂ % m₂ + r₂ % m₂) / m₂ - (x₁ % m₂ + r₂ % m₂) / m₂, ?_⟩
          rw [Nat.mul_sub]
          omega
        have h0 : x₂ % m₂ - x₁ % m₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      · have hdvd : m₂ ∣ x₁ % m₂ - x₂ % m₂ := by
          refine ⟨(x₁ % m₂ + r₂ % m₂) / m₂ - (x₂ % m₂ + r₂ % m₂) / m₂, ?_⟩
          rw [Nat.mul_sub]
          omega
        have h0 : x₁ % m₂ - x₂ % m₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
    have hx_m₁ : x₁ % m₁ = x₂ % m₁ := (hX x₁ hx₁).1.trans (hX x₂ hx₂).1.symm
    have hx_L : x₁ % L = x₂ % L := h_lcm_eq x₁ x₂ hx_m₁ hx_m₂
    rw [Nat.mod_eq_of_lt (hX x₁ hx₁).2, Nat.mod_eq_of_lt (hX x₂ hx₂).2] at hx_L
    have hy_eq : y₁ = y₂ := by omega
    exact Prod.ext hx_L hy_eq
  have h_sub : (X ×ˢ Y).image (fun p => p.1 + p.2) ⊆ X + Y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact Finset.add_mem_add hx hy
  rw [← Finset.card_product, ← Finset.card_image_of_injOn h_inj]
  exact Finset.card_le_card h_sub

/-- One-Sided LCM Scale Multiplicative Injectivity Theorem: if `0 < m₁`, `0 < m₂`,
`Nat.Coprime r₂ m₂`, `∀ x ∈ X, 0 < x ∧ x % m₁ = r₁ % m₁ ∧ x < Nat.lcm m₁ m₂`, and
`∀ y ∈ Y, y % m₂ = r₂ % m₂` (with no upper bound on `Y` and no coprimality on `r₁` or `m₁`),
then `(x, y) ↦ x * y` is injective on `X ×ˢ Y`, yielding `X.card * Y.card ≤ (X * Y).card`. -/
theorem card_mul_le_card_mul_of_mod_eq_and_lt_lcm_left
    (X Y : Finset ℕ) (m₁ m₂ r₁ r₂ : ℕ)
    (_hm₁ : 0 < m₁) (_hm₂ : 0 < m₂) (hcop : Nat.Coprime r₂ m₂)
    (hX : ∀ x ∈ X, 0 < x ∧ x % m₁ = r₁ % m₁ ∧ x < Nat.lcm m₁ m₂)
    (hY : ∀ y ∈ Y, y % m₂ = r₂ % m₂) :
    X.card * Y.card ≤ (X * Y).card := by
  let L := Nat.lcm m₁ m₂
  have h_lcm_eq : ∀ u v : ℕ, u % m₁ = v % m₁ → u % m₂ = v % m₂ → u % L = v % L := by
    intro u v h1 h2
    have h_le : ∀ a b : ℕ, a ≤ b → a % m₁ = b % m₁ → a % m₂ = b % m₂ → a % L = b % L := by
      intro a b _ hm1 hm2
      have hd1 : m₁ ∣ b - a := by
        refine ⟨b / m₁ - a / m₁, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₁
        have hb := Nat.div_add_mod b m₁
        omega
      have hd2 : m₂ ∣ b - a := by
        refine ⟨b / m₂ - a / m₂, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₂
        have hb := Nat.div_add_mod b m₂
        omega
      rcases Nat.lcm_dvd hd1 hd2 with ⟨q, hq⟩
      have hb_eq : b = a + L * q := by
        dsimp [L]
        omega
      rw [hb_eq, Nat.add_mul_mod_self_left]
    rcases le_total u v with hle | hle
    · exact h_le u v hle h1 h2
    · exact (h_le v u hle h1.symm h2.symm).symm
  have h_inj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((X ×ˢ Y : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    dsimp at heq
    rcases Finset.mem_product.mp hp₁ with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨hx₂, hy₂⟩
    have h_mod_mul : (x₁ * r₂) % m₂ = (x₂ * r₂) % m₂ := by
      calc
        (x₁ * r₂) % m₂ = ((x₁ % m₂) * (r₂ % m₂)) % m₂ := Nat.mul_mod x₁ r₂ m₂
        _ = ((x₁ % m₂) * (y₁ % m₂)) % m₂ := by rw [hY y₁ hy₁]
        _ = (x₁ * y₁) % m₂ := (Nat.mul_mod x₁ y₁ m₂).symm
        _ = (x₂ * y₂) % m₂ := by rw [heq]
        _ = ((x₂ % m₂) * (y₂ % m₂)) % m₂ := Nat.mul_mod x₂ y₂ m₂
        _ = ((x₂ % m₂) * (r₂ % m₂)) % m₂ := by rw [hY y₂ hy₂]
        _ = (x₂ * r₂) % m₂ := (Nat.mul_mod x₂ r₂ m₂).symm
    have hx_m₂ : x₁ % m₂ = x₂ % m₂ :=
      Nat.ModEq.cancel_right_of_coprime hcop.symm h_mod_mul
    have hx_m₁ : x₁ % m₁ = x₂ % m₁ := (hX x₁ hx₁).2.1.trans (hX x₂ hx₂).2.1.symm
    have hx_L : x₁ % L = x₂ % L := h_lcm_eq x₁ x₂ hx_m₁ hx_m₂
    rw [Nat.mod_eq_of_lt (hX x₁ hx₁).2.2, Nat.mod_eq_of_lt (hX x₂ hx₂).2.2] at hx_L
    have hy_eq : y₁ = y₂ := by
      rw [hx_L] at heq
      exact Nat.eq_of_mul_eq_mul_left (hX x₂ hx₂).1 heq
    exact Prod.ext hx_L hy_eq
  have h_sub : (X ×ˢ Y).image (fun p => p.1 * p.2) ⊆ X * Y := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  rw [← Finset.card_product, ← Finset.card_image_of_injOn h_inj]
  exact Finset.card_le_card h_sub

/-- Unilateral Residue-Count Sumset Lower Bound: for any `X Y : Finset ℕ` and `m r : ℕ` with
`0 < m` and `∀ x ∈ X, x % m = r % m`, we have
`X.card * (Y.image (fun y => y % m)).card ≤ (X + Y).card`. -/
theorem card_mul_card_image_mod_le_card_add
    (X Y : Finset ℕ) (m r : ℕ) (hm : 0 < m)
    (hX : ∀ x ∈ X, x % m = r % m) :
    X.card * (Y.image (fun y => y % m)).card ≤ (X + Y).card := by
  let Y_slice : ℕ → Finset ℕ := fun c => Y.filter (fun y => y % m = c)
  let I := Y.image (fun y => y % m)
  have hI_sub : I ⊆ Finset.range m := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨y, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt y hm)
  have h_slice : ∀ c ∈ I, X.card ≤ (Y_slice c + X).card := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨y₀, hy₀, rfl⟩
    have hy₀_mem : y₀ ∈ Y_slice (y₀ % m) := Finset.mem_filter.mpr ⟨hy₀, rfl⟩
    have h_sub : X.image (fun x => y₀ + x) ⊆ Y_slice (y₀ % m) + X := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact Finset.add_mem_add hy₀_mem hx
    have h_inj : Set.InjOn (fun x => y₀ + x) (X : Set ℕ) := by
      intro x₁ _ x₂ _ heq
      dsimp at heq
      omega
    rw [← Finset.card_image_of_injOn h_inj]
    exact Finset.card_le_card h_sub
  have h_disj := sum_card_add_ge_of_mod_eq_right Y X m r hX
  rw [add_comm Y X] at h_disj
  calc
    X.card * I.card = ∑ _c ∈ I, X.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ c ∈ I, (Y_slice c + X).card := Finset.sum_le_sum h_slice
    _ ≤ ∑ c ∈ Finset.range m, (Y_slice c + X).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hI_sub (fun _ _ _ => Nat.zero_le _)
    _ ≤ (X + Y).card := h_disj

/-- Unilateral Residue-Count Product-Set Lower Bound: for any `X Y : Finset ℕ` and `m r : ℕ` with
`0 < m`, `Nat.Coprime r m`, `∀ x ∈ X, x % m = r % m`, and `∀ y ∈ Y, 0 < y`, we have
`X.card * (Y.image (fun y => y % m)).card ≤ (X * Y).card`. -/
theorem card_mul_card_image_mod_le_card_mul
    (X Y : Finset ℕ) (m r : ℕ) (hm : 0 < m) (hcop : Nat.Coprime r m)
    (hX : ∀ x ∈ X, x % m = r % m) (hY_pos : ∀ y ∈ Y, 0 < y) :
    X.card * (Y.image (fun y => y % m)).card ≤ (X * Y).card := by
  let Y_slice : ℕ → Finset ℕ := fun c => Y.filter (fun y => y % m = c)
  let I := Y.image (fun y => y % m)
  have hI_sub : I ⊆ Finset.range m := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨y, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt y hm)
  have h_slice : ∀ c ∈ I, X.card ≤ (Y_slice c * X).card := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨y₀, hy₀, rfl⟩
    have hy₀_mem : y₀ ∈ Y_slice (y₀ % m) := Finset.mem_filter.mpr ⟨hy₀, rfl⟩
    have hy₀_pos : 0 < y₀ := hY_pos y₀ hy₀
    have h_sub : X.image (fun x => y₀ * x) ⊆ Y_slice (y₀ % m) * X := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact Finset.mul_mem_mul hy₀_mem hx
    have h_inj : Set.InjOn (fun x => y₀ * x) (X : Set ℕ) := by
      intro x₁ _ x₂ _ heq
      dsimp at heq
      exact Nat.eq_of_mul_eq_mul_left hy₀_pos heq
    rw [← Finset.card_image_of_injOn h_inj]
    exact Finset.card_le_card h_sub
  have h_disj := sum_card_mul_ge_of_mod_eq_right Y X m r hcop hX
  rw [mul_comm Y X] at h_disj
  calc
    X.card * I.card = ∑ _c ∈ I, X.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ c ∈ I, (Y_slice c * X).card := Finset.sum_le_sum h_slice
    _ ≤ ∑ c ∈ Finset.range m, (Y_slice c * X).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hI_sub (fun _ _ _ => Nat.zero_le _)
    _ ≤ (X * Y).card := h_disj

/-- Bilateral LCM Slice-Bounded Additive Theorem: if `0 < m₁`, `0 < m₂`,
`∀ x ∈ X, x % m₁ = r₁ % m₁`, `∀ y ∈ Y, y % m₂ = r₂ % m₂`, and every residue slice of `X`
modulo `Nat.lcm m₁ m₂` has cardinality at most `K`, then
`X.card * Y.card ≤ K * (X + Y).card`. -/
theorem card_mul_le_card_add_of_mod_eq_and_slice_lcm_le
    (X Y : Finset ℕ) (m₁ m₂ r₁ r₂ K : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hX : ∀ x ∈ X, x % m₁ = r₁ % m₁) (hY : ∀ y ∈ Y, y % m₂ = r₂ % m₂)
    (hK : ∀ a < Nat.lcm m₁ m₂, (X.filter (fun x => x % Nat.lcm m₁ m₂ = a)).card ≤ K) :
    X.card * Y.card ≤ K * (X + Y).card := by
  let L := Nat.lcm m₁ m₂
  have hL_pos : 0 < L := Nat.lcm_pos hm₁ hm₂
  let X_slice : ℕ → Finset ℕ := fun c => X.filter (fun x => x % m₂ = c)
  have h_lcm_eq : ∀ u v : ℕ, u % m₁ = v % m₁ → u % m₂ = v % m₂ → u % L = v % L := by
    intro u v h1 h2
    have h_le : ∀ a b : ℕ, a ≤ b → a % m₁ = b % m₁ → a % m₂ = b % m₂ → a % L = b % L := by
      intro a b _ hm1 hm2
      have hd1 : m₁ ∣ b - a := by
        refine ⟨b / m₁ - a / m₁, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₁
        have hb := Nat.div_add_mod b m₁
        omega
      have hd2 : m₂ ∣ b - a := by
        refine ⟨b / m₂ - a / m₂, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₂
        have hb := Nat.div_add_mod b m₂
        omega
      rcases Nat.lcm_dvd hd1 hd2 with ⟨q, hq⟩
      have hb_eq : b = a + L * q := by
        dsimp [L]
        omega
      rw [hb_eq, Nat.add_mul_mod_self_left]
    rcases le_total u v with hle | hle
    · exact h_le u v hle h1 h2
    · exact (h_le v u hle h1.symm h2.symm).symm
  have h_slice : ∀ c ∈ Finset.range m₂, (X_slice c).card * Y.card ≤ K * (X_slice c + Y).card := by
    intro c _
    rcases (X_slice c).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, Finset.card_empty, Nat.zero_mul]
      exact Nat.zero_le _
    · rcases Finset.mem_filter.mp hx₀ with ⟨hx₀X, hx₀_m₂⟩
      let a₀ := x₀ % L
      have ha₀ : a₀ < L := Nat.mod_lt x₀ hL_pos
      have h_sub_K : X_slice c ⊆ X.filter (fun x => x % L = a₀) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxX, hx_m₂⟩
        have hm₁_eq : x % m₁ = x₀ % m₁ := (hX x hxX).trans (hX x₀ hx₀X).symm
        have hm₂_eq : x % m₂ = x₀ % m₂ := hx_m₂.trans hx₀_m₂.symm
        exact Finset.mem_filter.mpr ⟨hxX, h_lcm_eq x x₀ hm₁_eq hm₂_eq⟩
      have h_card_K : (X_slice c).card ≤ K := (Finset.card_le_card h_sub_K).trans (hK a₀ ha₀)
      have h_sub_Y : Y.image (fun y => x₀ + y) ⊆ X_slice c + Y := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact Finset.add_mem_add hx₀ hy
      have h_inj_Y : Set.InjOn (fun y => x₀ + y) (Y : Set ℕ) := by
        intro y₁ _ y₂ _ heq
        dsimp at heq
        omega
      have h_card_Y : Y.card ≤ (X_slice c + Y).card := by
        rw [← Finset.card_image_of_injOn h_inj_Y]
        exact Finset.card_le_card h_sub_Y
      exact Nat.mul_le_mul h_card_K h_card_Y
  have h_sum := Finset.sum_le_sum h_slice
  rw [← Finset.sum_mul, sum_card_filter_mod_eq X m₂ hm₂, ← Finset.mul_sum] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left K (sum_card_add_ge_of_mod_eq_right X Y m₂ r₂ hY))

/-- Bilateral LCM Slice-Bounded Multiplicative Theorem: if `0 < m₁`, `0 < m₂`, `Nat.Coprime r₂ m₂`,
`∀ x ∈ X, 0 < x ∧ x % m₁ = r₁ % m₁`, `∀ y ∈ Y, y % m₂ = r₂ % m₂`, and every residue slice of `X`
modulo `Nat.lcm m₁ m₂` has cardinality at most `K`, then
`X.card * Y.card ≤ K * (X * Y).card`. -/
theorem card_mul_le_card_mul_of_mod_eq_and_slice_lcm_le
    (X Y : Finset ℕ) (m₁ m₂ r₁ r₂ K : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : Nat.Coprime r₂ m₂)
    (hX : ∀ x ∈ X, 0 < x ∧ x % m₁ = r₁ % m₁) (hY : ∀ y ∈ Y, y % m₂ = r₂ % m₂)
    (hK : ∀ a < Nat.lcm m₁ m₂, (X.filter (fun x => x % Nat.lcm m₁ m₂ = a)).card ≤ K) :
    X.card * Y.card ≤ K * (X * Y).card := by
  let L := Nat.lcm m₁ m₂
  have hL_pos : 0 < L := Nat.lcm_pos hm₁ hm₂
  let X_slice : ℕ → Finset ℕ := fun c => X.filter (fun x => x % m₂ = c)
  have h_lcm_eq : ∀ u v : ℕ, u % m₁ = v % m₁ → u % m₂ = v % m₂ → u % L = v % L := by
    intro u v h1 h2
    have h_le : ∀ a b : ℕ, a ≤ b → a % m₁ = b % m₁ → a % m₂ = b % m₂ → a % L = b % L := by
      intro a b _ hm1 hm2
      have hd1 : m₁ ∣ b - a := by
        refine ⟨b / m₁ - a / m₁, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₁
        have hb := Nat.div_add_mod b m₁
        omega
      have hd2 : m₂ ∣ b - a := by
        refine ⟨b / m₂ - a / m₂, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₂
        have hb := Nat.div_add_mod b m₂
        omega
      rcases Nat.lcm_dvd hd1 hd2 with ⟨q, hq⟩
      have hb_eq : b = a + L * q := by
        dsimp [L]
        omega
      rw [hb_eq, Nat.add_mul_mod_self_left]
    rcases le_total u v with hle | hle
    · exact h_le u v hle h1 h2
    · exact (h_le v u hle h1.symm h2.symm).symm
  have h_slice : ∀ c ∈ Finset.range m₂, (X_slice c).card * Y.card ≤ K * (X_slice c * Y).card := by
    intro c _
    rcases (X_slice c).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, Finset.card_empty, Nat.zero_mul]
      exact Nat.zero_le _
    · rcases Finset.mem_filter.mp hx₀ with ⟨hx₀X, hx₀_m₂⟩
      let a₀ := x₀ % L
      have ha₀ : a₀ < L := Nat.mod_lt x₀ hL_pos
      have h_sub_K : X_slice c ⊆ X.filter (fun x => x % L = a₀) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxX, hx_m₂⟩
        have hm₁_eq : x % m₁ = x₀ % m₁ := (hX x hxX).2.trans (hX x₀ hx₀X).2.symm
        have hm₂_eq : x % m₂ = x₀ % m₂ := hx_m₂.trans hx₀_m₂.symm
        exact Finset.mem_filter.mpr ⟨hxX, h_lcm_eq x x₀ hm₁_eq hm₂_eq⟩
      have h_card_K : (X_slice c).card ≤ K := (Finset.card_le_card h_sub_K).trans (hK a₀ ha₀)
      have h_sub_Y : Y.image (fun y => x₀ * y) ⊆ X_slice c * Y := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact Finset.mul_mem_mul hx₀ hy
      have h_inj_Y : Set.InjOn (fun y => x₀ * y) (Y : Set ℕ) := by
        intro y₁ _ y₂ _ heq
        dsimp at heq
        exact Nat.eq_of_mul_eq_mul_left (hX x₀ hx₀X).1 heq
      have h_card_Y : Y.card ≤ (X_slice c * Y).card := by
        rw [← Finset.card_image_of_injOn h_inj_Y]
        exact Finset.card_le_card h_sub_Y
      exact Nat.mul_le_mul h_card_K h_card_Y
  have h_sum := Finset.sum_le_sum h_slice
  rw [← Finset.sum_mul, sum_card_filter_mod_eq X m₂ hm₂, ← Finset.mul_sum] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left K (sum_card_mul_ge_of_mod_eq_right X Y m₂ r₂ hcop hY))

/-- Universal Bilateral LCM Simultaneous Sum-Product Theorem: for any `X Y : Finset ℕ` and
`m₁ m₂ r₁ r₂ K : ℕ` with `0 < m₁`, `0 < m₂`, `Nat.Coprime r₁ m₁`, `Nat.Coprime r₂ m₂`,
`∀ x ∈ X, x % m₁ = r₁ % m₁`, and `∀ y ∈ Y, y % m₂ = r₂ % m₂` (with no coprimality assumption
between `m₁` and `m₂` and no compatibility required between `r₁` and `r₂`), if every residue
slice of `X` and `Y` modulo `Nat.lcm m₁ m₂` has cardinality at most `K`, then
`X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card)`. -/
theorem card_mul_le_card_add_add_card_mul_of_mod_eq_lcm_bilateral
    (X Y : Finset ℕ) (m₁ m₂ r₁ r₂ K : ℕ)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hcop₁ : Nat.Coprime r₁ m₁) (hcop₂ : Nat.Coprime r₂ m₂)
    (hX : ∀ x ∈ X, x % m₁ = r₁ % m₁) (hY : ∀ y ∈ Y, y % m₂ = r₂ % m₂)
    (hKX : ∀ a < Nat.lcm m₁ m₂, (X.filter (fun x => x % Nat.lcm m₁ m₂ = a)).card ≤ K)
    (hKY : ∀ b < Nat.lcm m₁ m₂, (Y.filter (fun y => y % Nat.lcm m₁ m₂ = b)).card ≤ K) :
    X.card * Y.card ≤ 2 * K * ((X + Y).card + (X * Y).card) := by
  let L := Nat.lcm m₁ m₂
  have hL_pos : 0 < L := Nat.lcm_pos hm₁ hm₂
  let X_slice : ℕ → Finset ℕ := fun c => X.filter (fun x => x % m₂ = c)
  have h_lcm_eq : ∀ u v : ℕ, u % m₁ = v % m₁ → u % m₂ = v % m₂ → u % L = v % L := by
    intro u v h1 h2
    have h_le : ∀ a b : ℕ, a ≤ b → a % m₁ = b % m₁ → a % m₂ = b % m₂ → a % L = b % L := by
      intro a b _ hm1 hm2
      have hd1 : m₁ ∣ b - a := by
        refine ⟨b / m₁ - a / m₁, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₁
        have hb := Nat.div_add_mod b m₁
        omega
      have hd2 : m₂ ∣ b - a := by
        refine ⟨b / m₂ - a / m₂, ?_⟩
        rw [Nat.mul_sub]
        have ha := Nat.div_add_mod a m₂
        have hb := Nat.div_add_mod b m₂
        omega
      rcases Nat.lcm_dvd hd1 hd2 with ⟨q, hq⟩
      have hb_eq : b = a + L * q := by
        dsimp [L]
        omega
      rw [hb_eq, Nat.add_mul_mod_self_left]
    rcases le_total u v with hle | hle
    · exact h_le u v hle h1 h2
    · exact (h_le v u hle h1.symm h2.symm).symm
  have hX_slice_card : ∀ c < m₂, (X_slice c).card ≤ K := by
    intro c _
    rcases (X_slice c).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · rcases Finset.mem_filter.mp hx₀ with ⟨hx₀X, hx₀_m₂⟩
      let a₀ := x₀ % L
      have ha₀ : a₀ < L := Nat.mod_lt x₀ hL_pos
      have h_sub : X_slice c ⊆ X.filter (fun x => x % L = a₀) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxX, hx_m₂⟩
        have hm₁_eq : x % m₁ = x₀ % m₁ := (hX x hxX).trans (hX x₀ hx₀X).symm
        have hm₂_eq : x % m₂ = x₀ % m₂ := hx_m₂.trans hx₀_m₂.symm
        exact Finset.mem_filter.mpr ⟨hxX, h_lcm_eq x x₀ hm₁_eq hm₂_eq⟩
      exact (Finset.card_le_card h_sub).trans (hKX a₀ ha₀)
  have hY_slice_card : ∀ d < m₁, (Y.filter (fun y => y % m₁ = d)).card ≤ K := by
    intro d _
    let Y_d := Y.filter (fun y => y % m₁ = d)
    change Y_d.card ≤ K
    rcases Y_d.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
    · rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · rcases Finset.mem_filter.mp hy₀ with ⟨hy₀Y, hy₀_m₁⟩
      let b₀ := y₀ % L
      have hb₀ : b₀ < L := Nat.mod_lt y₀ hL_pos
      have h_sub : Y_d ⊆ Y.filter (fun y => y % L = b₀) := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyY, hy_m₁⟩
        have hm₁_eq : y % m₁ = y₀ % m₁ := hy_m₁.trans hy₀_m₁.symm
        have hm₂_eq : y % m₂ = y₀ % m₂ := (hY y hyY).trans (hY y₀ hy₀Y).symm
        exact Finset.mem_filter.mpr ⟨hyY, h_lcm_eq y y₀ hm₁_eq hm₂_eq⟩
      exact (Finset.card_le_card h_sub).trans (hKY b₀ hb₀)
  have h_step : ∀ c ∈ Finset.range m₂,
      (X_slice c).card * Y.card ≤ 2 * K * ((X_slice c + Y).card + (X_slice c * Y).card) := by
    intro c hc
    have hc_lt : c < m₂ := Finset.mem_range.mp hc
    have hXc_mod : ∀ x ∈ X_slice c, x % m₁ = r₁ % m₁ :=
      fun x hx => hX x (Finset.mem_filter.mp hx).1
    have h_prod_K : ∀ d < m₁, (Y.filter (fun y => y % m₁ = d)).card * (X_slice c).card ≤ 2 * K * K := by
      intro d hd
      calc
        (Y.filter (fun y => y % m₁ = d)).card * (X_slice c).card
          ≤ K * K := Nat.mul_le_mul (hY_slice_card d hd) (hX_slice_card c hc_lt)
        _ ≤ 2 * K * K := by nlinarith
    have h_symm := card_mul_le_card_add_add_card_mul_of_mod_eq_right
      Y (X_slice c) m₁ r₁ K hm₁ hcop₁ hXc_mod h_prod_K
    rw [mul_comm Y.card (X_slice c).card, add_comm Y (X_slice c), mul_comm Y (X_slice c)] at h_symm
    exact h_symm
  have h_sum := Finset.sum_le_sum h_step
  rw [← Finset.sum_mul, sum_card_filter_mod_eq X m₂ hm₂, ← Finset.mul_sum,
    Finset.sum_add_distrib] at h_sum
  have h_add := sum_card_add_ge_of_mod_eq_right X Y m₂ r₂ hY
  have h_mul := sum_card_mul_ge_of_mod_eq_right X Y m₂ r₂ hcop₂ hY
  exact h_sum.trans (Nat.mul_le_mul_left (2 * K) (Nat.add_le_add h_add h_mul))

/-- Master Sum-Product Common-Invariant Foliation Theorem: for any type `α` with `[DecidableEq α]`,
any finite set of pairs `P : Finset (ℕ × ℕ)`, and any functions `f g : ℕ → α` that agree on the
sum and product of every pair in `P` (`∀ p ∈ P, f (p.1 + p.2) = g (p.1 * p.2)`), the fibers
`P_c = {p ∈ P : f (p.1 + p.2) = c}` have pairwise disjoint sumsets AND pairwise disjoint product sets.
Consequently:
1. If every fiber `P_c` has cardinality `≤ 2 * K * K`, then
   `P.card ≤ 2 * K * ((P.image (+)).card + (P.image (*)).card)`.
2. If every fiber `P_c` has at most `L` distinct sums, then `P.card ≤ 2 * L * (P.image (*)).card`.
3. If every fiber `P_c` has at most `L` distinct products, then `P.card ≤ 2 * L * (P.image (+)).card`. -/
theorem card_le_card_add_add_card_mul_mul_two_of_sum_mul_invariant
    {α : Type*} [DecidableEq α] (P : Finset (ℕ × ℕ)) (f g : ℕ → α) (K : ℕ)
    (hfg : ∀ p ∈ P, f (p.1 + p.2) = g (p.1 * p.2))
    (hK : ∀ c, (P.filter (fun p => f (p.1 + p.2) = c)).card ≤ 2 * K * K) :
    P.card ≤ 2 * K *
      ((P.image (fun p => p.1 + p.2)).card + (P.image (fun p => p.1 * p.2)).card) := by
  let I := P.image (fun p => f (p.1 + p.2))
  let P_fib : α → Finset (ℕ × ℕ) := fun c => P.filter (fun p => f (p.1 + p.2) = c)
  let S_fib : α → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : α → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ I, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (I : Set α) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : I.biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, I, P_fib, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨f (p.1 + p.2), ⟨p, hp, rfl⟩, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_S_disj : Set.PairwiseDisjoint (I : Set α) S_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    have hc₁ : f (p₁.1 + p₁.2) = c₁ := (Finset.mem_filter.mp hp₁).2
    have hc₂ : f (p₂.1 + p₂.2) = c₂ := (Finset.mem_filter.mp hp₂).2
    rw [← hc₁, ← hc₂, heq]
  have h_S_sum : ∑ c ∈ I, (S_fib c).card ≤ (P.image (fun p => p.1 + p.2)).card := by
    rw [← Finset.card_biUnion h_S_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_M_disj : Set.PairwiseDisjoint (I : Set α) M_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hc₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hc₂⟩
    rw [← hc₁, hfg p₁ hp₁P, ← hc₂, hfg p₂ hp₂P, heq]
  have h_M_sum : ∑ c ∈ I, (M_fib c).card ≤ (P.image (fun p => p.1 * p.2)).card := by
    rw [← Finset.card_biUnion h_M_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_step : ∀ c ∈ I, (P_fib c).card ≤ 2 * K * ((S_fib c).card + (M_fib c).card) := by
    intro c _
    exact card_le_card_add_add_card_mul_mul_two_of_le_sq (P_fib c) K (hK c)
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum, Finset.sum_add_distrib] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left (2 * K) (Nat.add_le_add h_S_sum h_M_sum))

/-- Linear-in-`L` Multiplicative Master Invariant Theorem: if `∀ p ∈ P, f (p.1 + p.2) = g (p.1 * p.2)`
and every fiber `P_c = {p ∈ P : f (p.1 + p.2) = c}` has at most `L` distinct sums in `P_c.image (+)`,
then `P.card ≤ 2 * L * (P.image (*)).card`. -/
theorem card_le_card_mul_mul_max_add_of_sum_mul_invariant
    {α : Type*} [DecidableEq α] (P : Finset (ℕ × ℕ)) (f g : ℕ → α) (L : ℕ)
    (hfg : ∀ p ∈ P, f (p.1 + p.2) = g (p.1 * p.2))
    (hL : ∀ c, ((P.filter (fun p => f (p.1 + p.2) = c)).image (fun p => p.1 + p.2)).card ≤ L) :
    P.card ≤ 2 * L * (P.image (fun p => p.1 * p.2)).card := by
  let I := P.image (fun p => f (p.1 + p.2))
  let P_fib : α → Finset (ℕ × ℕ) := fun c => P.filter (fun p => f (p.1 + p.2) = c)
  let S_fib : α → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : α → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ I, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (I : Set α) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : I.biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, I, P_fib, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨f (p.1 + p.2), ⟨p, hp, rfl⟩, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_M_disj : Set.PairwiseDisjoint (I : Set α) M_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁P, hc₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hp₂P, hc₂⟩
    rw [← hc₁, hfg p₁ hp₁P, ← hc₂, hfg p₂ hp₂P, heq]
  have h_M_sum : ∑ c ∈ I, (M_fib c).card ≤ (P.image (fun p => p.1 * p.2)).card := by
    rw [← Finset.card_biUnion h_M_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_step : ∀ c ∈ I, (P_fib c).card ≤ (2 * L) * (M_fib c).card := by
    intro c _
    have h1 : (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 :=
      card_le_card_add_mul_card_mul_mul_two (P_fib c)
    have h2 : (S_fib c).card ≤ L := hL c
    calc
      (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 := h1
      _ ≤ L * (M_fib c).card * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ h2)
      _ = (2 * L) * (M_fib c).card := by ring
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left (2 * L) h_M_sum)

/-- Linear-in-`L` Additive Master Invariant Theorem: if `∀ p ∈ P, f (p.1 + p.2) = g (p.1 * p.2)`
and every fiber `P_c = {p ∈ P : f (p.1 + p.2) = c}` has at most `L` distinct products in `P_c.image (*)`,
then `P.card ≤ 2 * L * (P.image (+)).card`. -/
theorem card_le_card_add_mul_max_mul_of_sum_mul_invariant
    {α : Type*} [DecidableEq α] (P : Finset (ℕ × ℕ)) (f g : ℕ → α) (L : ℕ)
    (_hfg : ∀ p ∈ P, f (p.1 + p.2) = g (p.1 * p.2))
    (hL : ∀ c, ((P.filter (fun p => f (p.1 + p.2) = c)).image (fun p => p.1 * p.2)).card ≤ L) :
    P.card ≤ 2 * L * (P.image (fun p => p.1 + p.2)).card := by
  let I := P.image (fun p => f (p.1 + p.2))
  let P_fib : α → Finset (ℕ × ℕ) := fun c => P.filter (fun p => f (p.1 + p.2) = c)
  let S_fib : α → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 + p.2)
  let M_fib : α → Finset ℕ := fun c => (P_fib c).image (fun p => p.1 * p.2)
  have h_part : ∑ c ∈ I, (P_fib c).card = P.card := by
    have h_disj : Set.PairwiseDisjoint (I : Set α) P_fib := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : I.biUnion P_fib = P := by
      ext p
      simp only [Finset.mem_biUnion, I, P_fib, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hp, _⟩ => hp, fun hp => ⟨f (p.1 + p.2), ⟨p, hp, rfl⟩, hp, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have h_S_disj : Set.PairwiseDisjoint (I : Set α) S_fib := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases Finset.mem_image.mp hz₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨p₂, hp₂, heq⟩
    have hc₁ : f (p₁.1 + p₁.2) = c₁ := (Finset.mem_filter.mp hp₁).2
    have hc₂ : f (p₂.1 + p₂.2) = c₂ := (Finset.mem_filter.mp hp₂).2
    rw [← hc₁, ← hc₂, heq]
  have h_S_sum : ∑ c ∈ I, (S_fib c).card ≤ (P.image (fun p => p.1 + p.2)).card := by
    rw [← Finset.card_biUnion h_S_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _) hzc
  have h_step : ∀ c ∈ I, (P_fib c).card ≤ (2 * L) * (S_fib c).card := by
    intro c _
    have h1 : (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 :=
      card_le_card_add_mul_card_mul_mul_two (P_fib c)
    have h2 : (M_fib c).card ≤ L := hL c
    calc
      (P_fib c).card ≤ (S_fib c).card * (M_fib c).card * 2 := h1
      _ ≤ (S_fib c).card * L * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left _ h2)
      _ = (2 * L) * (S_fib c).card := by ring
  have h_sum := Finset.sum_le_sum h_step
  rw [h_part, ← Finset.mul_sum] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left (2 * L) h_S_sum)

/-- Polymorphic Cauchy-Schwarz Diagonal Bound: for any type `α` with `[DecidableEq α]`,
any `B : Finset ℕ`, and any map `σ : ℕ → α`,
`B.card * B.card ≤ (B.image σ).card * ((B ×ˢ B).filter (fun p => σ p.1 = σ p.2)).card`. -/
theorem card_sq_le_card_image_mul_card_filter_eq
    {α : Type*} [DecidableEq α] (B : Finset ℕ) (σ : ℕ → α) :
    B.card * B.card ≤
      (B.image σ).card * ((B ×ˢ B).filter (fun p => σ p.1 = σ p.2)).card := by
  let I := B.image σ
  let B_fib : α → Finset ℕ := fun r => B.filter (fun x => σ x = r)
  let P_diag := (B ×ˢ B).filter (fun p => σ p.1 = σ p.2)
  let P_fib : α → Finset (ℕ × ℕ) := fun r => P_diag.filter (fun p => σ p.1 = r)
  have hB_part : ∑ r ∈ I, (B_fib r).card = B.card := by
    have h_disj : Set.PairwiseDisjoint (I : Set α) B_fib := by
      intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      exact (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2
    have h_union : I.biUnion B_fib = B := by
      ext x
      simp only [Finset.mem_biUnion, I, B_fib, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨σ x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have hP_part : ∑ r ∈ I, ((B_fib r).card * (B_fib r).card) = P_diag.card := by
    have h_disj : Set.PairwiseDisjoint (I : Set α) P_fib := by
      intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : I.biUnion P_fib = P_diag := by
      ext p
      simp only [Finset.mem_biUnion, I, P_fib, P_diag, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product]
      refine ⟨fun ⟨_, _, hp, _⟩ => hp, fun ⟨⟨hx, hy⟩, hmod⟩ => ?_⟩
      exact ⟨σ p.1, ⟨p.1, hx, rfl⟩, ⟨⟨hx, hy⟩, hmod⟩, rfl⟩
    have h_fib_eq : ∀ r ∈ I, (P_fib r).card = (B_fib r).card * (B_fib r).card := by
      intro r _
      rw [← Finset.card_product]
      congr 1
      ext p
      simp only [P_fib, P_diag, B_fib, Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨⟨⟨hx, hy⟩, hmod⟩, hr₁⟩ => ⟨⟨hx, hr₁⟩, ⟨hy, hmod.symm.trans hr₁⟩⟩,
        fun ⟨⟨hx, hr₁⟩, ⟨hy, hr₂⟩⟩ => ⟨⟨⟨hx, hy⟩, hr₁.trans hr₂.symm⟩, hr₁⟩⟩
    rw [← Finset.sum_congr rfl h_fib_eq, ← Finset.card_biUnion h_disj, h_union]
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun r => ((B_fib r).card : ℝ))
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, sq] at h_cs
  have h_cs_nat : (∑ r ∈ I, (B_fib r).card) * (∑ r ∈ I, (B_fib r).card) ≤
      I.card * (∑ r ∈ I, (B_fib r).card * (B_fib r).card) := by
    exact_mod_cast h_cs
  rw [hB_part, hP_part] at h_cs_nat
  exact h_cs_nat

/-- Master Diagonal Sum-Product Invariant Theorem: for any `B : Finset ℕ`, `σ : ℕ → α`, and `f g : ℕ → β`,
if `∀ p ∈ B ×ˢ B, σ p.1 = σ p.2 → f (p.1 + p.2) = g (p.1 * p.2)` and every `c`-fiber on the `σ`-diagonal
has cardinality `≤ 2 * K * K`, then `B.card^2 ≤ (B.image σ).card * (2 * K * ((B + B).card + (B * B).card))`. -/
theorem card_sq_le_card_image_mul_card_add_add_card_mul_of_sum_mul_invariant
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset ℕ) (σ : ℕ → α) (f g : ℕ → β) (K : ℕ)
    (hfg : ∀ p ∈ (B ×ˢ B).filter (fun p => σ p.1 = σ p.2), f (p.1 + p.2) = g (p.1 * p.2))
    (hK : ∀ c, (((B ×ˢ B).filter (fun p => σ p.1 = σ p.2)).filter
      (fun p => f (p.1 + p.2) = c)).card ≤ 2 * K * K) :
    B.card * B.card ≤
      (B.image σ).card * (2 * K * ((B + B).card + (B * B).card)) := by
  let P := (B ×ˢ B).filter (fun p => σ p.1 = σ p.2)
  have hP := card_le_card_add_add_card_mul_mul_two_of_sum_mul_invariant P f g K hfg hK
  have h_add : (P.image (fun p => p.1 + p.2)).card ≤ (B + B).card := by
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact Finset.add_mem_add hx hy
  have h_mul : (P.image (fun p => p.1 * p.2)).card ≤ (B * B).card := by
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  have h_sq := card_sq_le_card_image_mul_card_filter_eq B σ
  calc
    B.card * B.card ≤ (B.image σ).card * P.card := h_sq
    _ ≤ (B.image σ).card * (2 * K * ((P.image (fun p => p.1 + p.2)).card +
          (P.image (fun p => p.1 * p.2)).card)) := Nat.mul_le_mul_left _ hP
    _ ≤ (B.image σ).card * (2 * K * ((B + B).card + (B * B).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add h_add h_mul))

/-- Master Diagonal Multiplicative Invariant Theorem: if `∀ p ∈ P_σ, f (p.1 + p.2) = g (p.1 * p.2)`
and every `c`-fiber on `P_σ` has at most `L` distinct sums, then
`B.card^2 ≤ (B.image σ).card * (2 * L * (B * B).card)`. -/
theorem card_sq_le_card_image_mul_card_mul_of_sum_mul_invariant
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset ℕ) (σ : ℕ → α) (f g : ℕ → β) (L : ℕ)
    (hfg : ∀ p ∈ (B ×ˢ B).filter (fun p => σ p.1 = σ p.2), f (p.1 + p.2) = g (p.1 * p.2))
    (hL : ∀ c, ((((B ×ˢ B).filter (fun p => σ p.1 = σ p.2)).filter
      (fun p => f (p.1 + p.2) = c)).image (fun p => p.1 + p.2)).card ≤ L) :
    B.card * B.card ≤ (B.image σ).card * (2 * L * (B * B).card) := by
  let P := (B ×ˢ B).filter (fun p => σ p.1 = σ p.2)
  have hP := card_le_card_mul_mul_max_add_of_sum_mul_invariant P f g L hfg hL
  have h_mul : (P.image (fun p => p.1 * p.2)).card ≤ (B * B).card := by
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  have h_sq := card_sq_le_card_image_mul_card_filter_eq B σ
  calc
    B.card * B.card ≤ (B.image σ).card * P.card := h_sq
    _ ≤ (B.image σ).card * (2 * L * (P.image (fun p => p.1 * p.2)).card) :=
      Nat.mul_le_mul_left _ hP
    _ ≤ (B.image σ).card * (2 * L * (B * B).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_mul)

/-- Master Diagonal Additive Invariant Theorem: if `∀ p ∈ P_σ, f (p.1 + p.2) = g (p.1 * p.2)`
and every `c`-fiber on `P_σ` has at most `L` distinct products, then
`B.card^2 ≤ (B.image σ).card * (2 * L * (B + B).card)`. -/
theorem card_sq_le_card_image_mul_card_add_of_sum_mul_invariant
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset ℕ) (σ : ℕ → α) (f g : ℕ → β) (L : ℕ)
    (hfg : ∀ p ∈ (B ×ˢ B).filter (fun p => σ p.1 = σ p.2), f (p.1 + p.2) = g (p.1 * p.2))
    (hL : ∀ c, ((((B ×ˢ B).filter (fun p => σ p.1 = σ p.2)).filter
      (fun p => f (p.1 + p.2) = c)).image (fun p => p.1 * p.2)).card ≤ L) :
    B.card * B.card ≤ (B.image σ).card * (2 * L * (B + B).card) := by
  let P := (B ×ˢ B).filter (fun p => σ p.1 = σ p.2)
  have hP := card_le_card_add_mul_max_mul_of_sum_mul_invariant P f g L hfg hL
  have h_add : (P.image (fun p => p.1 + p.2)).card ≤ (B + B).card := by
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact Finset.add_mem_add hx hy
  have h_sq := card_sq_le_card_image_mul_card_filter_eq B σ
  calc
    B.card * B.card ≤ (B.image σ).card * P.card := h_sq
    _ ≤ (B.image σ).card * (2 * L * (P.image (fun p => p.1 + p.2)).card) :=
      Nat.mul_le_mul_left _ hP
    _ ≤ (B.image σ).card * (2 * L * (B + B).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_add)

/-- Cauchy-Schwarz Residue-Diagonal Bound: for any `B : Finset ℕ` and any modulus `M : ℕ`,
`B.card * B.card ≤ (B.image (fun x => x % M)).card * ((B ×ˢ B).filter (fun p => p.1 % M = p.2 % M)).card`. -/
theorem card_sq_le_card_image_mod_mul_card_filter_mod_eq (B : Finset ℕ) (M : ℕ) :
    B.card * B.card ≤
      (B.image (fun x => x % M)).card *
        ((B ×ˢ B).filter (fun p => p.1 % M = p.2 % M)).card := by
  let I := B.image (fun x => x % M)
  let B_fib : ℕ → Finset ℕ := fun r => B.filter (fun x => x % M = r)
  let P_diag := (B ×ˢ B).filter (fun p => p.1 % M = p.2 % M)
  let P_fib : ℕ → Finset (ℕ × ℕ) := fun r => P_diag.filter (fun p => p.1 % M = r)
  have hB_part : ∑ r ∈ I, (B_fib r).card = B.card := by
    have h_disj : Set.PairwiseDisjoint (I : Set ℕ) B_fib := by
      intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      exact (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2
    have h_union : I.biUnion B_fib = B := by
      ext x
      simp only [Finset.mem_biUnion, I, B_fib, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨x % M, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
    rw [← Finset.card_biUnion h_disj, h_union]
  have hP_part : ∑ r ∈ I, ((B_fib r).card * (B_fib r).card) = P_diag.card := by
    have h_disj : Set.PairwiseDisjoint (I : Set ℕ) P_fib := by
      intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
      exact (Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2
    have h_union : I.biUnion P_fib = P_diag := by
      ext p
      simp only [Finset.mem_biUnion, I, P_fib, P_diag, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product]
      refine ⟨fun ⟨_, _, hp, _⟩ => hp, fun ⟨⟨hx, hy⟩, hmod⟩ => ?_⟩
      exact ⟨p.1 % M, ⟨p.1, hx, rfl⟩, ⟨⟨hx, hy⟩, hmod⟩, rfl⟩
    have h_fib_eq : ∀ r ∈ I, (P_fib r).card = (B_fib r).card * (B_fib r).card := by
      intro r _
      rw [← Finset.card_product]
      congr 1
      ext p
      simp only [P_fib, P_diag, B_fib, Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨⟨⟨hx, hy⟩, hmod⟩, hr₁⟩ => ⟨⟨hx, hr₁⟩, ⟨hy, hmod.symm.trans hr₁⟩⟩,
        fun ⟨⟨hx, hr₁⟩, ⟨hy, hr₂⟩⟩ => ⟨⟨⟨hx, hy⟩, hr₁.trans hr₂.symm⟩, hr₁⟩⟩
    rw [← Finset.sum_congr rfl h_fib_eq, ← Finset.card_biUnion h_disj, h_union]
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun r => ((B_fib r).card : ℝ))
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, sq] at h_cs
  have h_cs_nat : (∑ r ∈ I, (B_fib r).card) * (∑ r ∈ I, (B_fib r).card) ≤
      I.card * (∑ r ∈ I, (B_fib r).card * (B_fib r).card) := by
    exact_mod_cast h_cs
  rw [hB_part, hP_part] at h_cs_nat
  exact h_cs_nat

/-- Universal Residue-Diagonal Sum-Product Modulus Inequality: for any `B : Finset ℕ`, `0 < M`, and `K : ℕ`,
if every `M^2`-fiber of `P_{≡M} = {(x, y) ∈ B ×ˢ B : x % M = y % M}` has size `≤ 2 * K * K`, then
`B.card^2 ≤ (B.image (· % M)).card * (2 * K * ((B + B).card + (B * B).card))`. -/
theorem card_sq_le_card_image_mod_mul_card_add_add_card_mul_of_mod_eq
    (B : Finset ℕ) (M K : ℕ) (hM : 0 < M)
    (hK : ∀ c < M * M,
      (((B ×ˢ B).filter (fun p => p.1 % M = p.2 % M)).filter
        (fun p => (4 * (p.1 * p.2)) % (M * M) = c)).card ≤ 2 * K * K) :
    B.card * B.card ≤
      (B.image (fun x => x % M)).card * (2 * K * ((B + B).card + (B * B).card)) := by
  let P := (B ×ˢ B).filter (fun p => p.1 % M = p.2 % M)
  have hP_mod : ∀ p ∈ P, p.1 % M = p.2 % M := fun _ hp => (Finset.mem_filter.mp hp).2
  have hP_bound := card_le_card_add_add_card_mul_mul_two_of_mod_eq_universal P M K hM hP_mod hK
  have h_add : (P.image (fun p => p.1 + p.2)).card ≤ (B + B).card := by
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact Finset.add_mem_add hx hy
  have h_mul : (P.image (fun p => p.1 * p.2)).card ≤ (B * B).card := by
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  have h_sq := card_sq_le_card_image_mod_mul_card_filter_mod_eq B M
  calc
    B.card * B.card ≤ (B.image (fun x => x % M)).card * P.card := h_sq
    _ ≤ (B.image (fun x => x % M)).card * (2 * K * ((P.image (fun p => p.1 + p.2)).card +
          (P.image (fun p => p.1 * p.2)).card)) := Nat.mul_le_mul_left _ hP_bound
    _ ≤ (B.image (fun x => x % M)).card * (2 * K * ((B + B).card + (B * B).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add h_add h_mul))

/-- Universal Residue-Diagonal Multiplicative Span Inequality: for any `B : Finset ℕ`, `0 < M`, and `L : ℕ`,
if every `M^2`-fiber of `P_{≡M} = {(x, y) ∈ B ×ˢ B : x % M = y % M}` has at most `L` distinct sums,
then `B.card^2 ≤ (B.image (· % M)).card * (2 * L * (B * B).card)`. -/
theorem card_sq_le_card_image_mod_mul_card_mul_of_mod_eq
    (B : Finset ℕ) (M L : ℕ) (hM : 0 < M)
    (hL : ∀ c < M * M,
      ((((B ×ˢ B).filter (fun p => p.1 % M = p.2 % M)).filter
        (fun p => (4 * (p.1 * p.2) + 0) % (M * M) = c)).image
          (fun p => p.1 + p.2)).card ≤ L) :
    B.card * B.card ≤ (B.image (fun x => x % M)).card * (2 * L * (B * B).card) := by
  let P := (B ×ˢ B).filter (fun p => p.1 % M = p.2 % M)
  have hM2 : 0 < M * M := Nat.mul_pos hM hM
  have h_diff : ∀ p ∈ P, ((p.1 - p.2 + (p.2 - p.1)) * (p.1 - p.2 + (p.2 - p.1))) % (M * M) = 0 % (M * M) := by
    intro p hp
    have hmod : p.1 % M = p.2 % M := (Finset.mem_filter.mp hp).2
    have hdvd : M ∣ (p.1 - p.2 + (p.2 - p.1)) := by
      rcases le_total p.1 p.2 with hle | hle
      · rw [Nat.sub_eq_zero_of_le hle, zero_add]
        exact (Nat.modEq_iff_dvd' hle).mp hmod
      · rw [Nat.sub_eq_zero_of_le hle, add_zero]
        exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
    rcases hdvd with ⟨k, hk⟩
    rw [hk, Nat.zero_mod]
    have : M * k * (M * k) = M * M * (k * k) := by ring
    rw [this, Nat.mul_mod_right]
  have hP_bound := card_le_card_mul_mul_max_add_of_diff_sq_mod_eq P (M * M) 0 L hM2 h_diff hL
  have h_mul : (P.image (fun p => p.1 * p.2)).card ≤ (B * B).card := by
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  have h_sq := card_sq_le_card_image_mod_mul_card_filter_mod_eq B M
  calc
    B.card * B.card ≤ (B.image (fun x => x % M)).card * P.card := h_sq
    _ ≤ (B.image (fun x => x % M)).card * (2 * L * (P.image (fun p => p.1 * p.2)).card) :=
      Nat.mul_le_mul_left _ hP_bound
    _ ≤ (B.image (fun x => x % M)).card * (2 * L * (B * B).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_mul)

/-- Universal Residue-Diagonal Additive Span Inequality: for any `B : Finset ℕ`, `0 < M`, and `L : ℕ`,
if every `M^2`-fiber of `P_{≡M} = {(x, y) ∈ B ×ˢ B : x % M = y % M}` has at most `L` distinct products,
then `B.card^2 ≤ (B.image (· % M)).card * (2 * L * (B + B).card)`. -/
theorem card_sq_le_card_image_mod_mul_card_add_of_mod_eq
    (B : Finset ℕ) (M L : ℕ) (hM : 0 < M)
    (hL : ∀ c < M * M,
      ((((B ×ˢ B).filter (fun p => p.1 % M = p.2 % M)).filter
        (fun p => (4 * (p.1 * p.2) + 0) % (M * M) = c)).image
          (fun p => p.1 * p.2)).card ≤ L) :
    B.card * B.card ≤ (B.image (fun x => x % M)).card * (2 * L * (B + B).card) := by
  let P := (B ×ˢ B).filter (fun p => p.1 % M = p.2 % M)
  have hM2 : 0 < M * M := Nat.mul_pos hM hM
  have h_diff : ∀ p ∈ P, ((p.1 - p.2 + (p.2 - p.1)) * (p.1 - p.2 + (p.2 - p.1))) % (M * M) = 0 % (M * M) := by
    intro p hp
    have hmod : p.1 % M = p.2 % M := (Finset.mem_filter.mp hp).2
    have hdvd : M ∣ (p.1 - p.2 + (p.2 - p.1)) := by
      rcases le_total p.1 p.2 with hle | hle
      · rw [Nat.sub_eq_zero_of_le hle, zero_add]
        exact (Nat.modEq_iff_dvd' hle).mp hmod
      · rw [Nat.sub_eq_zero_of_le hle, add_zero]
        exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
    rcases hdvd with ⟨k, hk⟩
    rw [hk, Nat.zero_mod]
    have : M * k * (M * k) = M * M * (k * k) := by ring
    rw [this, Nat.mul_mod_right]
  have hP_bound := card_le_card_add_mul_max_mul_of_diff_sq_mod_eq P (M * M) 0 L hM2 h_diff hL
  have h_add : (P.image (fun p => p.1 + p.2)).card ≤ (B + B).card := by
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hx, hy⟩
    exact Finset.add_mem_add hx hy
  have h_sq := card_sq_le_card_image_mod_mul_card_filter_mod_eq B M
  calc
    B.card * B.card ≤ (B.image (fun x => x % M)).card * P.card := h_sq
    _ ≤ (B.image (fun x => x % M)).card * (2 * L * (P.image (fun p => p.1 + p.2)).card) :=
      Nat.mul_le_mul_left _ hP_bound
    _ ≤ (B.image (fun x => x % M)).card * (2 * L * (B + B).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_add)

/-- Global Hensel-Lift Multiplicative Sum-Product Bound: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), and exponent `1 ≤ k` (`M = p ^ k`), if `∀ x ∈ B, ¬(p ∣ x)` and
`∀ x ∈ B, ∀ y ∈ B, x + y < M * M`, then across the ENTIRE set `B` (simultaneously across all
residue classes mod `M`), every `M^2`-fiber of `P_{≡M}` has at most 2 distinct sums (`s` and `M^2 - s`),
yielding `B.card * B.card ≤ (B.image (· % M)).card * (4 * (B * B).card)`. -/
theorem card_sq_le_four_mul_card_image_mod_mul_card_mul_of_prime_pow
    (B : Finset ℕ) (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB_ndvd : ∀ x ∈ B, ¬(p ∣ x))
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    B.card * B.card ≤ (B.image (fun x => x % (p ^ k))).card * (4 * (B * B).card) := by
  let M := p ^ k
  have hM : 0 < M := pow_pos hp.pos k
  have h2_cop : Nat.Coprime 2 p := by
    refine ((hp.coprime_iff_not_dvd).mpr fun h => hp2 ?_).symm
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
    have hge : 2 ≤ p := hp.two_le
    omega
  have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega : k ≠ 0)
  have hL : ∀ c < M * M,
      ((((B ×ˢ B).filter (fun q => q.1 % M = q.2 % M)).filter
        (fun q => (4 * (q.1 * q.2) + 0) % (M * M) = c)).image
          (fun q => q.1 + q.2)).card ≤ 2 := by
    intro c _
    let P_c := ((B ×ˢ B).filter (fun q => q.1 % M = q.2 % M)).filter
      (fun q => (4 * (q.1 * q.2) + 0) % (M * M) = c)
    let S_c := P_c.image (fun q => q.1 + q.2)
    change S_c.card ≤ 2
    rcases S_c.eq_empty_or_nonempty with h_emp | ⟨s₁, hs₁⟩
    · rw [h_emp, Finset.card_empty]
      omega
    · have h_sub : S_c ⊆ ({s₁, M * M - s₁} : Finset ℕ) := by
        intro s₂ hs₂
        rcases Finset.mem_image.mp hs₁ with ⟨q₁, hq₁, rfl⟩
        rcases Finset.mem_image.mp hs₂ with ⟨q₂, hq₂, rfl⟩
        rcases Finset.mem_filter.mp hq₁ with ⟨hq₁_diag, hq₁_c⟩
        rcases Finset.mem_filter.mp hq₂ with ⟨hq₂_diag, hq₂_c⟩
        rcases Finset.mem_filter.mp hq₁_diag with ⟨hq₁_B, hq₁_mod⟩
        rcases Finset.mem_filter.mp hq₂_diag with ⟨hq₂_B, hq₂_mod⟩
        rcases Finset.mem_product.mp hq₁_B with ⟨hx₁, hy₁⟩
        rcases Finset.mem_product.mp hq₂_B with ⟨hx₂, hy₂⟩
        let s₁ := q₁.1 + q₁.2
        let s₂ := q₂.1 + q₂.2
        have hs₁_lt : s₁ < M * M := hB_lt q₁.1 hx₁ q₁.2 hy₁
        have hs₂_lt : s₂ < M * M := hB_lt q₂.1 hx₂ q₂.2 hy₂
        have h_sq_mod : ∀ q : ℕ × ℕ, q.1 % M = q.2 % M →
            ((q.1 + q.2) * (q.1 + q.2)) % (M * M) = (4 * (q.1 * q.2) + 0) % (M * M) := by
          intro q hmod
          have hdvd : M ∣ (q.1 - q.2 + (q.2 - q.1)) := by
            rcases le_total q.1 q.2 with hle | hle
            · rw [Nat.sub_eq_zero_of_le hle, zero_add]
              exact (Nat.modEq_iff_dvd' hle).mp hmod
            · rw [Nat.sub_eq_zero_of_le hle, add_zero]
              exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
          rcases hdvd with ⟨m, hm⟩
          have h_id := sq_add_eq_four_mul_add_sq_symm_sub q.1 q.2
          rw [hm] at h_id
          have h_id2 : (q.1 + q.2) * (q.1 + q.2) = 4 * (q.1 * q.2) + (M * M) * (m * m) := by
             linear_combination h_id
          rw [h_id2, Nat.add_mul_mod_self_left, Nat.add_zero]
        have hs_eq_mod : (s₁ * s₁) % (M * M) = (s₂ * s₂) % (M * M) := by
          rw [h_sq_mod q₁ hq₁_mod, h_sq_mod q₂ hq₂_mod, hq₁_c, hq₂_c]
        have hp_not_dvd_s₁ : ¬(p ∣ s₁) := by
          intro hp_s₁
          have hp_mod : q₁.1 % p = q₁.2 % p := by
            have h1 := Nat.mod_mod_of_dvd q₁.1 hp_dvd_M
            have h2 := Nat.mod_mod_of_dvd q₁.2 hp_dvd_M
            rw [← h1, ← h2, hq₁_mod]
          have hp_s₁_mod : (q₁.1 + q₁.2) % p = 0 := Nat.mod_eq_zero_of_dvd hp_s₁
          rw [Nat.add_mod, hp_mod, ← two_mul, Nat.mul_mod_mod] at hp_s₁_mod
          have hp_2x : p ∣ 2 * q₁.2 := Nat.dvd_of_mod_eq_zero hp_s₁_mod
          exact hB_ndvd q₁.2 hy₁ (h2_cop.symm.dvd_of_dvd_mul_left hp_2x)
        have h_dvd_prod : M * M ∣ (s₁ - s₂ + (s₂ - s₁)) * (s₁ + s₂) := by
          rcases le_total s₁ s₂ with hle | hle
          · rw [Nat.sub_eq_zero_of_le hle, zero_add]
            have h_prod : (s₂ - s₁) * (s₁ + s₂) = s₂ * s₂ - s₁ * s₁ := by
              zify [hle, Nat.mul_le_mul hle hle]
              ring
            rw [h_prod]
            exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hle hle)).mp hs_eq_mod
          · rw [Nat.sub_eq_zero_of_le hle, add_zero]
            have h_prod : (s₁ - s₂) * (s₁ + s₂) = s₁ * s₁ - s₂ * s₂ := by
              zify [hle, Nat.mul_le_mul hle hle]
              ring
            rw [h_prod]
            exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hle hle)).mp hs_eq_mod.symm
        have h_not_both : ¬(p ∣ (s₁ - s₂ + (s₂ - s₁))) ∨ ¬(p ∣ (s₁ + s₂)) := by
          refine not_and_or.mp fun ⟨hd₁, hd₂⟩ => ?_
          have hd_sum : p ∣ (s₁ + s₂) + (s₁ - s₂ + (s₂ - s₁)) := Nat.dvd_add hd₂ hd₁
          have hd_diff : p ∣ (s₁ + s₂) - (s₁ - s₂ + (s₂ - s₁)) := Nat.dvd_sub hd₂ hd₁
          rcases le_total s₁ s₂ with hle | hle
          · have h_eq : (s₁ + s₂) - (s₁ - s₂ + (s₂ - s₁)) = 2 * s₁ := by omega
            rw [h_eq] at hd_diff
            exact hp_not_dvd_s₁ (h2_cop.symm.dvd_of_dvd_mul_left hd_diff)
          · have h_eq : (s₁ + s₂) + (s₁ - s₂ + (s₂ - s₁)) = 2 * s₁ := by omega
            rw [h_eq] at hd_sum
            exact hp_not_dvd_s₁ (h2_cop.symm.dvd_of_dvd_mul_left hd_sum)
        have hM2_eq : M * M = p ^ (2 * k) := by
          dsimp [M]
          rw [← pow_add, two_mul]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h_not_both with hnd₁ | hnd₂
        · have hcop₁ : Nat.Coprime (s₁ - s₂ + (s₂ - s₁)) (M * M) := by
            rw [hM2_eq]
            exact (hp.coprime_iff_not_dvd.mpr hnd₁).symm.pow_right (2 * k)
          have hdvd₂ : M * M ∣ s₁ + s₂ := hcop₁.symm.dvd_of_dvd_mul_left h_dvd_prod
          rcases hdvd₂ with ⟨m, hm⟩
          have hm1 : m = 1 := by
            have h_pos : 0 < q₁.1 + q₁.2 := by
              by_contra h0
              have hq1_0 : q₁.1 = 0 := by omega
              rw [hq1_0] at hx₁
              exact hB_ndvd 0 hx₁ (dvd_zero p)
            have : 0 < s₁ + s₂ := by omega
            have : s₁ + s₂ < 2 * (M * M) := by omega
            nlinarith
          right
          rw [hm1, mul_one] at hm
          omega
        · have hcop₂ : Nat.Coprime (s₁ + s₂) (M * M) := by
            rw [hM2_eq]
            exact (hp.coprime_iff_not_dvd.mpr hnd₂).symm.pow_right (2 * k)
          have hdvd₁ : M * M ∣ (s₁ - s₂ + (s₂ - s₁)) := hcop₂.symm.dvd_of_dvd_mul_right h_dvd_prod
          have h_lt : s₁ - s₂ + (s₂ - s₁) < M * M := by omega
          have h_zero : s₁ - s₂ + (s₂ - s₁) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd₁ h_lt
          left
          omega
      exact le_trans (Finset.card_le_card h_sub) (Finset.card_le_two)
  have h_main := card_sq_le_card_image_mod_mul_card_mul_of_mod_eq B M 2 hM hL
  simpa using h_main

/-- Smooth-Valuation Hensel-Lift Multiplicative Bound: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), `m : ℕ`, and `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then
`B.card * B.card ≤ (B.image (fun x => Nat.gcd x (p ^ m))).card * (4 * (p ^ k) * (B * B).card)`. -/
theorem card_sq_le_card_gcd_pow_mul_four_mul_pow_mul_card_mul
    (B : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    B.card * B.card ≤
      (B.image (fun x => Nat.gcd x (p ^ m))).card * (4 * (p ^ k) * (B * B).card) := by
  let σ : ℕ → ℕ := fun x => Nat.gcd x (p ^ m)
  let G := B.image σ
  let F : ℕ → Finset ℕ := fun d => B.filter (fun x => σ x = d)
  have h_step : ∀ d ∈ G, (F d).card * (F d).card ≤ (4 * (p ^ k)) * (F d * F d).card := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨x₀, hx₀B, hxd⟩
    have hx₀_pos : 0 < x₀ := (hB x₀ hx₀B).1
    have hx₀_lt : x₀ < 2 ^ m := (hB x₀ hx₀B).2
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq] at hx₀_lt
      omega
    have hd_pos : 0 < d := by
      rw [← hxd]
      exact Nat.gcd_pos_of_pos_left (p ^ m) hx₀_pos
    let U := (F d).image (fun x => x / d)
    have hU_card : U.card = (F d).card := by
      refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ hdiv => ?_
      have hd₁ : d ∣ x₁ := by
        rw [← (Finset.mem_filter.mp hx₁).2]
        exact Nat.gcd_dvd_left x₁ (p ^ m)
      have hd₂ : d ∣ x₂ := by
        rw [← (Finset.mem_filter.mp hx₂).2]
        exact Nat.gcd_dvd_left x₂ (p ^ m)
      rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hdiv]
    have hU_mul_le : (U * U).card ≤ (F d * F d).card := by
      have h_inj : Set.InjOn (fun z => (d * d) * z) ((U * U : Finset ℕ) : Set ℕ) := by
        intro z₁ _ z₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd_pos hd_pos) heq
      rw [← Finset.card_image_of_injOn h_inj]
      refine Finset.card_le_card fun w hw => ?_
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rcases Finset.mem_mul.mp hz with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
      have hd₁ : d ∣ x₁ := by
        rw [← (Finset.mem_filter.mp hx₁).2]
        exact Nat.gcd_dvd_left x₁ (p ^ m)
      have hd₂ : d ∣ x₂ := by
        rw [← (Finset.mem_filter.mp hx₂).2]
        exact Nat.gcd_dvd_left x₂ (p ^ m)
      have h_prod : (d * d) * ((x₁ / d) * (x₂ / d)) = x₁ * x₂ := by
        calc
          (d * d) * ((x₁ / d) * (x₂ / d)) = (d * (x₁ / d)) * (d * (x₂ / d)) := by ring
          _ = x₁ * x₂ := by rw [Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂]
      rw [h_prod]
      exact Finset.mul_mem_mul hx₁ hx₂
    have hU_ndvd : ∀ u ∈ U, ¬(p ∣ u) := by
      intro u hu hp_u
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxB, hxd'⟩
      have hcop : Nat.Coprime (x / d) (p ^ m) := by
        rw [← hxd']
        exact coprime_div_gcd_pow_of_lt_two_pow (hB x hxB).1 (hB x hxB).2
      have hp_dvd_pm : p ∣ p ^ m := dvd_pow_self p (by omega : m ≠ 0)
      have hdvd1 := Nat.dvd_gcd hp_u hp_dvd_pm
      rw [hcop.gcd_eq_one] at hdvd1
      exact hp.not_dvd_one hdvd1
    have hU_lt : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ + u₂ < (p ^ k) * (p ^ k) := by
      intro u₁ hu₁ u₂ hu₂
      rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
      have hx₁B : x₁ ∈ B := (Finset.mem_filter.mp hx₁).1
      have hx₂B : x₂ ∈ B := (Finset.mem_filter.mp hx₂).1
      exact lt_of_le_of_lt (Nat.add_le_add (Nat.div_le_self x₁ d) (Nat.div_le_self x₂ d))
        (hB_lt x₁ hx₁B x₂ hx₂B)
    have h_hensel := card_sq_le_four_mul_card_image_mod_mul_card_mul_of_prime_pow
      U p k hp hp2 hk hU_ndvd hU_lt
    have h_mod_le : (U.image (fun u => u % (p ^ k))).card ≤ p ^ k := by
      have h_sub : U.image (fun u => u % (p ^ k)) ⊆ Finset.range (p ^ k) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨u, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt u (pow_pos hp.pos k))
      simpa using Finset.card_le_card h_sub
    rw [← hU_card]
    calc
      U.card * U.card ≤ (U.image (fun u => u % (p ^ k))).card * (4 * (U * U).card) := h_hensel
      _ ≤ (p ^ k) * (4 * (F d * F d).card) :=
        Nat.mul_le_mul h_mod_le (Nat.mul_le_mul_left 4 hU_mul_le)
      _ = (4 * (p ^ k)) * (F d * F d).card := by ring
  have hP_part : ((B ×ˢ B).filter (fun q => σ q.1 = σ q.2)).card = ∑ d ∈ G, (F d).card * (F d).card := by
    let P_diag := (B ×ˢ B).filter (fun q => σ q.1 = σ q.2)
    let P_fib : ℕ → Finset (ℕ × ℕ) := fun d => P_diag.filter (fun q => σ q.1 = d)
    have h_disj : Set.PairwiseDisjoint (G : Set ℕ) P_fib := by
      intro d₁ _ d₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => hne ?_
      exact (Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2
    have h_union : G.biUnion P_fib = P_diag := by
      ext q
      simp only [Finset.mem_biUnion, G, P_fib, P_diag, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product]
      refine ⟨fun ⟨_, _, hq, _⟩ => hq, fun ⟨⟨hx, hy⟩, hmod⟩ => ?_⟩
      exact ⟨σ q.1, ⟨q.1, hx, rfl⟩, ⟨⟨hx, hy⟩, hmod⟩, rfl⟩
    have h_fib_eq : ∀ d ∈ G, (P_fib d).card = (F d).card * (F d).card := by
      intro d _
      rw [← Finset.card_product]
      congr 1
      ext q
      simp only [P_fib, P_diag, F, Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨⟨⟨hx, hy⟩, hmod⟩, hd₁⟩ => ⟨⟨hx, hd₁⟩, ⟨hy, hmod.symm.trans hd₁⟩⟩,
        fun ⟨⟨hx, hd₁⟩, ⟨hy, hd₂⟩⟩ => ⟨⟨⟨hx, hy⟩, hd₁.trans hd₂.symm⟩, hd₁⟩⟩
    change P_diag.card = _
    rw [← h_union, Finset.card_biUnion h_disj, Finset.sum_congr rfl h_fib_eq]
  have h_sum := Finset.sum_le_sum h_step
  rw [← Finset.mul_sum, ← hP_part] at h_sum
  have h_mul_diag := sum_card_mul_ge_of_gcd_pow_diag B p m hB
  have h_cs := card_sq_le_card_image_mul_card_filter_eq B σ
  calc
    B.card * B.card ≤ G.card * ((B ×ˢ B).filter (fun q => σ q.1 = σ q.2)).card := h_cs
    _ ≤ G.card * ((4 * (p ^ k)) * ∑ d ∈ G, (F d * F d).card) := Nat.mul_le_mul_left _ h_sum
    _ ≤ G.card * ((4 * (p ^ k)) * (B * B).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_mul_diag)
    _ = G.card * (4 * (p ^ k) * (B * B).card) := by ring

/-- Valuation-Count Cancellation Quartic Sum-Product Theorem: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), `m : ℕ`, and `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then multiplying
`card_sq_le_card_gcd_pow_mul_four_mul_pow_mul_card_mul` and
`card_gcd_pow_mul_card_sq_le_card_add_mul_card_mul` cancels `(B.image (·.gcd (p^m))).card` completely:
`(B.card * B.card) * (B.card * B.card) ≤ 4 * (p ^ k) * (B * B).card * (B * B).card * (B.card + 2 * (B + B).card)`. -/
theorem card_pow_four_le_four_mul_pow_mul_card_mul_sq_mul_card_add
    (B : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    (B.card * B.card) * (B.card * B.card) ≤
      4 * (p ^ k) * (B * B).card * (B * B).card * (B.card + 2 * (B + B).card) := by
  have h1 := card_sq_le_card_gcd_pow_mul_four_mul_pow_mul_card_mul B p m k hp hp2 hk hB hB_lt
  have h2 := card_gcd_pow_mul_card_sq_le_card_add_mul_card_mul B p m hp hB
  let S := (B.image (fun x => Nat.gcd x (p ^ m))).card
  change B.card * B.card ≤ S * (4 * (p ^ k) * (B * B).card) at h1
  change S * (B.card * B.card) ≤ (B * B).card * (B.card + 2 * (B + B).card) at h2
  calc
    (B.card * B.card) * (B.card * B.card)
      ≤ (S * (4 * (p ^ k) * (B * B).card)) * (B.card * B.card) := Nat.mul_le_mul_right _ h1
    _ = (4 * (p ^ k) * (B * B).card) * (S * (B.card * B.card)) := by ring
    _ ≤ (4 * (p ^ k) * (B * B).card) * ((B * B).card * (B.card + 2 * (B + B).card)) :=
      Nat.mul_le_mul_left _ h2
    _ = 4 * (p ^ k) * (B * B).card * (B * B).card * (B.card + 2 * (B + B).card) := by ring

/-- Scale-Free Hensel-Ultrametric Cancellation Theorem: for any `X, Y : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), and `1 ≤ k`, if `∀ x ∈ X, ¬(p ∣ x)`, `∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ + x₂ < (p ^ k) * (p ^ k)`,
and `∀ y ∈ Y, p ^ k ∣ y`, then multiplying
`X.card^2 ≤ (X.image (· % p^k)).card * (4 * (X * X).card)` and
`Y.card * (X.image (· % p^k)).card ≤ (X + Y).card`
cancels `(X.image (· % p^k)).card` AND `p ^ k` completely, yielding with pure constant 4:
`X.card * X.card * Y.card ≤ 4 * (X + Y).card * (X * X).card`. -/
theorem card_sq_mul_card_le_four_mul_card_add_mul_card_mul_of_prime_pow
    (X Y : Finset ℕ) (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hX_ndvd : ∀ x ∈ X, ¬(p ∣ x))
    (hX_lt : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ + x₂ < (p ^ k) * (p ^ k))
    (hY_dvd : ∀ y ∈ Y, p ^ k ∣ y) :
    X.card * X.card * Y.card ≤ 4 * (X + Y).card * (X * X).card := by
  have h1 := card_sq_le_four_mul_card_image_mod_mul_card_mul_of_prime_pow
    X p k hp hp2 hk hX_ndvd hX_lt
  have hY_mod : ∀ y ∈ Y, y % (p ^ k) = 0 % (p ^ k) := by
    intro y hy
    rw [Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd (hY_dvd y hy)
  have h2 := card_mul_card_image_mod_le_card_add Y X (p ^ k) 0 (pow_pos hp.pos k) hY_mod
  rw [add_comm Y X] at h2
  let R := (X.image (fun x => x % (p ^ k))).card
  change X.card * X.card ≤ R * (4 * (X * X).card) at h1
  change Y.card * R ≤ (X + Y).card at h2
  calc
    X.card * X.card * Y.card ≤ (R * (4 * (X * X).card)) * Y.card := Nat.mul_le_mul_right _ h1
    _ = 4 * (Y.card * R) * (X * X).card := by ring
    _ ≤ 4 * (X + Y).card * (X * X).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2)

/-- Universal Asymmetric Residue-Count Cancellation (Additive): for any `X, Y : Finset ℕ` and
`M r : ℕ` with `0 < M` and `∀ y ∈ Y, y % M = r % M`, multiplying
`X.card^2 ≤ (X.image (· % M)).card * P_{≡M}(X).card` and `Y.card * (X.image (· % M)).card ≤ (X + Y).card`
cancels `(X.image (· % M)).card` completely:
`X.card * X.card * Y.card ≤ (X + Y).card * ((X ×ˢ X).filter (fun p => p.1 % M = p.2 % M)).card`. -/
theorem card_sq_mul_card_le_card_add_mul_card_filter_mod_eq
    (X Y : Finset ℕ) (M r : ℕ) (hM : 0 < M) (hY : ∀ y ∈ Y, y % M = r % M) :
    X.card * X.card * Y.card ≤
      (X + Y).card * ((X ×ˢ X).filter (fun p => p.1 % M = p.2 % M)).card := by
  have h1 := card_sq_le_card_image_mod_mul_card_filter_mod_eq X M
  have h2 := card_mul_card_image_mod_le_card_add Y X M r hM hY
  rw [add_comm Y X] at h2
  let R := (X.image (fun x => x % M)).card
  let P := (X ×ˢ X).filter (fun p => p.1 % M = p.2 % M)
  change X.card * X.card ≤ R * P.card at h1
  change Y.card * R ≤ (X + Y).card at h2
  calc
    X.card * X.card * Y.card ≤ (R * P.card) * Y.card := Nat.mul_le_mul_right _ h1
    _ = (Y.card * R) * P.card := by ring
    _ ≤ (X + Y).card * P.card := Nat.mul_le_mul_right _ h2

/-- Universal Asymmetric Residue-Count Cancellation (Multiplicative): for any `X, Y : Finset ℕ` and
`M r : ℕ` with `0 < M`, `Nat.Coprime r M`, and `∀ y ∈ Y, y % M = r % M`,
`X.card * X.card * Y.card ≤ (X * Y).card * ((X ×ˢ X).filter (fun p => p.1 % M = p.2 % M)).card`. -/
theorem card_sq_mul_card_le_card_mul_mul_card_filter_mod_eq
    (X Y : Finset ℕ) (M r : ℕ) (hM : 0 < M) (hcop : Nat.Coprime r M)
    (hX_pos : ∀ x ∈ X, 0 < x) (hY : ∀ y ∈ Y, y % M = r % M) :
    X.card * X.card * Y.card ≤
      (X * Y).card * ((X ×ˢ X).filter (fun p => p.1 % M = p.2 % M)).card := by
  have h1 := card_sq_le_card_image_mod_mul_card_filter_mod_eq X M
  have h2 := card_mul_card_image_mod_le_card_mul Y X M r hM hcop hY hX_pos
  rw [mul_comm Y X] at h2
  let R := (X.image (fun x => x % M)).card
  let P := (X ×ˢ X).filter (fun p => p.1 % M = p.2 % M)
  change X.card * X.card ≤ R * P.card at h1
  change Y.card * R ≤ (X * Y).card at h2
  calc
    X.card * X.card * Y.card ≤ (R * P.card) * Y.card := Nat.mul_le_mul_right _ h1
    _ = (Y.card * R) * P.card := by ring
    _ ≤ (X * Y).card * P.card := Nat.mul_le_mul_right _ h2

/-- Universal Asymmetric Sum-Product Modulus Cancellation: for any `X, Y : Finset ℕ` and
`M r K : ℕ` with `0 < M`, `∀ y ∈ Y, y % M = r % M`, and every `M^2`-fiber of `P_{≡M}(X)` of size `≤ 2 * K * K`,
`X.card * X.card * Y.card ≤ 2 * K * (X + Y).card * ((X + X).card + (X * X).card)`. -/
theorem card_sq_mul_card_le_card_add_mul_card_add_add_card_mul_of_mod_eq
    (X Y : Finset ℕ) (M r K : ℕ) (hM : 0 < M) (hY : ∀ y ∈ Y, y % M = r % M)
    (hK : ∀ c < M * M,
      (((X ×ˢ X).filter (fun p => p.1 % M = p.2 % M)).filter
        (fun p => (4 * (p.1 * p.2)) % (M * M) = c)).card ≤ 2 * K * K) :
    X.card * X.card * Y.card ≤
      2 * K * (X + Y).card * ((X + X).card + (X * X).card) := by
  have h1 := card_sq_le_card_image_mod_mul_card_add_add_card_mul_of_mod_eq X M K hM hK
  have h2 := card_mul_card_image_mod_le_card_add Y X M r hM hY
  rw [add_comm Y X] at h2
  let R := (X.image (fun x => x % M)).card
  change X.card * X.card ≤ R * (2 * K * ((X + X).card + (X * X).card)) at h1
  change Y.card * R ≤ (X + Y).card at h2
  calc
    X.card * X.card * Y.card
      ≤ (R * (2 * K * ((X + X).card + (X * X).card))) * Y.card := Nat.mul_le_mul_right _ h1
    _ = 2 * K * (Y.card * R) * ((X + X).card + (X * X).card) := by ring
    _ ≤ 2 * K * (X + Y).card * ((X + X).card + (X * X).card) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 * K) h2)

/-- Scaled Hensel-Ultrametric Cancellation Theorem at Valuation Level `d`: for any `X, Y : Finset ℕ`,
`0 < d`, odd prime `p` (`p.Prime`, `p ≠ 2`), and `1 ≤ k`, if `∀ x ∈ X, d ∣ x ∧ ¬(p ∣ x / d)`,
`∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ + x₂ < d * ((p ^ k) * (p ^ k))`, and `∀ y ∈ Y, d * (p ^ k) ∣ y`, then
`X.card * X.card * Y.card ≤ 4 * (X + Y).card * (X * X).card`. -/
theorem card_sq_mul_card_le_four_mul_card_add_mul_card_mul_of_dvd_prime_pow
    (X Y : Finset ℕ) (d p k : ℕ) (hd : 0 < d) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hX : ∀ x ∈ X, d ∣ x ∧ ¬(p ∣ x / d))
    (hX_lt : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ + x₂ < d * ((p ^ k) * (p ^ k)))
    (hY : ∀ y ∈ Y, d * (p ^ k) ∣ y) :
    X.card * X.card * Y.card ≤ 4 * (X + Y).card * (X * X).card := by
  let UX := X.image (fun x => x / d)
  let UY := Y.image (fun y => y / d)
  have hUX_card : UX.card = X.card := by
    refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ hdiv => ?_
    rw [← Nat.mul_div_cancel' (hX x₁ hx₁).1, ← Nat.mul_div_cancel' (hX x₂ hx₂).1, hdiv]
  have hUY_card : UY.card = Y.card := by
    refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ hdiv => ?_
    have hd₁ : d ∣ y₁ := dvd_trans (dvd_mul_right d (p ^ k)) (hY y₁ hy₁)
    have hd₂ : d ∣ y₂ := dvd_trans (dvd_mul_right d (p ^ k)) (hY y₂ hy₂)
    rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hdiv]
  have hUX_add_le : (UX + UY).card ≤ (X + Y).card := by
    have h_inj : Set.InjOn (fun z => d * z) ((UX + UY : Finset ℕ) : Set ℕ) := by
      intro z₁ _ z₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left hd heq
    rw [← Finset.card_image_of_injOn h_inj]
    refine Finset.card_le_card fun w hw => ?_
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hdy : d ∣ y := dvd_trans (dvd_mul_right d (p ^ k)) (hY y hy)
    have h_sum : d * (x / d + y / d) = x + y := by
      rw [Nat.mul_add, Nat.mul_div_cancel' (hX x hx).1, Nat.mul_div_cancel' hdy]
    rw [h_sum]
    exact Finset.add_mem_add hx hy
  have hUX_mul_le : (UX * UX).card ≤ (X * X).card := by
    have h_inj : Set.InjOn (fun z => (d * d) * z) ((UX * UX : Finset ℕ) : Set ℕ) := by
      intro z₁ _ z₂ _ heq
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd hd) heq
    rw [← Finset.card_image_of_injOn h_inj]
    refine Finset.card_le_card fun w hw => ?_
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rcases Finset.mem_mul.mp hz with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
    have h_prod : (d * d) * ((x₁ / d) * (x₂ / d)) = x₁ * x₂ := by
      calc
        (d * d) * ((x₁ / d) * (x₂ / d)) = (d * (x₁ / d)) * (d * (x₂ / d)) := by ring
        _ = x₁ * x₂ := by rw [Nat.mul_div_cancel' (hX x₁ hx₁).1, Nat.mul_div_cancel' (hX x₂ hx₂).1]
    rw [h_prod]
    exact Finset.mul_mem_mul hx₁ hx₂
  have hUX_ndvd : ∀ u ∈ UX, ¬(p ∣ u) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    exact (hX x hx).2
  have hUX_lt : ∀ u₁ ∈ UX, ∀ u₂ ∈ UX, u₁ + u₂ < (p ^ k) * (p ^ k) := by
    intro u₁ hu₁ u₂ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
    have h_sum_lt := hX_lt x₁ hx₁ x₂ hx₂
    have h_sum_eq : d * (x₁ / d + x₂ / d) = x₁ + x₂ := by
      rw [Nat.mul_add, Nat.mul_div_cancel' (hX x₁ hx₁).1, Nat.mul_div_cancel' (hX x₂ hx₂).1]
    rw [← h_sum_eq] at h_sum_lt
    exact lt_of_mul_lt_mul_left h_sum_lt (Nat.zero_le d)
  have hUY_dvd : ∀ v ∈ UY, p ^ k ∣ v := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    rcases hY y hy with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h_eq : d * (y / d) = d * ((p ^ k) * m) := by
      rw [Nat.mul_div_cancel' (dvd_trans (dvd_mul_right d (p ^ k)) (hY y hy)), hm]
      ring
    exact Nat.eq_of_mul_eq_mul_left hd h_eq
  have h_base := card_sq_mul_card_le_four_mul_card_add_mul_card_mul_of_prime_pow
    UX UY p k hp hp2 hk hUX_ndvd hUX_lt hUY_dvd
  rw [hUX_card, hUY_card] at h_base
  calc
    X.card * X.card * Y.card ≤ 4 * (UX + UY).card * (UX * UX).card := h_base
    _ ≤ 4 * (X + Y).card * (X * X).card :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hUX_add_le) hUX_mul_le

/-- Combined Hensel-Diagonal & Ultrametric-Chain Linear Sum-Product Theorem: for any `B : Finset ℕ`,
odd prime `p` (`p.Prime`, `p ≠ 2`), `m K : ℕ`, and `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`,
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, and for every `i < m` with
`(B.filter (fun y => p ^ (i + 1) ∣ y)).Nonempty`, every residue slice of
`L i = B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))` modulo `p ^ (i + 1)` has size `≤ K`, then
`B.card * B.card ≤ 4 * (p ^ k) * (B * B).card + 2 * K * (B + B).card` (with zero valuation-count factor). -/
theorem card_sq_le_four_mul_pow_mul_card_mul_add_two_mul_card_add_of_prime_chain
    (B : Finset ℕ) (p m k K : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k))
    (hK : ∀ i < m, (B.filter (fun y => p ^ (i + 1) ∣ y)).Nonempty →
      ∀ c < p ^ (i + 1),
        ((B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).filter
          (fun x => x % (p ^ (i + 1)) = c)).card ≤ K) :
    B.card * B.card ≤ 4 * (p ^ k) * (B * B).card + 2 * K * (B + B).card := by
  let M : ℕ → ℕ := fun i => p ^ i
  let L : ℕ → Finset ℕ := fun i => B.filter (fun x => M i ∣ x ∧ ¬(M (i + 1) ∣ x))
  have hdvd : ∀ i j, i ≤ j → M i ∣ M j := fun i j hij => pow_dvd_pow p hij
  have hM_pos : ∀ i < m, 0 < M (i + 1) := fun i _ => pow_pos hp.pos (i + 1)
  have hB0 : ∀ x ∈ B, M 0 ∣ x := fun x _ => one_dvd x
  have hBm : ∀ x ∈ B, ¬(M m ∣ x) := by
    intro x hx hdvd_m
    have hx_pos : 0 < x := (hB x hx).1
    have hx_lt : x < 2 ^ m := (hB x hx).2
    have h2_le_p : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
    have hpm_le_x : p ^ m ≤ x := Nat.le_of_dvd hx_pos hdvd_m
    omega
  have h_chain := card_sq_le_sum_card_sq_add_card_add_of_dvd_chain B M hdvd m K hM_pos hB0 hBm hK
  have h_diag_step : ∀ i ∈ Finset.range m, (L i).card * (L i).card ≤ (4 * (p ^ k)) * (L i * L i).card := by
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hMi_pos : 0 < M i := pow_pos hp.pos i
    have hLi_prop : ∀ x ∈ L i, M i ∣ x ∧ ¬(p ∣ x / M i) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hd₁, hnd₂⟩
      refine ⟨hd₁, fun hp_div => hnd₂ ?_⟩
      dsimp [M] at hd₁ ⊢
      rw [pow_succ, ← Nat.mul_div_cancel' hd₁]
      exact mul_dvd_mul_left (p ^ i) hp_div
    let U := (L i).image (fun x => x / M i)
    have hU_card : U.card = (L i).card := by
      refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ hdiv => ?_
      rw [← Nat.mul_div_cancel' (hLi_prop x₁ hx₁).1, ← Nat.mul_div_cancel' (hLi_prop x₂ hx₂).1, hdiv]
    have hU_mul_le : (U * U).card ≤ (L i * L i).card := by
      have h_inj : Set.InjOn (fun z => (M i * M i) * z) ((U * U : Finset ℕ) : Set ℕ) := by
        intro z₁ _ z₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hMi_pos hMi_pos) heq
      rw [← Finset.card_image_of_injOn h_inj]
      refine Finset.card_le_card fun w hw => ?_
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rcases Finset.mem_mul.mp hz with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
      have h_prod : (M i * M i) * ((x₁ / M i) * (x₂ / M i)) = x₁ * x₂ := by
        calc
          (M i * M i) * ((x₁ / M i) * (x₂ / M i)) = (M i * (x₁ / M i)) * (M i * (x₂ / M i)) := by ring
          _ = x₁ * x₂ := by rw [Nat.mul_div_cancel' (hLi_prop x₁ hx₁).1, Nat.mul_div_cancel' (hLi_prop x₂ hx₂).1]
      rw [h_prod]
      exact Finset.mul_mem_mul hx₁ hx₂
    have hU_ndvd : ∀ u ∈ U, ¬(p ∣ u) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      exact (hLi_prop x hx).2
    have hU_lt : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ + u₂ < (p ^ k) * (p ^ k) := by
      intro u₁ hu₁ u₂ hu₂
      rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
      exact lt_of_le_of_lt (Nat.add_le_add (Nat.div_le_self x₁ (M i)) (Nat.div_le_self x₂ (M i)))
        (hB_lt x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1)
    have h_hensel := card_sq_le_four_mul_card_image_mod_mul_card_mul_of_prime_pow
      U p k hp hp2 hk hU_ndvd hU_lt
    have h_mod_le : (U.image (fun u => u % (p ^ k))).card ≤ p ^ k := by
      have h_sub : U.image (fun u => u % (p ^ k)) ⊆ Finset.range (p ^ k) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨u, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt u (pow_pos hp.pos k))
      simpa using Finset.card_le_card h_sub
    rw [← hU_card]
    calc
      U.card * U.card ≤ (U.image (fun u => u % (p ^ k))).card * (4 * (U * U).card) := h_hensel
      _ ≤ (p ^ k) * (4 * (L i * L i).card) :=
        Nat.mul_le_mul h_mod_le (Nat.mul_le_mul_left 4 hU_mul_le)
      _ = (4 * (p ^ k)) * (L i * L i).card := by ring
  have h_L_sub : ∀ i < m, L i ⊆ B.filter (fun y => Nat.gcd y (p ^ m) = p ^ i) := by
    intro i hi x hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, h_dvd_i, h_ndvd_succ⟩
    refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
    have hg_dvd_pm : Nat.gcd x (p ^ m) ∣ p ^ m := Nat.gcd_dvd_right x (p ^ m)
    rcases (Nat.dvd_prime_pow hp).mp hg_dvd_pm with ⟨j, _, hg_eq⟩
    have hpi_dvd_g : p ^ i ∣ Nat.gcd x (p ^ m) :=
      Nat.dvd_gcd h_dvd_i (pow_dvd_pow p (Nat.le_of_lt hi))
    rw [hg_eq] at hpi_dvd_g
    have hi_le_j : i ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpi_dvd_g
    have hj_le_i : j ≤ i := by
      by_contra h_gt
      have hi1_le_j : i + 1 ≤ j := by omega
      have h_dvd_g : p ^ (i + 1) ∣ Nat.gcd x (p ^ m) := by
        rw [hg_eq]
        exact pow_dvd_pow p hi1_le_j
      exact h_ndvd_succ (dvd_trans h_dvd_g (Nat.gcd_dvd_left x (p ^ m)))
    have hij : j = i := le_antisymm hj_le_i hi_le_j
    rw [hg_eq, hij]
  have h_mul_disj : ∑ i ∈ Finset.range m, (L i * L i).card ≤ (B * B).card := by
    let S_mul : ℕ → Finset ℕ := fun i => L i * L i
    have h_sig : ∀ i ∈ Finset.range m, ∀ z ∈ S_mul i, Nat.gcd z ((p ^ m) * (p ^ m)) = (p ^ i) * (p ^ i) := by
      intro i hi z hz
      have hi_lt : i < m := Finset.mem_range.mp hi
      rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
      have hxF := h_L_sub i hi_lt hx
      have hyF := h_L_sub i hi_lt hy
      rcases Finset.mem_filter.mp hxF with ⟨hxB, hxd⟩
      rcases Finset.mem_filter.mp hyF with ⟨hyB, hyd⟩
      have hcop_x : Nat.Coprime (x / Nat.gcd x (p ^ m)) (p ^ m) :=
        coprime_div_gcd_pow_of_lt_two_pow (hB x hxB).1 (hB x hxB).2
      have hcop_y : Nat.Coprime (y / Nat.gcd y (p ^ m)) (p ^ m) :=
        coprime_div_gcd_pow_of_lt_two_pow (hB y hyB).1 (hB y hyB).2
      rw [gcd_mul_sq_eq_gcd_mul_gcd_of_coprime_div hcop_x hcop_y, hxd, hyd]
    have h_disj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) S_mul := by
      intro i₁ hi₁ i₂ hi₂ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
      have heq : (p ^ i₁) * (p ^ i₁) = (p ^ i₂) * (p ^ i₂) :=
        (h_sig i₁ hi₁ z hz₁).symm.trans (h_sig i₂ hi₂ z hz₂)
      have heq_pow : p ^ i₁ = p ^ i₂ := Nat.mul_self_inj.mp heq
      exact Nat.pow_right_injective hp.two_le heq_pow
    rw [← Finset.card_biUnion h_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzi
  have h_sum_diag := Finset.sum_le_sum h_diag_step
  rw [← Finset.mul_sum] at h_sum_diag
  have h_diag_bound : ∑ i ∈ Finset.range m, (L i).card * (L i).card ≤ 4 * (p ^ k) * (B * B).card :=
    h_sum_diag.trans (Nat.mul_le_mul_left (4 * (p ^ k)) h_mul_disj)
  exact h_chain.trans (Nat.add_le_add_right h_diag_bound (2 * K * (B + B).card))

/-- Two-Scale Residue Image Submultiplicativity: for any `U : Finset ℕ` and any `m₁ q : ℕ` with
`0 < m₁` and `0 < q`, `(U.image (fun u => u % (m₁ * q))).card ≤ q * (U.image (fun u => u % m₁)).card`. -/
theorem card_image_mod_mul_le_mul_card_image_mod
    (U : Finset ℕ) (m₁ q : ℕ) (hm₁ : 0 < m₁) (hq : 0 < q) :
    (U.image (fun u => u % (m₁ * q))).card ≤ q * (U.image (fun u => u % m₁)).card := by
  let I₁ := U.image (fun u => u % m₁)
  let P := Finset.range q ×ˢ I₁
  have h_sub : U.image (fun u => u % (m₁ * q)) ⊆ P.image (fun p => p.2 + m₁ * p.1) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨u, hu, rfl⟩
    refine Finset.mem_image.mpr ⟨((u % (m₁ * q)) / m₁, (u % (m₁ * q)) % m₁), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · have h_lt : u % (m₁ * q) < m₁ * q := Nat.mod_lt u (Nat.mul_pos hm₁ hq)
        exact Nat.div_lt_of_lt_mul h_lt
      · rw [Nat.mod_mod_of_dvd u (dvd_mul_right m₁ q)]
        exact Finset.mem_image_of_mem _ hu
    · dsimp
      have h_div := Nat.div_add_mod (u % (m₁ * q)) m₁
      omega
  calc
    (U.image (fun u => u % (m₁ * q))).card
      ≤ (P.image (fun p => p.2 + m₁ * p.1)).card := Finset.card_le_card h_sub
    _ ≤ P.card := Finset.card_image_le
    _ = q * I₁.card := by rw [Finset.card_product, Finset.card_range]

/-- Two-Scale Hensel-Ultrametric Bridge Theorem: for any `X, Y : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), and scales `1 ≤ s ≤ k`, if `∀ x ∈ X, ¬(p ∣ x)`,
`∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ + x₂ < (p ^ k) * (p ^ k)`, and `∀ y ∈ Y, p ^ s ∣ y`, then
`X.card * X.card * Y.card ≤ 4 * (p ^ (k - s)) * (X + Y).card * (X * X).card`. -/
theorem card_sq_mul_card_le_four_mul_pow_sub_mul_card_add_mul_card_mul
    (X Y : Finset ℕ) (p s k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) (hsk : s ≤ k)
    (hX_ndvd : ∀ x ∈ X, ¬(p ∣ x))
    (hX_lt : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ + x₂ < (p ^ k) * (p ^ k))
    (hY_dvd : ∀ y ∈ Y, p ^ s ∣ y) :
    X.card * X.card * Y.card ≤ 4 * (p ^ (k - s)) * (X + Y).card * (X * X).card := by
  have hk : 1 ≤ k := le_trans hs hsk
  have h1 := card_sq_le_four_mul_card_image_mod_mul_card_mul_of_prime_pow
    X p k hp hp2 hk hX_ndvd hX_lt
  have h_pow_eq : p ^ k = (p ^ s) * (p ^ (k - s)) := by
    rw [← pow_add, Nat.add_sub_of_le hsk]
  have h_bridge : (X.image (fun x => x % (p ^ k))).card ≤
      (p ^ (k - s)) * (X.image (fun x => x % (p ^ s))).card := by
    rw [h_pow_eq]
    exact card_image_mod_mul_le_mul_card_image_mod X (p ^ s) (p ^ (k - s))
      (pow_pos hp.pos s) (pow_pos hp.pos (k - s))
  have hY_mod : ∀ y ∈ Y, y % (p ^ s) = 0 % (p ^ s) := by
    intro y hy
    rw [Nat.zero_mod]
    exact Nat.mod_eq_zero_of_dvd (hY_dvd y hy)
  have h2 := card_mul_card_image_mod_le_card_add Y X (p ^ s) 0 (pow_pos hp.pos s) hY_mod
  rw [add_comm Y X] at h2
  let R_k := (X.image (fun x => x % (p ^ k))).card
  let R_s := (X.image (fun x => x % (p ^ s))).card
  change X.card * X.card ≤ R_k * (4 * (X * X).card) at h1
  change R_k ≤ (p ^ (k - s)) * R_s at h_bridge
  change Y.card * R_s ≤ (X + Y).card at h2
  calc
    X.card * X.card * Y.card ≤ (R_k * (4 * (X * X).card)) * Y.card := Nat.mul_le_mul_right _ h1
    _ ≤ (((p ^ (k - s)) * R_s) * (4 * (X * X).card)) * Y.card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h_bridge)
    _ = 4 * (p ^ (k - s)) * (Y.card * R_s) * (X * X).card := by ring
    _ ≤ 4 * (p ^ (k - s)) * (X + Y).card * (X * X).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (4 * (p ^ (k - s))) h2)

/-- Hensel-Lift Residue-Diagonal L2 Energy Bound: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), and `1 ≤ k`, if `∀ x ∈ B, ¬(p ∣ x)` and
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then the total number of congruent pairs modulo `p ^ k`
satisfies `((B ×ˢ B).filter (fun q => q.1 % (p ^ k) = q.2 % (p ^ k))).card ≤ 4 * (B * B).card`. -/
theorem card_filter_mod_eq_le_four_mul_card_mul_of_prime_pow
    (B : Finset ℕ) (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB_ndvd : ∀ x ∈ B, ¬(p ∣ x))
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    ((B ×ˢ B).filter (fun q => q.1 % (p ^ k) = q.2 % (p ^ k))).card ≤ 4 * (B * B).card := by
  let M := p ^ k
  let P := (B ×ˢ B).filter (fun q => q.1 % M = q.2 % M)
  have hM2 : 0 < M * M := Nat.mul_pos (pow_pos hp.pos k) (pow_pos hp.pos k)
  have h2_cop : Nat.Coprime 2 p := by
    refine ((hp.coprime_iff_not_dvd).mpr fun h => hp2 ?_).symm
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
    have hge : 2 ≤ p := hp.two_le
    omega
  have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega : k ≠ 0)
  have h_diff : ∀ q ∈ P, ((q.1 - q.2 + (q.2 - q.1)) * (q.1 - q.2 + (q.2 - q.1))) % (M * M) = 0 % (M * M) := by
    intro q hq
    have hmod : q.1 % M = q.2 % M := (Finset.mem_filter.mp hq).2
    have hdvd : M ∣ (q.1 - q.2 + (q.2 - q.1)) := by
      rcases le_total q.1 q.2 with hle | hle
      · rw [Nat.sub_eq_zero_of_le hle, zero_add]
        exact (Nat.modEq_iff_dvd' hle).mp hmod
      · rw [Nat.sub_eq_zero_of_le hle, add_zero]
        exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
    rcases hdvd with ⟨m, hm⟩
    rw [hm, Nat.zero_mod]
    have : M * m * (M * m) = M * M * (m * m) := by ring
    rw [this, Nat.mul_mod_right]
  have hL : ∀ c < M * M,
      ((P.filter (fun q => (4 * (q.1 * q.2) + 0) % (M * M) = c)).image
        (fun q => q.1 + q.2)).card ≤ 2 := by
    intro c _
    let P_c := P.filter (fun q => (4 * (q.1 * q.2) + 0) % (M * M) = c)
    let S_c := P_c.image (fun q => q.1 + q.2)
    change S_c.card ≤ 2
    rcases S_c.eq_empty_or_nonempty with h_emp | ⟨s₁, hs₁⟩
    · rw [h_emp, Finset.card_empty]
      omega
    · have h_sub : S_c ⊆ ({s₁, M * M - s₁} : Finset ℕ) := by
        intro s₂ hs₂
        rcases Finset.mem_image.mp hs₁ with ⟨q₁, hq₁, rfl⟩
        rcases Finset.mem_image.mp hs₂ with ⟨q₂, hq₂, rfl⟩
        rcases Finset.mem_filter.mp hq₁ with ⟨hq₁_diag, hq₁_c⟩
        rcases Finset.mem_filter.mp hq₂ with ⟨hq₂_diag, hq₂_c⟩
        rcases Finset.mem_filter.mp hq₁_diag with ⟨hq₁_B, hq₁_mod⟩
        rcases Finset.mem_filter.mp hq₂_diag with ⟨hq₂_B, hq₂_mod⟩
        rcases Finset.mem_product.mp hq₁_B with ⟨hx₁, hy₁⟩
        rcases Finset.mem_product.mp hq₂_B with ⟨hx₂, hy₂⟩
        let s₁ := q₁.1 + q₁.2
        let s₂ := q₂.1 + q₂.2
        have hs₁_lt : s₁ < M * M := hB_lt q₁.1 hx₁ q₁.2 hy₁
        have hs₂_lt : s₂ < M * M := hB_lt q₂.1 hx₂ q₂.2 hy₂
        have h_sq_mod : ∀ q : ℕ × ℕ, q.1 % M = q.2 % M →
            ((q.1 + q.2) * (q.1 + q.2)) % (M * M) = (4 * (q.1 * q.2) + 0) % (M * M) := by
          intro q hmod
          have hdvd : M ∣ (q.1 - q.2 + (q.2 - q.1)) := by
            rcases le_total q.1 q.2 with hle | hle
            · rw [Nat.sub_eq_zero_of_le hle, zero_add]
              exact (Nat.modEq_iff_dvd' hle).mp hmod
            · rw [Nat.sub_eq_zero_of_le hle, add_zero]
              exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
          rcases hdvd with ⟨m, hm⟩
          have h_id := sq_add_eq_four_mul_add_sq_symm_sub q.1 q.2
          rw [hm] at h_id
          have h_id2 : (q.1 + q.2) * (q.1 + q.2) = 4 * (q.1 * q.2) + (M * M) * (m * m) := by
             linear_combination h_id
          rw [h_id2, Nat.add_mul_mod_self_left, Nat.add_zero]
        have hs_eq_mod : (s₁ * s₁) % (M * M) = (s₂ * s₂) % (M * M) := by
          rw [h_sq_mod q₁ hq₁_mod, h_sq_mod q₂ hq₂_mod, hq₁_c, hq₂_c]
        have hp_not_dvd_s₁ : ¬(p ∣ s₁) := by
          intro hp_s₁
          have hp_mod : q₁.1 % p = q₁.2 % p := by
            have h1 := Nat.mod_mod_of_dvd q₁.1 hp_dvd_M
            have h2 := Nat.mod_mod_of_dvd q₁.2 hp_dvd_M
            rw [← h1, ← h2, hq₁_mod]
          have hp_s₁_mod : (q₁.1 + q₁.2) % p = 0 := Nat.mod_eq_zero_of_dvd hp_s₁
          rw [Nat.add_mod, hp_mod, ← two_mul, Nat.mul_mod_mod] at hp_s₁_mod
          have hp_2x : p ∣ 2 * q₁.2 := Nat.dvd_of_mod_eq_zero hp_s₁_mod
          exact hB_ndvd q₁.2 hy₁ (h2_cop.symm.dvd_of_dvd_mul_left hp_2x)
        have h_dvd_prod : M * M ∣ (s₁ - s₂ + (s₂ - s₁)) * (s₁ + s₂) := by
          rcases le_total s₁ s₂ with hle | hle
          · rw [Nat.sub_eq_zero_of_le hle, zero_add]
            have h_prod : (s₂ - s₁) * (s₁ + s₂) = s₂ * s₂ - s₁ * s₁ := by
              zify [hle, Nat.mul_le_mul hle hle]
              ring
            rw [h_prod]
            exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hle hle)).mp hs_eq_mod
          · rw [Nat.sub_eq_zero_of_le hle, add_zero]
            have h_prod : (s₁ - s₂) * (s₁ + s₂) = s₁ * s₁ - s₂ * s₂ := by
              zify [hle, Nat.mul_le_mul hle hle]
              ring
            rw [h_prod]
            exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul hle hle)).mp hs_eq_mod.symm
        have h_not_both : ¬(p ∣ (s₁ - s₂ + (s₂ - s₁))) ∨ ¬(p ∣ (s₁ + s₂)) := by
          refine not_and_or.mp fun ⟨hd₁, hd₂⟩ => ?_
          have hd_sum : p ∣ (s₁ + s₂) + (s₁ - s₂ + (s₂ - s₁)) := Nat.dvd_add hd₂ hd₁
          have hd_diff : p ∣ (s₁ + s₂) - (s₁ - s₂ + (s₂ - s₁)) := Nat.dvd_sub hd₂ hd₁
          rcases le_total s₁ s₂ with hle | hle
          · have h_eq : (s₁ + s₂) - (s₁ - s₂ + (s₂ - s₁)) = 2 * s₁ := by omega
            rw [h_eq] at hd_diff
            exact hp_not_dvd_s₁ (h2_cop.symm.dvd_of_dvd_mul_left hd_diff)
          · have h_eq : (s₁ + s₂) + (s₁ - s₂ + (s₂ - s₁)) = 2 * s₁ := by omega
            rw [h_eq] at hd_sum
            exact hp_not_dvd_s₁ (h2_cop.symm.dvd_of_dvd_mul_left hd_sum)
        have hM2_eq : M * M = p ^ (2 * k) := by
          dsimp [M]
          rw [← pow_add, two_mul]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h_not_both with hnd₁ | hnd₂
        · have hcop₁ : Nat.Coprime (s₁ - s₂ + (s₂ - s₁)) (M * M) := by
            rw [hM2_eq]
            exact (hp.coprime_iff_not_dvd.mpr hnd₁).symm.pow_right (2 * k)
          have hdvd₂ : M * M ∣ s₁ + s₂ := hcop₁.symm.dvd_of_dvd_mul_left h_dvd_prod
          rcases hdvd₂ with ⟨m, hm⟩
          have hm1 : m = 1 := by
            have h_pos : 0 < q₁.1 + q₁.2 := by
              by_contra h0
              have hq1_0 : q₁.1 = 0 := by omega
              rw [hq1_0] at hx₁
              exact hB_ndvd 0 hx₁ (dvd_zero p)
            have : 0 < s₁ + s₂ := by omega
            have : s₁ + s₂ < 2 * (M * M) := by omega
            nlinarith
          right
          rw [hm1, mul_one] at hm
          omega
        · have hcop₂ : Nat.Coprime (s₁ + s₂) (M * M) := by
            rw [hM2_eq]
            exact (hp.coprime_iff_not_dvd.mpr hnd₂).symm.pow_right (2 * k)
          have hdvd₁ : M * M ∣ (s₁ - s₂ + (s₂ - s₁)) := hcop₂.symm.dvd_of_dvd_mul_right h_dvd_prod
          have h_lt : s₁ - s₂ + (s₂ - s₁) < M * M := by omega
          have h_zero : s₁ - s₂ + (s₂ - s₁) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd₁ h_lt
          left
          omega
      exact le_trans (Finset.card_le_card h_sub) (Finset.card_le_two)
  have hP_bound := card_le_card_mul_mul_max_add_of_diff_sq_mod_eq P (M * M) 0 2 hM2 h_diff hL
  have h_mul : (P.image (fun q => q.1 * q.2)).card ≤ (B * B).card := by
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hq).1 with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  exact hP_bound.trans (Nat.mul_le_mul_left 4 h_mul)

/-- Unconditional Smooth-Residue L2 Energy Bound: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), `m : ℕ`, and `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then for the smooth-residue map
`σ x = (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))`, the total number of
`σ`-congruent pairs in `B ×ˢ B` satisfies
`((B ×ˢ B).filter (fun q => σ q.1 = σ q.2)).card ≤ 4 * (B * B).card`. -/
theorem card_filter_smooth_mod_eq_le_four_mul_card_mul
    (B : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
    ((B ×ˢ B).filter (fun q => σ q.1 = σ q.2)).card ≤ 4 * (B * B).card := by
  intro σ
  let G := B.image (fun x => Nat.gcd x (p ^ m))
  let F : ℕ → Finset ℕ := fun d => B.filter (fun x => Nat.gcd x (p ^ m) = d)
  let P_σ := (B ×ˢ B).filter (fun q => σ q.1 = σ q.2)
  let P_d : ℕ → Finset (ℕ × ℕ) := fun d => P_σ.filter (fun q => Nat.gcd q.1 (p ^ m) = d)
  have hP_part : P_σ.card = ∑ d ∈ G, (P_d d).card := by
    have h_disj : Set.PairwiseDisjoint (G : Set ℕ) P_d := by
      intro d₁ _ d₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => hne ?_
      exact (Finset.mem_filter.mp hq₁).2.symm.trans (Finset.mem_filter.mp hq₂).2
    have h_union : G.biUnion P_d = P_σ := by
      ext q
      simp only [Finset.mem_biUnion, G, P_d, P_σ, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product]
      refine ⟨fun ⟨_, _, hq, _⟩ => hq, fun ⟨⟨hx, hy⟩, hmod⟩ => ?_⟩
      exact ⟨Nat.gcd q.1 (p ^ m), ⟨q.1, hx, rfl⟩, ⟨⟨hx, hy⟩, hmod⟩, rfl⟩
    rw [← h_union, Finset.card_biUnion h_disj]
  have h_step : ∀ d ∈ G, (P_d d).card ≤ 4 * (F d * F d).card := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨x₀, hx₀B, hxd⟩
    have hx₀_pos : 0 < x₀ := (hB x₀ hx₀B).1
    have hx₀_lt : x₀ < 2 ^ m := (hB x₀ hx₀B).2
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq] at hx₀_lt
      omega
    have hd_pos : 0 < d := by
      rw [← hxd]
      exact Nat.gcd_pos_of_pos_left (p ^ m) hx₀_pos
    let U := (F d).image (fun x => x / d)
    have hU_mul_le : (U * U).card ≤ (F d * F d).card := by
      have h_inj : Set.InjOn (fun z => (d * d) * z) ((U * U : Finset ℕ) : Set ℕ) := by
        intro z₁ _ z₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hd_pos hd_pos) heq
      rw [← Finset.card_image_of_injOn h_inj]
      refine Finset.card_le_card fun w hw => ?_
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rcases Finset.mem_mul.mp hz with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
      have hd₁ : d ∣ x₁ := by
        rw [← (Finset.mem_filter.mp hx₁).2]
        exact Nat.gcd_dvd_left x₁ (p ^ m)
      have hd₂ : d ∣ x₂ := by
        rw [← (Finset.mem_filter.mp hx₂).2]
        exact Nat.gcd_dvd_left x₂ (p ^ m)
      have h_prod : (d * d) * ((x₁ / d) * (x₂ / d)) = x₁ * x₂ := by
        calc
          (d * d) * ((x₁ / d) * (x₂ / d)) = (d * (x₁ / d)) * (d * (x₂ / d)) := by ring
          _ = x₁ * x₂ := by rw [Nat.mul_div_cancel' hd₁, Nat.mul_div_cancel' hd₂]
      rw [h_prod]
      exact Finset.mul_mem_mul hx₁ hx₂
    have hU_ndvd : ∀ u ∈ U, ¬(p ∣ u) := by
      intro u hu hp_u
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxB, hxd'⟩
      have hcop : Nat.Coprime (x / d) (p ^ m) := by
        rw [← hxd']
        exact coprime_div_gcd_pow_of_lt_two_pow (hB x hxB).1 (hB x hxB).2
      have hp_dvd_pm : p ∣ p ^ m := dvd_pow_self p (by omega : m ≠ 0)
      have hdvd1 := Nat.dvd_gcd hp_u hp_dvd_pm
      rw [hcop.gcd_eq_one] at hdvd1
      exact hp.not_dvd_one hdvd1
    have hU_lt : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ + u₂ < (p ^ k) * (p ^ k) := by
      intro u₁ hu₁ u₂ hu₂
      rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
      exact lt_of_le_of_lt (Nat.add_le_add (Nat.div_le_self x₁ d) (Nat.div_le_self x₂ d))
        (hB_lt x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1)
    have h_Pd_le : (P_d d).card ≤ ((U ×ˢ U).filter (fun q => q.1 % (p ^ k) = q.2 % (p ^ k))).card := by
      have h_inj : Set.InjOn (fun q : ℕ × ℕ => (q.1 / d, q.2 / d)) (P_d d : Set (ℕ × ℕ)) := by
        intro q₁ hq₁ q₂ hq₂ heq
        rcases Finset.mem_filter.mp hq₁ with ⟨hq₁_σ, hd_q₁⟩
        rcases Finset.mem_filter.mp hq₂ with ⟨hq₂_σ, hd_q₂⟩
        have hσ₁ : σ q₁.1 = σ q₁.2 := (Finset.mem_filter.mp hq₁_σ).2
        have hσ₂ : σ q₂.1 = σ q₂.2 := (Finset.mem_filter.mp hq₂_σ).2
        have hd_q₁₂ : Nat.gcd q₁.2 (p ^ m) = d := ( Prod.ext_iff.mp hσ₁).1.symm.trans hd_q₁
        have hd_q₂₂ : Nat.gcd q₂.2 (p ^ m) = d := (Prod.ext_iff.mp hσ₂).1.symm.trans hd_q₂
        have hdvd_11 : d ∣ q₁.1 := hd_q₁ ▸ Nat.gcd_dvd_left q₁.1 (p ^ m)
        have hdvd_12 : d ∣ q₁.2 := hd_q₁₂ ▸ Nat.gcd_dvd_left q₁.2 (p ^ m)
        have hdvd_21 : d ∣ q₂.1 := hd_q₂ ▸ Nat.gcd_dvd_left q₂.1 (p ^ m)
        have hdvd_22 : d ∣ q₂.2 := hd_q₂₂ ▸ Nat.gcd_dvd_left q₂.2 (p ^ m)
        rcases Prod.ext_iff.mp heq with ⟨hdiv₁, hdiv₂⟩
        dsimp at hdiv₁ hdiv₂
        ext
        · rw [← Nat.mul_div_cancel' hdvd_11, ← Nat.mul_div_cancel' hdvd_21, hdiv₁]
        · rw [← Nat.mul_div_cancel' hdvd_12, ← Nat.mul_div_cancel' hdvd_22, hdiv₂]
      rw [← Finset.card_image_of_injOn h_inj]
      refine Finset.card_le_card fun uq huq => ?_
      rcases Finset.mem_image.mp huq with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hq_σ, hd_q₁⟩
      rcases Finset.mem_filter.mp hq_σ with ⟨hq_B, hσ_eq⟩
      rcases Finset.mem_product.mp hq_B with ⟨hxB, hyB⟩
      rcases Prod.ext_iff.mp hσ_eq with ⟨hd_eq, hmod_eq⟩
      dsimp [σ] at hd_eq hmod_eq
      have hd_q₂ : Nat.gcd q.2 (p ^ m) = d := hd_eq.symm.trans hd_q₁
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxB, hd_q₁⟩)
      · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hyB, hd_q₂⟩)
      · dsimp
        rw [hd_q₁, hd_q₂] at hmod_eq
        exact hmod_eq
    have h_hensel := card_filter_mod_eq_le_four_mul_card_mul_of_prime_pow
      U p k hp hp2 hk hU_ndvd hU_lt
    exact h_Pd_le.trans (h_hensel.trans (Nat.mul_le_mul_left 4 hU_mul_le))
  have h_sum := Finset.sum_le_sum h_step
  rw [← hP_part, ← Finset.mul_sum] at h_sum
  exact h_sum.trans (Nat.mul_le_mul_left 4 (sum_card_mul_ge_of_gcd_pow_diag B p m hB))

/-- Unconditional Smooth-Residue Hensel-Lift Multiplicative Sum-Product Bound: for any `B : Finset ℕ`,
odd prime `p` (`p.Prime`, `p ≠ 2`), `m : ℕ`, and `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then for the smooth-residue map
`σ x = (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))`, we have
`B.card * B.card ≤ (B.image σ).card * (4 * (B * B).card)`. -/
theorem card_sq_le_four_mul_card_image_smooth_mod_mul_card_mul
    (B : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
    B.card * B.card ≤ (B.image σ).card * (4 * (B * B).card) := by
  intro σ
  have h_cs := card_sq_le_card_image_mul_card_filter_eq B σ
  have h_l2 := card_filter_smooth_mod_eq_le_four_mul_card_mul B p m k hp hp2 hk hB hB_lt
  exact h_cs.trans (Nat.mul_le_mul_left (B.image σ).card h_l2)

/-- Odd-Prime Smooth-Residue Diagonal Sumset Disjointness: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), `m : ℕ`, and `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`, then for the
smooth-residue map `σ x = (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))`, the diagonal sumsets
`(B.filter (fun x => σ x = c)) + (B.filter (fun x => σ x = c))` (`c ∈ B.image σ`) are 100% pairwise
disjoint in `B + B`:
`∑ c ∈ B.image σ, ((B.filter (fun x => σ x = c)) + (B.filter (fun x => σ x = c))).card ≤ (B + B).card`. -/
theorem sum_card_add_ge_of_smooth_mod_diag
    (B : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m) :
    let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
    ∑ c ∈ B.image σ,
      ((B.filter (fun x => σ x = c)) + (B.filter (fun x => σ x = c))).card ≤ (B + B).card := by
  intro σ
  let I := B.image σ
  let D : (ℕ × ℕ) → Finset ℕ := fun c => B.filter (fun x => σ x = c)
  let S : (ℕ × ℕ) → Finset ℕ := fun c => D c + D c
  have h2_cop : Nat.Coprime 2 p := by
    refine ((hp.coprime_iff_not_dvd).mpr fun h => hp2 ?_).symm
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) h
    have hge : 2 ≤ p := hp.two_le
    omega
  have h2_cop_pk : Nat.Coprime 2 (p ^ k) := h2_cop.pow_right k
  have hp_dvd_pk : p ∣ p ^ k := dvd_pow_self p (by omega : k ≠ 0)
  have h_sig : ∀ c ∈ I, ∀ z ∈ S c,
      Nat.gcd z (p ^ m) = c.1 ∧ (z / c.1) % (p ^ k) = (2 * c.2) % (p ^ k) := by
    intro c _ z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨hxB, hσx⟩
    rcases Finset.mem_filter.mp hy with ⟨hyB, hσy⟩
    rcases Prod.ext_iff.mp hσx with ⟨hdx, hrx⟩
    rcases Prod.ext_iff.mp hσy with ⟨hdy, hry⟩
    dsimp [σ] at hdx hrx hdy hry
    have hd_dvd_x : c.1 ∣ x := hdx ▸ Nat.gcd_dvd_left x (p ^ m)
    have hd_dvd_y : c.1 ∣ y := hdy ▸ Nat.gcd_dvd_left y (p ^ m)
    have hd_dvd_pm : c.1 ∣ p ^ m := hdx ▸ Nat.gcd_dvd_right x (p ^ m)
    have hx_pos : 0 < x := (hB x hxB).1
    have hx_lt : x < 2 ^ m := (hB x hxB).2
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq] at hx_lt
      omega
    have hd_pos : 0 < c.1 := hdx ▸ Nat.gcd_pos_of_pos_left (p ^ m) hx_pos
    have h_sum_div : (x + y) / c.1 = x / c.1 + y / c.1 := by
      have h_eq : c.1 * ((x + y) / c.1) = c.1 * (x / c.1 + y / c.1) := by
        rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_add hd_dvd_x hd_dvd_y),
          Nat.mul_div_cancel' hd_dvd_x, Nat.mul_div_cancel' hd_dvd_y]
      exact Nat.eq_of_mul_eq_mul_left hd_pos h_eq
    have hcop_ux : Nat.Coprime (x / c.1) (p ^ m) := by
      rw [← hdx]
      exact coprime_div_gcd_pow_of_lt_two_pow hx_pos hx_lt
    have hp_not_dvd_ux : ¬(p ∣ x / c.1) := by
      intro hp_ux
      have hp_dvd_pm : p ∣ p ^ m := dvd_pow_self p (by omega : m ≠ 0)
      have hdvd1 := Nat.dvd_gcd hp_ux hp_dvd_pm
      rw [hcop_ux.gcd_eq_one] at hdvd1
      exact hp.not_dvd_one hdvd1
    have hp_not_dvd_sum : ¬(p ∣ (x / c.1 + y / c.1)) := by
      intro hp_sum
      have hrx' : (x / c.1) % (p ^ k) = c.2 := by rw [← hdx, hrx]
      have hry' : (y / c.1) % (p ^ k) = c.2 := by rw [← hdy, hry]
      have hmod_pk : (x / c.1) % (p ^ k) = (y / c.1) % (p ^ k) := hrx'.trans hry'.symm
      have hmod_p : (x / c.1) % p = (y / c.1) % p := by
        rw [← Nat.mod_mod_of_dvd (x / c.1) hp_dvd_pk, ← Nat.mod_mod_of_dvd (y / c.1) hp_dvd_pk, hmod_pk]
      have hsum_mod : (x / c.1 + y / c.1) % p = 0 := Nat.mod_eq_zero_of_dvd hp_sum
      rw [Nat.add_mod, ← hmod_p, ← two_mul, Nat.mul_mod_mod] at hsum_mod
      have hp_2ux : p ∣ 2 * (x / c.1) := Nat.dvd_of_mod_eq_zero hsum_mod
      exact hp_not_dvd_ux (h2_cop.symm.dvd_of_dvd_mul_left hp_2ux)
    have hcop_sum_pm : Nat.Coprime (x / c.1 + y / c.1) (p ^ m) :=
      (hp.coprime_iff_not_dvd.mpr hp_not_dvd_sum).symm.pow_right m
    have hcop_sum_q : Nat.Coprime (x / c.1 + y / c.1) (p ^ m / c.1) :=
      hcop_sum_pm.coprime_dvd_right (Nat.div_dvd_of_dvd hd_dvd_pm)
    refine ⟨?_, ?_⟩
    · calc
        Nat.gcd (x + y) (p ^ m)
          = Nat.gcd (c.1 * (x / c.1 + y / c.1)) (c.1 * (p ^ m / c.1)) := by
            rw [← h_sum_div, Nat.mul_div_cancel' (Nat.dvd_add hd_dvd_x hd_dvd_y),
              Nat.mul_div_cancel' hd_dvd_pm]
        _ = c.1 * Nat.gcd (x / c.1 + y / c.1) (p ^ m / c.1) := Nat.gcd_mul_left _ _ _
        _ = c.1 * 1 := by rw [hcop_sum_q.gcd_eq_one]
        _ = c.1 := Nat.mul_one c.1
    · rw [h_sum_div, Nat.add_mod]
      have hrx' : (x / c.1) % (p ^ k) = c.2 := by rw [← hdx, hrx]
      have hry' : (y / c.1) % (p ^ k) = c.2 := by rw [← hdy, hry]
      rw [hrx', hry', ← two_mul]
  have h_disj : Set.PairwiseDisjoint (I : Set (ℕ × ℕ)) S := by
    intro c₁ hc₁ c₂ hc₂ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases h_sig c₁ (Finset.mem_coe.mp hc₁) z hz₁ with ⟨hd₁, hr₁⟩
    rcases h_sig c₂ (Finset.mem_coe.mp hc₂) z hz₂ with ⟨hd₂, hr₂⟩
    have hc₁_eq : c₁.1 = c₂.1 := hd₁.symm.trans hd₂
    have hmod_eq : (2 * c₁.2) % (p ^ k) = (2 * c₂.2) % (p ^ k) := by
      rw [← hr₁, hc₁_eq, hr₂]
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc₁) with ⟨x₁, _, hσ₁⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc₂) with ⟨x₂, _, hσ₂⟩
    have hc₁_lt : c₁.2 < p ^ k := by
      rw [← (Prod.ext_iff.mp hσ₁).2]
      exact Nat.mod_lt _ (pow_pos hp.pos k)
    have hc₂_lt : c₂.2 < p ^ k := by
      rw [← (Prod.ext_iff.mp hσ₂).2]
      exact Nat.mod_lt _ (pow_pos hp.pos k)
    have h_dvd_diff : p ^ k ∣ 2 * (c₁.2 - c₂.2 + (c₂.2 - c₁.2)) := by
      rcases le_total c₁.2 c₂.2 with hle | hle
      · rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.mul_sub]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 hle)).mp hmod_eq
      · rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.mul_sub]
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left 2 hle)).mp hmod_eq.symm
    have h_dvd : p ^ k ∣ (c₁.2 - c₂.2 + (c₂.2 - c₁.2)) :=
      h2_cop_pk.symm.dvd_of_dvd_mul_left h_dvd_diff
    have h_zero : c₁.2 - c₂.2 + (c₂.2 - c₁.2) = 0 :=
      Nat.eq_zero_of_dvd_of_lt h_dvd (by omega)
    have hc₂_eq : c₁.2 = c₂.2 := by omega
    exact Prod.ext hc₁_eq hc₂_eq
  rw [← Finset.card_biUnion h_disj]
  refine Finset.card_le_card fun z hz => ?_
  rcases Finset.mem_biUnion.mp hz with ⟨c, _, hzc⟩
  exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzc

/-- Smooth-Residue Image Count Bound by Sumset Size: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), `m : ℕ`, and `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`, then for
`σ x = (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))` and any `L₀ : ℕ` such that
`∀ c ∈ B.image σ, L₀ ≤ ((B.filter (fun x => σ x = c)) + (B.filter (fun x => σ x = c))).card`,
we have `L₀ * (B.image σ).card ≤ (B + B).card` (and in particular `(B.image σ).card ≤ (B + B).card`). -/
theorem mul_card_image_smooth_mod_le_card_add
    (B : Finset ℕ) (p m k L₀ : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hL₀ : ∀ c ∈ B.image (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))),
      L₀ ≤ ((B.filter (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k)) = c)) +
        (B.filter (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k)) = c))).card) :
    L₀ * (B.image (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k)))).card ≤
      (B + B).card := by
  let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
  let I := B.image σ
  let D : (ℕ × ℕ) → Finset ℕ := fun c => B.filter (fun x => σ x = c)
  have h_sum_disj := sum_card_add_ge_of_smooth_mod_diag B p m k hp hp2 hk hB
  have h_le : ∑ _c ∈ I, L₀ ≤ ∑ c ∈ I, (D c + D c).card := Finset.sum_le_sum hL₀
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h_le
  exact h_le.trans h_sum_disj

/-- Smooth-Residue Cancellation Theorem with Minimum Diagonal Sumset Size `L₀`: for any `B : Finset ℕ`,
odd prime `p` (`p.Prime`, `p ≠ 2`), `m L₀ : ℕ`, and `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`,
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, and every smooth-residue fiber `D c` (`c ∈ B.image σ`)
satisfies `L₀ ≤ (D c + D c).card`, then `L₀ * (B.card * B.card) ≤ 4 * (B + B).card * (B * B).card`. -/
theorem mul_card_sq_le_four_mul_card_add_mul_card_mul_of_smooth_mod
    (B : Finset ℕ) (p m k L₀ : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k))
    (hL₀ : ∀ c ∈ B.image (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))),
      L₀ ≤ ((B.filter (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k)) = c)) +
        (B.filter (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k)) = c))).card) :
    L₀ * (B.card * B.card) ≤ 4 * (B + B).card * (B * B).card := by
  let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
  let I := B.image σ
  have h1 := card_sq_le_four_mul_card_image_smooth_mod_mul_card_mul B p m k hp hp2 hk hB hB_lt
  have h2 := mul_card_image_smooth_mod_le_card_add B p m k L₀ hp hp2 hk hB hL₀
  change B.card * B.card ≤ I.card * (4 * (B * B).card) at h1
  change L₀ * I.card ≤ (B + B).card at h2
  calc
    L₀ * (B.card * B.card) ≤ L₀ * (I.card * (4 * (B * B).card)) := Nat.mul_le_mul_left L₀ h1
    _ = 4 * (L₀ * I.card) * (B * B).card := by ring
    _ ≤ 4 * (B + B).card * (B * B).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2)

/-- Two-Scale Smooth-Residue Image Submultiplicativity: for any `B : Finset ℕ`, `p m s k : ℕ` with
`0 < p` and `s ≤ k`, the fine smooth-residue image count at scale `k` is at most `p ^ (k - s)` times
the coarse smooth-residue image count at scale `s`:
`(B.image σ_k).card ≤ (p ^ (k - s)) * (B.image σ_s).card`. -/
theorem card_image_smooth_mod_le_pow_sub_mul_card_image_smooth_mod
    (B : Finset ℕ) (p m s k : ℕ) (hp : 0 < p) (hsk : s ≤ k) :
    (B.image (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k)))).card ≤
      (p ^ (k - s)) *
        (B.image (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ s)))).card := by
  let σ_k : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
  let σ_s : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ s))
  let I_s := B.image σ_s
  let P := Finset.range (p ^ (k - s)) ×ˢ I_s
  have h_pow_eq : p ^ k = (p ^ s) * (p ^ (k - s)) := by
    rw [← pow_add, Nat.add_sub_of_le hsk]
  have h_sub : B.image σ_k ⊆ P.image (fun q => (q.2.1, q.2.2 + (p ^ s) * q.1)) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
    let u := x / Nat.gcd x (p ^ m)
    refine Finset.mem_image.mpr ⟨((u % (p ^ k)) / (p ^ s), σ_s x), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_image_of_mem σ_s hx⟩
      have h_lt : u % (p ^ k) < (p ^ s) * (p ^ (k - s)) := by
        rw [← h_pow_eq]
        exact Nat.mod_lt u (pow_pos hp k)
      exact Nat.div_lt_of_lt_mul h_lt
    · dsimp [σ_s, σ_k]
      ext
      · rfl
      · change (u % (p ^ s)) + (p ^ s) * ((u % (p ^ k)) / (p ^ s)) = u % (p ^ k)
        have h_mod : (u % (p ^ k)) % (p ^ s) = u % (p ^ s) := by
          rw [h_pow_eq]
          exact Nat.mod_mod_of_dvd u (dvd_mul_right (p ^ s) (p ^ (k - s)))
        have h_div := Nat.div_add_mod (u % (p ^ k)) (p ^ s)
        omega
  calc
    (B.image σ_k).card
      ≤ (P.image (fun q => (q.2.1, q.2.2 + (p ^ s) * q.1))).card := Finset.card_le_card h_sub
    _ ≤ P.card := Finset.card_image_le
    _ = (p ^ (k - s)) * I_s.card := by rw [Finset.card_product, Finset.card_range]

/-- Two-Scale Smooth-Residue Cancellation Theorem: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), `m L₀ : ℕ`, and scales `1 ≤ s ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`,
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, and every coarse smooth-residue fiber `D_s c` at scale `s`
satisfies `L₀ ≤ (D_s c + D_s c).card`, then
`L₀ * (B.card * B.card) ≤ 4 * (p ^ (k - s)) * (B + B).card * (B * B).card`. -/
theorem mul_card_sq_le_four_mul_pow_sub_mul_card_add_mul_card_mul_of_smooth_mod
    (B : Finset ℕ) (p m s k L₀ : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hs : 1 ≤ s) (hsk : s ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k))
    (hL₀ : ∀ c ∈ B.image (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ s))),
      L₀ ≤ ((B.filter (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ s)) = c)) +
        (B.filter (fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ s)) = c))).card) :
    L₀ * (B.card * B.card) ≤ 4 * (p ^ (k - s)) * (B + B).card * (B * B).card := by
  have hk : 1 ≤ k := le_trans hs hsk
  let σ_k : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
  let σ_s : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ s))
  let I_k := B.image σ_k
  let I_s := B.image σ_s
  have h1 := card_sq_le_four_mul_card_image_smooth_mod_mul_card_mul B p m k hp hp2 hk hB hB_lt
  have h_bridge := card_image_smooth_mod_le_pow_sub_mul_card_image_smooth_mod B p m s k hp.pos hsk
  have h2 := mul_card_image_smooth_mod_le_card_add B p m s L₀ hp hp2 hs hB hL₀
  change B.card * B.card ≤ I_k.card * (4 * (B * B).card) at h1
  change I_k.card ≤ (p ^ (k - s)) * I_s.card at h_bridge
  change L₀ * I_s.card ≤ (B + B).card at h2
  calc
    L₀ * (B.card * B.card) ≤ L₀ * (I_k.card * (4 * (B * B).card)) := Nat.mul_le_mul_left L₀ h1
    _ ≤ L₀ * (((p ^ (k - s)) * I_s.card) * (4 * (B * B).card)) :=
      Nat.mul_le_mul_left L₀ (Nat.mul_le_mul_right _ h_bridge)
    _ = 4 * (p ^ (k - s)) * (L₀ * I_s.card) * (B * B).card := by ring
    _ ≤ 4 * (p ^ (k - s)) * (B + B).card * (B * B).card :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (4 * (p ^ (k - s))) h2)

/-- Polymorphic Heavy-Fiber Pair Lower Bound: for any `{α : Type*} [DecidableEq α]`, `B : Finset ℕ`,
`σ : ℕ → α`, and `K : ℕ`, if every `x ∈ B` lies in a `σ`-fiber of size at least `K`
(`K ≤ (B.filter (fun y => σ y = σ x)).card`), then
`K * B.card ≤ ((B ×ˢ B).filter (fun q => σ q.1 = σ q.2)).card`. -/
theorem mul_card_le_card_filter_eq_of_forall_le_card_filter
    {α : Type*} [DecidableEq α] (B : Finset ℕ) (σ : ℕ → α) (K : ℕ)
    (hK : ∀ x ∈ B, K ≤ (B.filter (fun y => σ y = σ x)).card) :
    K * B.card ≤ ((B ×ˢ B).filter (fun q => σ q.1 = σ q.2)).card := by
  let P := (B ×ˢ B).filter (fun q => σ q.1 = σ q.2)
  have h_sum_le : ∑ x ∈ B, K ≤ ∑ x ∈ B, (B.filter (fun y => σ y = σ x)).card :=
    Finset.sum_le_sum hK
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h_sum_le
  have h_eq : ∑ x ∈ B, (B.filter (fun y => σ y = σ x)).card = P.card := by
    have h_part : P = B.biUnion (fun x => (B.filter (fun y => σ y = σ x)).image (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hσ⟩
        exact ⟨x, hx, y, ⟨hy, hσ.symm⟩, rfl, rfl⟩
      · rintro ⟨x', hx', y', ⟨hy', hσ⟩, rfl, rfl⟩
        exact ⟨⟨hx', hy'⟩, hσ.symm⟩
    have h_disj : Set.PairwiseDisjoint (B : Set ℕ)
        (fun x => (B.filter (fun y => σ y = σ x)).image (fun y => (x, y))) := by
      intro x₁ _ x₂ _ hne
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => hne ?_
      rcases Finset.mem_image.mp hq₁ with ⟨y₁, _, h₁⟩
      rcases Finset.mem_image.mp hq₂ with ⟨y₂, _, h₂⟩
      exact (Prod.ext_iff.mp (h₁.trans h₂.symm)).1
    rw [h_part, Finset.card_biUnion h_disj]
    refine Finset.sum_congr rfl fun x _ => ?_
    symm
    refine Finset.card_image_of_injOn fun y₁ _ y₂ _ heq => ?_
    exact (Prod.ext_iff.mp heq).2
  rwa [h_eq] at h_sum_le

/-- Heavy Smooth-Residue Fiber Multiplicative Concentration Bound: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), `m k K : ℕ` with `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`,
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, and every `x ∈ B` lies in a smooth-residue fiber
of size at least `K` (`K ≤ (B.filter (fun y => σ y = σ x)).card`), then
`K * B.card ≤ 4 * (B * B).card` (with zero `p ^ k` or valuation-count factor). -/
theorem mul_card_le_four_mul_card_mul_of_smooth_mod_fiber_ge
    (B : Finset ℕ) (p m k K : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k))
    (hK : ∀ x ∈ B, K ≤ (B.filter (fun y =>
      (Nat.gcd y (p ^ m), (y / Nat.gcd y (p ^ m)) % (p ^ k)) =
        (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k)))).card) :
    K * B.card ≤ 4 * (B * B).card := by
  let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
  have h1 := mul_card_le_card_filter_eq_of_forall_le_card_filter B σ K hK
  have h2 := card_filter_smooth_mod_eq_le_four_mul_card_mul B p m k hp hp2 hk hB hB_lt
  exact h1.trans h2

/-- Smooth-Residue Heavy/Light Split Theorem: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), and `m k K : ℕ` with `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then for
`σ x = (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))` and the light subset
`B_light = B.filter (fun x => (B.filter (fun y => σ y = σ x)).card ≤ K)`,
every `σ`-fiber of `B_light` has cardinality at most `K` and the complementary heavy subset satisfies
`K * (B.card - B_light.card) ≤ 4 * (B * B).card`. -/
theorem mul_sub_card_light_le_four_mul_card_mul_of_smooth_mod
    (B : Finset ℕ) (p m k K : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
    let B_light := B.filter (fun x => (B.filter (fun y => σ y = σ x)).card ≤ K)
    (∀ c, (B_light.filter (fun x => σ x = c)).card ≤ K) ∧
      K * (B.card - B_light.card) ≤ 4 * (B * B).card := by
  intro σ B_light
  let B_heavy := B.filter (fun x => ¬((B.filter (fun y => σ y = σ x)).card ≤ K))
  refine ⟨?_, ?_⟩
  · intro c
    let F := B_light.filter (fun x => σ x = c)
    change F.card ≤ K
    rcases F.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, Finset.card_empty]
      exact Nat.zero_le K
    · rcases Finset.mem_filter.mp hx₀ with ⟨hx₀_light, hσ₀⟩
      have hx₀_le : (B.filter (fun y => σ y = σ x₀)).card ≤ K :=
        (Finset.mem_filter.mp hx₀_light).2
      have h_sub : F ⊆ B.filter (fun y => σ y = σ x₀) := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hy_light, hσy⟩
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy_light).1, hσy.trans hσ₀.symm⟩
      exact (Finset.card_le_card h_sub).trans hx₀_le
  · have h_part : B_light.card + B_heavy.card = B.card :=
      Finset.card_filter_add_card_filter_not _
    have h_sub_eq : B.card - B_light.card = B_heavy.card := by omega
    rw [h_sub_eq]
    have hB_heavy : ∀ x ∈ B_heavy, 0 < x ∧ x < 2 ^ m :=
      fun x hx => hB x (Finset.mem_filter.mp hx).1
    have hB_heavy_lt : ∀ x ∈ B_heavy, ∀ y ∈ B_heavy, x + y < (p ^ k) * (p ^ k) :=
      fun x hx y hy => hB_lt x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    have hK_heavy : ∀ x ∈ B_heavy, K ≤ (B_heavy.filter (fun y => σ y = σ x)).card := by
      intro x hx
      have hx_gt : ¬((B.filter (fun y => σ y = σ x)).card ≤ K) := (Finset.mem_filter.mp hx).2
      have hx_le : K ≤ (B.filter (fun y => σ y = σ x)).card := by omega
      have h_eq : B.filter (fun y => σ y = σ x) = B_heavy.filter (fun y => σ y = σ x) := by
        ext y
        simp only [B_heavy, Finset.mem_filter]
        constructor
        · rintro ⟨hyB, hσyx⟩
          have h_f_eq : B.filter (fun z => σ z = σ y) = B.filter (fun z => σ z = σ x) := by
            ext z
            simp only [Finset.mem_filter, hσyx]
          refine ⟨⟨hyB, ?_⟩, hσyx⟩
          rwa [h_f_eq]
        · rintro ⟨⟨hyB, _⟩, hσyx⟩
          exact ⟨hyB, hσyx⟩
      rwa [← h_eq]
    have h_heavy_bound := mul_card_le_four_mul_card_mul_of_smooth_mod_fiber_ge
      B_heavy p m k K hp hp2 hk hB_heavy hB_heavy_lt hK_heavy
    have h_mul_sub : B_heavy * B_heavy ⊆ B * B :=
      Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact h_heavy_bound.trans (Nat.mul_le_mul_left 4 (Finset.card_le_card h_mul_sub))

/-- Unconditional Heavy/Light Prime-Chain Decomposition Theorem: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), and `m K : ℕ`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and
`∀ x ∈ B, ∀ y ∈ B, x + y < p * p`, then there exists `B_light ⊆ B` such that simultaneously:
1. `K * (B.card - B_light.card) ≤ 4 * (B * B).card`, and
2. `B_light.card * B_light.card ≤ 4 * p * (B * B).card + 2 * K * (B + B).card`
(with zero slice-size or valuation-count assumptions on `B`). -/
theorem exists_light_subset_of_prime_sq_gt_add
    (B : Finset ℕ) (p m K : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < p * p) :
    ∃ B_light ⊆ B,
      K * (B.card - B_light.card) ≤ 4 * (B * B).card ∧
      B_light.card * B_light.card ≤ 4 * p * (B * B).card + 2 * K * (B + B).card := by
  have hB_lt1 : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ 1) * (p ^ 1) := by
    intro x hx y hy
    simpa [pow_one] using hB_lt x hx y hy
  let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ 1))
  let B_light := B.filter (fun x => (B.filter (fun y => σ y = σ x)).card ≤ K)
  have h_split := mul_sub_card_light_le_four_mul_card_mul_of_smooth_mod
    B p m 1 K hp hp2 le_rfl hB hB_lt1
  rcases h_split with ⟨h_light_fib, h_heavy_bound⟩
  refine ⟨B_light, Finset.filter_subset _ _, h_heavy_bound, ?_⟩
  have hB_light : ∀ x ∈ B_light, 0 < x ∧ x < 2 ^ m :=
    fun x hx => hB x (Finset.mem_filter.mp hx).1
  have hB_light_lt : ∀ x ∈ B_light, ∀ y ∈ B_light, x + y < (p ^ 1) * (p ^ 1) :=
    fun x hx y hy => hB_lt1 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  have h_gcd_eq : ∀ i < m, ∀ x ∈ B_light, p ^ i ∣ x → ¬(p ^ (i + 1) ∣ x) →
      Nat.gcd x (p ^ m) = p ^ i := by
    intro i hi x _ h_dvd_i h_ndvd_succ
    have hg_dvd_pm : Nat.gcd x (p ^ m) ∣ p ^ m := Nat.gcd_dvd_right x (p ^ m)
    rcases (Nat.dvd_prime_pow hp).mp hg_dvd_pm with ⟨j, _, hg_eq⟩
    have hpi_dvd_g : p ^ i ∣ Nat.gcd x (p ^ m) :=
      Nat.dvd_gcd h_dvd_i (pow_dvd_pow p (Nat.le_of_lt hi))
    rw [hg_eq] at hpi_dvd_g
    have hi_le_j : i ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpi_dvd_g
    have hj_le_i : j ≤ i := by
      by_contra h_gt
      have hi1_le_j : i + 1 ≤ j := by omega
      have h_dvd_g : p ^ (i + 1) ∣ Nat.gcd x (p ^ m) := by
        rw [hg_eq]
        exact pow_dvd_pow p hi1_le_j
      exact h_ndvd_succ (dvd_trans h_dvd_g (Nat.gcd_dvd_left x (p ^ m)))
    have hij : j = i := le_antisymm hj_le_i hi_le_j
    rw [hg_eq, hij]
  have hK_light : ∀ i < m, (B_light.filter (fun y => p ^ (i + 1) ∣ y)).Nonempty →
      ∀ c < p ^ (i + 1),
        ((B_light.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).filter
          (fun x => x % (p ^ (i + 1)) = c)).card ≤ K := by
    intro i hi _ c _
    let S := (B_light.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).filter
      (fun x => x % (p ^ (i + 1)) = c)
    change S.card ≤ K
    rcases S.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, Finset.card_empty]
      exact Nat.zero_le K
    · rcases Finset.mem_filter.mp hx₀ with ⟨hx₀_L, hx₀_mod⟩
      rcases Finset.mem_filter.mp hx₀_L with ⟨hx₀_B, hx₀_dvd, hx₀_ndvd⟩
      have hg₀ : Nat.gcd x₀ (p ^ m) = p ^ i := h_gcd_eq i hi x₀ hx₀_B hx₀_dvd hx₀_ndvd
      have h_sub : S ⊆ B_light.filter (fun x => σ x = σ x₀) := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hx_L, hx_mod⟩
        rcases Finset.mem_filter.mp hx_L with ⟨hx_B, hx_dvd, hx_ndvd⟩
        have hg : Nat.gcd x (p ^ m) = p ^ i := h_gcd_eq i hi x hx_B hx_dvd hx_ndvd
        refine Finset.mem_filter.mpr ⟨hx_B, ?_⟩
        dsimp [σ]
        rw [hg, hg₀, pow_one]
        ext
        · rfl
        · have h_mod_x : x % (p ^ (i + 1)) = (p ^ i) * ((x / (p ^ i)) % p) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hx_dvd, pow_succ]
            exact Nat.mul_mod_mul_left (p ^ i) (x / (p ^ i)) p
          have h_mod_x₀ : x₀ % (p ^ (i + 1)) = (p ^ i) * ((x₀ / (p ^ i)) % p) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hx₀_dvd, pow_succ]
            exact Nat.mul_mod_mul_left (p ^ i) (x₀ / (p ^ i)) p
          have h_eq_mul : (p ^ i) * ((x / (p ^ i)) % p) = (p ^ i) * ((x₀ / (p ^ i)) % p) := by
            rw [← h_mod_x, ← h_mod_x₀, hx_mod, hx₀_mod]
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) h_eq_mul
      exact (Finset.card_le_card h_sub).trans (h_light_fib (σ x₀))
  have h_chain := card_sq_le_four_mul_pow_mul_card_mul_add_two_mul_card_add_of_prime_chain
    B_light p m 1 K hp hp2 le_rfl hB_light hB_light_lt hK_light
  rw [pow_one] at h_chain
  have h_mul_sub : B_light * B_light ⊆ B * B :=
    Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h_add_sub : B_light + B_light ⊆ B + B :=
    Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  exact h_chain.trans (Nat.add_le_add
    (Nat.mul_le_mul_left (4 * p) (Finset.card_le_card h_mul_sub))
    (Nat.mul_le_mul_left (2 * K) (Finset.card_le_card h_add_sub)))

/-- Unconditional Heavy/Light Sum-Product Dichotomy Theorem: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), and `m K : ℕ`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and
`∀ x ∈ B, ∀ y ∈ B, x + y < p * p`, then for every threshold `K : ℕ`, either
`K * B.card ≤ 8 * (B * B).card` or
`B.card * B.card ≤ 16 * p * (B * B).card + 8 * K * (B + B).card`. -/
theorem mul_card_le_or_card_sq_le_of_prime_sq_gt_add
    (B : Finset ℕ) (p m K : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < p * p) :
    K * B.card ≤ 8 * (B * B).card ∨
      B.card * B.card ≤ 16 * p * (B * B).card + 8 * K * (B + B).card := by
  rcases exists_light_subset_of_prime_sq_gt_add B p m K hp hp2 hB hB_lt with
    ⟨B_light, h_sub, h_heavy, h_light⟩
  have h_le_card : B_light.card ≤ B.card := Finset.card_le_card h_sub
  rcases le_total B.card (2 * (B.card - B_light.card)) with h_case1 | h_case2
  · left
    calc
      K * B.card ≤ K * (2 * (B.card - B_light.card)) := Nat.mul_le_mul_left K h_case1
      _ = 2 * (K * (B.card - B_light.card)) := by ring
      _ ≤ 2 * (4 * (B * B).card) := Nat.mul_le_mul_left 2 h_heavy
      _ = 8 * (B * B).card := by ring
  · right
    have h_le_2light : B.card ≤ 2 * B_light.card := by omega
    calc
      B.card * B.card ≤ (2 * B_light.card) * (2 * B_light.card) :=
        Nat.mul_le_mul h_le_2light h_le_2light
      _ = 4 * (B_light.card * B_light.card) := by ring
      _ ≤ 4 * (4 * p * (B * B).card + 2 * K * (B + B).card) := Nat.mul_le_mul_left 4 h_light
      _ = 16 * p * (B * B).card + 8 * K * (B + B).card := by ring

/-- Optimal-Threshold Cubic Sum-Product Theorem: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), and `m : ℕ`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and
`∀ x ∈ B, ∀ y ∈ B, x + y < p * p`, then
`B.card * B.card * B.card ≤ 16 * p * B.card * (B * B).card + 64 * (B + B).card * (B * B).card + 8 * B.card * (B + B).card`
(eliminating the threshold parameter `K` via `K = (8 * (B * B).card) / B.card + 1`). -/
theorem card_cube_le_of_prime_sq_gt_add
    (B : Finset ℕ) (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < p * p) :
    B.card * B.card * B.card ≤
      16 * p * B.card * (B * B).card +
        64 * (B + B).card * (B * B).card +
        8 * B.card * (B + B).card := by
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · rw [h0]
    simp
  · let K := (8 * (B * B).card) / B.card + 1
    have h_gt : 8 * (B * B).card < K * B.card := by
      have h1 : 8 * (B * B).card < B.card * K := Nat.lt_mul_div_succ (8 * (B * B).card) hpos
      rw [mul_comm B.card K] at h1
      exact h1
    rcases mul_card_le_or_card_sq_le_of_prime_sq_gt_add B p m K hp hp2 hB hB_lt with h_absurd | h_sq
    · omega
    · have h_KB : K * B.card ≤ 8 * (B * B).card + B.card := by
        dsimp [K]
        rw [add_one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self (8 * (B * B).card) B.card) B.card
      calc
        B.card * B.card * B.card
          ≤ (16 * p * (B * B).card + 8 * K * (B + B).card) * B.card :=
            Nat.mul_le_mul_right B.card h_sq
        _ = 16 * p * B.card * (B * B).card + 8 * (K * B.card) * (B + B).card := by ring
        _ ≤ 16 * p * B.card * (B * B).card + 8 * (8 * (B * B).card + B.card) * (B + B).card :=
          Nat.add_le_add_left (Nat.mul_le_mul_right (B + B).card (Nat.mul_le_mul_left 8 h_KB)) _
        _ = 16 * p * B.card * (B * B).card +
              64 * (B + B).card * (B * B).card +
              8 * B.card * (B + B).card := by ring

/-- Scale-`k` Lookahead Ultrametric Sumset Inequality: for any `W : Finset ℕ`, prime `p`, and
`m k K : ℕ` with `1 ≤ k`, if `∀ x ∈ W, 0 < x ∧ x < 2 ^ m` and every `σ_k`-fiber of `W` has
cardinality at most `K` (`σ_k x = (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))`), then
for `L i = W.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))` and
`Y_k i = W.filter (fun y => p ^ (i + k) ∣ y)`, we have
`∑ i ∈ Finset.range m, (L i).card * (Y_k i).card ≤ K * (W + W).card` (with zero `p ^ k` factor). -/
theorem sum_mul_card_lookahead_le_mul_card_add_of_smooth_mod_le
    (W : Finset ℕ) (p m k K : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (_hW : ∀ x ∈ W, 0 < x ∧ x < 2 ^ m)
    (hK : ∀ c, (W.filter (fun x =>
      (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k)) = c)).card ≤ K) :
    ∑ i ∈ Finset.range m,
      (W.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).card *
        (W.filter (fun y => p ^ (i + k) ∣ y)).card ≤ K * (W + W).card := by
  let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
  let L : ℕ → Finset ℕ := fun i => W.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))
  let Y_k : ℕ → Finset ℕ := fun i => W.filter (fun y => p ^ (i + k) ∣ y)
  let S : ℕ → Finset ℕ := fun i => L i + Y_k i
  have h_gcd_eq : ∀ i < m, ∀ x ∈ W, p ^ i ∣ x → ¬(p ^ (i + 1) ∣ x) →
      Nat.gcd x (p ^ m) = p ^ i := by
    intro i hi x _ h_dvd_i h_ndvd_succ
    have hg_dvd_pm : Nat.gcd x (p ^ m) ∣ p ^ m := Nat.gcd_dvd_right x (p ^ m)
    rcases (Nat.dvd_prime_pow hp).mp hg_dvd_pm with ⟨j, _, hg_eq⟩
    have hpi_dvd_g : p ^ i ∣ Nat.gcd x (p ^ m) :=
      Nat.dvd_gcd h_dvd_i (pow_dvd_pow p (Nat.le_of_lt hi))
    rw [hg_eq] at hpi_dvd_g
    have hi_le_j : i ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpi_dvd_g
    have hj_le_i : j ≤ i := by
      by_contra h_gt
      have hi1_le_j : i + 1 ≤ j := by omega
      have h_dvd_g : p ^ (i + 1) ∣ Nat.gcd x (p ^ m) := by
        rw [hg_eq]
        exact pow_dvd_pow p hi1_le_j
      exact h_ndvd_succ (dvd_trans h_dvd_g (Nat.gcd_dvd_left x (p ^ m)))
    have hij : j = i := le_antisymm hj_le_i hi_le_j
    rw [hg_eq, hij]
  have h_S_val : ∀ i, ∀ z ∈ S i, p ^ i ∣ z ∧ ¬(p ^ (i + 1) ∣ z) := by
    intro i z hz
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases Finset.mem_filter.mp hx with ⟨_, hx_dvd, hx_ndvd⟩
    have hy_dvd_ik : p ^ (i + k) ∣ y := (Finset.mem_filter.mp hy).2
    have hy_dvd_i1 : p ^ (i + 1) ∣ y :=
      dvd_trans (pow_dvd_pow p (by omega : i + 1 ≤ i + k)) hy_dvd_ik
    have hy_dvd_i : p ^ i ∣ y :=
      dvd_trans (pow_dvd_pow p (Nat.le_succ i)) hy_dvd_i1
    refine ⟨Nat.dvd_add hx_dvd hy_dvd_i, fun h_sum => ?_⟩
    exact hx_ndvd ((Nat.dvd_add_iff_left hy_dvd_i1).mpr h_sum)
  have h_disj_S : Set.PairwiseDisjoint (Finset.range m : Set ℕ) S := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
    rcases h_S_val i₁ z hz₁ with ⟨hd₁, hnd₁⟩
    rcases h_S_val i₂ z hz₂ with ⟨hd₂, hnd₂⟩
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exfalso
      exact hnd₁ (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) hd₂)
    · rfl
    · exfalso
      exact hnd₂ (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hgt)) hd₁)
  have h_sum_S_le : ∑ i ∈ Finset.range m, (S i).card ≤ (W + W).card := by
    rw [← Finset.card_biUnion h_disj_S]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    exact Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzi
  have h_step : ∀ i ∈ Finset.range m, (L i).card * (Y_k i).card ≤ K * (S i).card := by
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    rcases (Y_k i).eq_empty_or_nonempty with hemp | _
    · rw [hemp, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
    · have hMik_pos : 0 < p ^ (i + k) := pow_pos hp.pos (i + k)
      let X_c : ℕ → Finset ℕ := fun c => (L i).filter (fun x => x % (p ^ (i + k)) = c)
      have h_part := sum_card_filter_mod_eq (L i) (p ^ (i + k)) hMik_pos
      have hY_mod : ∀ y ∈ Y_k i, y % (p ^ (i + k)) = 0 % (p ^ (i + k)) := by
        intro y hy
        rw [Nat.zero_mod]
        exact Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hy).2
      have h_disj_add := sum_card_add_ge_of_mod_eq_right (L i) (Y_k i) (p ^ (i + k)) 0 hY_mod
      have h_slice : ∀ c ∈ Finset.range (p ^ (i + k)),
          (X_c c).card * (Y_k i).card ≤ K * (X_c c + Y_k i).card := by
        intro c _
        rcases (X_c c).eq_empty_or_nonempty with hX_emp | ⟨x₀, hx₀⟩
        · rw [hX_emp, Finset.card_empty, Nat.zero_mul]
          exact Nat.zero_le _
        · have h_sub_Y : (Y_k i).image (fun y => x₀ + y) ⊆ X_c c + Y_k i := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
            exact Finset.add_mem_add hx₀ hy
          have h_inj_Y : Set.InjOn (fun y => x₀ + y) (Y_k i : Set ℕ) := by
            intro y₁ _ y₂ _ heq
            dsimp at heq
            omega
          have hY_le : (Y_k i).card ≤ (X_c c + Y_k i).card := by
            rw [← Finset.card_image_of_injOn h_inj_Y]
            exact Finset.card_le_card h_sub_Y
          rcases Finset.mem_filter.mp hx₀ with ⟨hx₀_L, hx₀_mod⟩
          rcases Finset.mem_filter.mp hx₀_L with ⟨hx₀_W, hx₀_dvd, hx₀_ndvd⟩
          have hg₀ : Nat.gcd x₀ (p ^ m) = p ^ i := h_gcd_eq i hi_lt x₀ hx₀_W hx₀_dvd hx₀_ndvd
          have hXc_le : (X_c c).card ≤ K := by
            have h_sub_σ : X_c c ⊆ W.filter (fun x => σ x = σ x₀) := by
              intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hx_L, hx_mod⟩
              rcases Finset.mem_filter.mp hx_L with ⟨hx_W, hx_dvd, hx_ndvd⟩
              have hg : Nat.gcd x (p ^ m) = p ^ i := h_gcd_eq i hi_lt x hx_W hx_dvd hx_ndvd
              refine Finset.mem_filter.mpr ⟨hx_W, ?_⟩
              dsimp [σ]
              rw [hg, hg₀]
              ext
              · rfl
              · have h_mod_x : x % (p ^ (i + k)) = (p ^ i) * ((x / (p ^ i)) % (p ^ k)) := by
                  conv_lhs => rw [← Nat.mul_div_cancel' hx_dvd, pow_add]
                  exact Nat.mul_mod_mul_left (p ^ i) (x / (p ^ i)) (p ^ k)
                have h_mod_x₀ : x₀ % (p ^ (i + k)) = (p ^ i) * ((x₀ / (p ^ i)) % (p ^ k)) := by
                  conv_lhs => rw [← Nat.mul_div_cancel' hx₀_dvd, pow_add]
                  exact Nat.mul_mod_mul_left (p ^ i) (x₀ / (p ^ i)) (p ^ k)
                have h_eq_mul : (p ^ i) * ((x / (p ^ i)) % (p ^ k)) =
                    (p ^ i) * ((x₀ / (p ^ i)) % (p ^ k)) := by
                  rw [← h_mod_x, ← h_mod_x₀, hx_mod, hx₀_mod]
                exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) h_eq_mul
            exact (Finset.card_le_card h_sub_σ).trans (hK (σ x₀))
          exact Nat.mul_le_mul hXc_le hY_le
      calc
        (L i).card * (Y_k i).card
          = (∑ c ∈ Finset.range (p ^ (i + k)), (X_c c).card) * (Y_k i).card := by rw [← h_part]
        _ = ∑ c ∈ Finset.range (p ^ (i + k)), (X_c c).card * (Y_k i).card := Finset.sum_mul _ _ _
        _ ≤ ∑ c ∈ Finset.range (p ^ (i + k)), K * (X_c c + Y_k i).card := Finset.sum_le_sum h_slice
        _ = K * ∑ c ∈ Finset.range (p ^ (i + k)), (X_c c + Y_k i).card := (Finset.mul_sum _ _ _).symm
        _ ≤ K * (S i).card := Nat.mul_le_mul_left K h_disj_add
  calc
    ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card
      ≤ ∑ i ∈ Finset.range m, K * (S i).card := Finset.sum_le_sum h_step
    _ = K * ∑ i ∈ Finset.range m, (S i).card := (Finset.mul_sum _ _ _).symm
    _ ≤ K * (W + W).card := Nat.mul_le_mul_left K h_sum_S_le

/-- Banded Valuation-Layer & Lookahead Decomposition Inequality: for any `W : Finset ℕ`, prime `p`,
and `m k : ℕ` with `1 ≤ k`, if `∀ x ∈ W, 0 < x ∧ x < 2 ^ m`, then for
`L i = W.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))` and
`Y_k i = W.filter (fun y => p ^ (i + k) ∣ y)`, we have
`W.card * W.card ≤ (2 * k - 1) * ∑ i ∈ Finset.range m, (L i).card * (L i).card + 2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card`. -/
theorem card_sq_le_mul_sum_card_sq_add_two_mul_sum_lookahead
    (W : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hW : ∀ x ∈ W, 0 < x ∧ x < 2 ^ m) :
    let L : ℕ → Finset ℕ := fun i => W.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))
    let Y_k : ℕ → Finset ℕ := fun i => W.filter (fun y => p ^ (i + k) ∣ y)
    W.card * W.card ≤
      (2 * k - 1) * ∑ i ∈ Finset.range m, (L i).card * (L i).card +
        2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card := by
  intro L Y_k
  let Y : ℕ → Finset ℕ := fun i => W.filter (fun y => p ^ i ∣ y)
  have hY_split : ∀ i, (Y i).card = (L i).card + (Y (i + 1)).card := by
    intro i
    have h_disj : Disjoint (L i) (Y (i + 1)) := by
      refine Finset.disjoint_left.mpr fun x hxL hxY => ?_
      exact (Finset.mem_filter.mp hxL).2.2 (Finset.mem_filter.mp hxY).2
    have h_union : L i ∪ Y (i + 1) = Y i := by
      ext x
      simp only [L, Y, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hxW, h1, _⟩ | ⟨hxW, h2⟩)
        · exact ⟨hxW, h1⟩
        · exact ⟨hxW, dvd_trans (pow_dvd_pow p (Nat.le_succ i)) h2⟩
      · rintro ⟨hxW, h1⟩
        by_cases h2 : p ^ (i + 1) ∣ x
        · exact Or.inr ⟨hxW, h2⟩
        · exact Or.inl ⟨hxW, h1, h2⟩
    rw [← h_union, Finset.card_union_of_disjoint h_disj]
  have h_Wn : ∀ n ≥ m, ∀ x ∈ W, ¬(p ^ n ∣ x) := by
    intro n hn x hx hdvd
    have hx_pos : 0 < x := (hW x hx).1
    have hx_lt : x < 2 ^ m := (hW x hx).2
    have h2_le_p : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
    have hpm_le_pn : p ^ m ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn
    have hpn_le_x : p ^ n ≤ x := Nat.le_of_dvd hx_pos hdvd
    omega
  have hL_zero : ∀ n ≥ m, (L n).card = 0 := by
    intro n hn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx h_and
    exact h_Wn n hn x hx h_and.1
  have h_sq_chain : ∀ n ≤ m,
      (Y 0).card * (Y 0).card =
        ∑ i ∈ Finset.range n, (L i).card * (L i).card +
          2 * ∑ i ∈ Finset.range n, (L i).card * (Y (i + 1)).card +
          (Y n).card * (Y n).card := by
    intro n _
    induction' n with n ih
    · simp
    · have hYn := hY_split n
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega), hYn]
      ring
  have hY0 : Y 0 = W := by
    ext x
    simp only [Y, pow_zero, one_dvd, Finset.mem_filter, and_true]
  have hYm : (Y m).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact h_Wn m le_rfl
  have hW_sq := h_sq_chain m le_rfl
  rw [hY0, hYm, Nat.mul_zero, Nat.add_zero] at hW_sq
  have hY_band : ∀ d i, (Y i).card =
      ∑ s ∈ Finset.range d, (L (i + s)).card + (Y (i + d)).card := by
    intro d
    induction' d with d ih
    · intro i
      simp
    · intro i
      rw [ih i, Finset.sum_range_succ, ← Nat.add_assoc, hY_split (i + d)]
      ring
  let f : ℕ → ℕ := fun i => (L i).card * (L i).card
  have hf_zero : ∀ n ≥ m, f n = 0 := by
    intro n hn
    dsimp [f]
    rw [hL_zero n hn, Nat.mul_zero]
  have h_shift : ∀ a, ∑ i ∈ Finset.range m, f (i + a) ≤ ∑ i ∈ Finset.range m, f i := by
    intro a
    induction' a with a ih
    · simp
    · have h1 := Finset.sum_range_succ (fun i => f (i + a)) m
      have h2 := Finset.sum_range_succ' (fun i => f (i + a)) m
      have hfm : f (m + a) = 0 := hf_zero (m + a) (by omega)
      have h_eq : ∑ i ∈ Finset.range m, f (i + (a + 1)) =
          ∑ i ∈ Finset.range m, f (i + 1 + a) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring_nf
      omega
  have h_pair_bound : ∀ a,
      2 * ∑ i ∈ Finset.range m, (L i).card * (L (i + a)).card ≤
        2 * ∑ i ∈ Finset.range m, f i := by
    intro a
    have h_pt : ∀ i ∈ Finset.range m,
        2 * ((L i).card * (L (i + a)).card) ≤ f i + f (i + a) := by
      intro i _
      dsimp [f]
      have h_sq : ((L i).card - (L (i + a)).card) * ((L i).card - (L (i + a)).card) ≥ 0 :=
        Nat.zero_le _
      rcases le_total (L i).card (L (i + a)).card with hle | hle
      · have h_sub : (L (i + a)).card - (L i).card ≥ 0 := Nat.zero_le _
        nlinarith [Nat.sub_add_cancel hle]
      · nlinarith [Nat.sub_add_cancel hle]
    calc
      2 * ∑ i ∈ Finset.range m, (L i).card * (L (i + a)).card
        = ∑ i ∈ Finset.range m, 2 * ((L i).card * (L (i + a)).card) := Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range m, (f i + f (i + a)) := Finset.sum_le_sum h_pt
      _ = ∑ i ∈ Finset.range m, f i + ∑ i ∈ Finset.range m, f (i + a) := Finset.sum_add_distrib
      _ ≤ ∑ i ∈ Finset.range m, f i + ∑ i ∈ Finset.range m, f i :=
        Nat.add_le_add_left (h_shift a) _
      _ = 2 * ∑ i ∈ Finset.range m, f i := ( two_mul _ ).symm
  have h_sum_Y1 : ∀ i ∈ Finset.range m,
      2 * ((L i).card * (Y (i + 1)).card) =
        ∑ s ∈ Finset.range (k - 1), 2 * ((L i).card * (L (i + (s + 1))).card) +
          2 * ((L i).card * (Y_k i).card) := by
    intro i _
    have h_yb := hY_band (k - 1) (i + 1)
    have h_ik : i + 1 + (k - 1) = i + k := by omega
    rw [h_ik] at h_yb
    have h_sum_eq : ∑ s ∈ Finset.range (k - 1), (L (i + 1 + s)).card =
        ∑ s ∈ Finset.range (k - 1), (L (i + (s + 1))).card := by
      refine Finset.sum_congr rfl fun s _ => ?_
      ring_nf
    rw [h_sum_eq] at h_yb
    have h_yk_eq : Y (i + k) = Y_k i := rfl
    rw [h_yk_eq] at h_yb
    rw [h_yb, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  have h_total_Y1 :
      2 * ∑ i ∈ Finset.range m, (L i).card * (Y (i + 1)).card ≤
        2 * (k - 1) * ∑ i ∈ Finset.range m, f i +
          2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card := by
    calc
      2 * ∑ i ∈ Finset.range m, (L i).card * (Y (i + 1)).card
        = ∑ i ∈ Finset.range m, 2 * ((L i).card * (Y (i + 1)).card) := Finset.mul_sum _ _ _
      _ = ∑ i ∈ Finset.range m,
            (∑ s ∈ Finset.range (k - 1), 2 * ((L i).card * (L (i + (s + 1))).card) +
              2 * ((L i).card * (Y_k i).card)) := Finset.sum_congr rfl h_sum_Y1
      _ = (∑ i ∈ Finset.range m, ∑ s ∈ Finset.range (k - 1),
            2 * ((L i).card * (L (i + (s + 1))).card)) +
            2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ s ∈ Finset.range (k - 1),
            2 * ∑ i ∈ Finset.range m, (L i).card * (L (i + (s + 1))).card) +
            2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ _s ∈ Finset.range (k - 1), 2 * ∑ i ∈ Finset.range m, f i) +
            2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card := by
        refine Nat.add_le_add_right (Finset.sum_le_sum fun s _ => h_pair_bound (s + 1)) _
      _ = 2 * (k - 1) * ∑ i ∈ Finset.range m, f i +
            2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring
  change W.card * W.card ≤
    (2 * k - 1) * ∑ i ∈ Finset.range m, f i +
      2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card
  have h_1_add : 1 + 2 * (k - 1) = 2 * k - 1 := by omega
  calc
    W.card * W.card
      = ∑ i ∈ Finset.range m, f i +
          2 * ∑ i ∈ Finset.range m, (L i).card * (Y (i + 1)).card := hW_sq
    _ ≤ ∑ i ∈ Finset.range m, f i +
          (2 * (k - 1) * ∑ i ∈ Finset.range m, f i +
            2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card) :=
      Nat.add_le_add_left h_total_Y1 _
    _ = (1 + 2 * (k - 1)) * ∑ i ∈ Finset.range m, f i +
          2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card := by ring
    _ = (2 * k - 1) * ∑ i ∈ Finset.range m, f i +
          2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card := by rw [h_1_add]

/-- General Prime-Power Heavy/Light Lookahead Decomposition Theorem: for any `B : Finset ℕ`,
odd prime `p` (`p.Prime`, `p ≠ 2`), and `m k K : ℕ` with `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`
and `∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then there exists `B_light ⊆ B` such that
simultaneously:
1. `K * (B.card - B_light.card) ≤ 4 * (B * B).card` (with zero `p ^ k` or `k` factor), and
2. `B_light.card * B_light.card ≤ 4 * (2 * k - 1) * (p ^ k) * (B * B).card + 2 * K * (B + B).card`
(with zero `p ^ k` or `k` factor on `2 * K * (B + B).card`). -/
theorem exists_light_subset_of_prime_pow_sq_gt_add
    (B : Finset ℕ) (p m k K : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    ∃ B_light ⊆ B,
      K * (B.card - B_light.card) ≤ 4 * (B * B).card ∧
      B_light.card * B_light.card ≤
        4 * (2 * k - 1) * (p ^ k) * (B * B).card + 2 * K * (B + B).card := by
  let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
  let B_light := B.filter (fun x => (B.filter (fun y => σ y = σ x)).card ≤ K)
  have h_split := mul_sub_card_light_le_four_mul_card_mul_of_smooth_mod
    B p m k K hp hp2 hk hB hB_lt
  rcases h_split with ⟨h_light_fib, h_heavy_bound⟩
  refine ⟨B_light, Finset.filter_subset _ _, h_heavy_bound, ?_⟩
  have hB_light : ∀ x ∈ B_light, 0 < x ∧ x < 2 ^ m :=
    fun x hx => hB x (Finset.mem_filter.mp hx).1
  have hB_light_lt : ∀ x ∈ B_light, ∀ y ∈ B_light, x + y < (p ^ k) * (p ^ k) :=
    fun x hx y hy => hB_lt x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
  let L : ℕ → Finset ℕ := fun i => B_light.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))
  let Y_k : ℕ → Finset ℕ := fun i => B_light.filter (fun y => p ^ (i + k) ∣ y)
  have h_band := card_sq_le_mul_sum_card_sq_add_two_mul_sum_lookahead
    B_light p m k hp hk hB_light
  have h_lookahead := sum_mul_card_lookahead_le_mul_card_add_of_smooth_mod_le
    B_light p m k K hp hk hB_light h_light_fib
  have h_diag_step : ∀ i ∈ Finset.range m,
      (L i).card * (L i).card ≤ (4 * (p ^ k)) * (L i * L i).card := by
    intro i _
    have hMi_pos : 0 < p ^ i := pow_pos hp.pos i
    have hLi_prop : ∀ x ∈ L i, p ^ i ∣ x ∧ ¬(p ∣ x / (p ^ i)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨_, hd₁, hnd₂⟩
      refine ⟨hd₁, fun hp_div => hnd₂ ?_⟩
      rw [pow_succ, ← Nat.mul_div_cancel' hd₁]
      exact mul_dvd_mul_left (p ^ i) hp_div
    let U := (L i).image (fun x => x / (p ^ i))
    have hU_card : U.card = (L i).card := by
      refine Finset.card_image_of_injOn fun x₁ hx₁ x₂ hx₂ hdiv => ?_
      rw [← Nat.mul_div_cancel' (hLi_prop x₁ hx₁).1, ← Nat.mul_div_cancel' (hLi_prop x₂ hx₂).1, hdiv]
    have hU_mul_le : (U * U).card ≤ (L i * L i).card := by
      have h_inj : Set.InjOn (fun z => ((p ^ i) * (p ^ i)) * z) ((U * U : Finset ℕ) : Set ℕ) := by
        intro z₁ _ z₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hMi_pos hMi_pos) heq
      rw [← Finset.card_image_of_injOn h_inj]
      refine Finset.card_le_card fun w hw => ?_
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rcases Finset.mem_mul.mp hz with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
      have h_prod : ((p ^ i) * (p ^ i)) * ((x₁ / (p ^ i)) * (x₂ / (p ^ i))) = x₁ * x₂ := by
        calc
          ((p ^ i) * (p ^ i)) * ((x₁ / (p ^ i)) * (x₂ / (p ^ i)))
            = ((p ^ i) * (x₁ / (p ^ i))) * ((p ^ i) * (x₂ / (p ^ i))) := by ring
          _ = x₁ * x₂ := by rw [Nat.mul_div_cancel' (hLi_prop x₁ hx₁).1, Nat.mul_div_cancel' (hLi_prop x₂ hx₂).1]
      rw [h_prod]
      exact Finset.mul_mem_mul hx₁ hx₂
    have hU_ndvd : ∀ u ∈ U, ¬(p ∣ u) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      exact (hLi_prop x hx).2
    have hU_lt : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ + u₂ < (p ^ k) * (p ^ k) := by
      intro u₁ hu₁ u₂ hu₂
      rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
      exact lt_of_le_of_lt (Nat.add_le_add (Nat.div_le_self x₁ (p ^ i)) (Nat.div_le_self x₂ (p ^ i)))
        (hB_light_lt x₁ (Finset.mem_filter.mp hx₁).1 x₂ (Finset.mem_filter.mp hx₂).1)
    have h_hensel := card_sq_le_four_mul_card_image_mod_mul_card_mul_of_prime_pow
      U p k hp hp2 hk hU_ndvd hU_lt
    have h_mod_le : (U.image (fun u => u % (p ^ k))).card ≤ p ^ k := by
      have h_sub : U.image (fun u => u % (p ^ k)) ⊆ Finset.range (p ^ k) := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨u, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt u (pow_pos hp.pos k))
      simpa using Finset.card_le_card h_sub
    rw [← hU_card]
    calc
      U.card * U.card ≤ (U.image (fun u => u % (p ^ k))).card * (4 * (U * U).card) := h_hensel
      _ ≤ (p ^ k) * (4 * (L i * L i).card) :=
        Nat.mul_le_mul h_mod_le (Nat.mul_le_mul_left 4 hU_mul_le)
      _ = (4 * (p ^ k)) * (L i * L i).card := by ring
  have h_L_sub : ∀ i < m, L i ⊆ B_light.filter (fun y => Nat.gcd y (p ^ m) = p ^ i) := by
    intro i hi x hx
    rcases Finset.mem_filter.mp hx with ⟨hxB, h_dvd_i, h_ndvd_succ⟩
    refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
    have hg_dvd_pm : Nat.gcd x (p ^ m) ∣ p ^ m := Nat.gcd_dvd_right x (p ^ m)
    rcases (Nat.dvd_prime_pow hp).mp hg_dvd_pm with ⟨j, _, hg_eq⟩
    have hpi_dvd_g : p ^ i ∣ Nat.gcd x (p ^ m) :=
      Nat.dvd_gcd h_dvd_i (pow_dvd_pow p (Nat.le_of_lt hi))
    rw [hg_eq] at hpi_dvd_g
    have hi_le_j : i ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpi_dvd_g
    have hj_le_i : j ≤ i := by
      by_contra h_gt
      have hi1_le_j : i + 1 ≤ j := by omega
      have h_dvd_g : p ^ (i + 1) ∣ Nat.gcd x (p ^ m) := by
        rw [hg_eq]
        exact pow_dvd_pow p hi1_le_j
      exact h_ndvd_succ (dvd_trans h_dvd_g (Nat.gcd_dvd_left x (p ^ m)))
    have hij : j = i := le_antisymm hj_le_i hi_le_j
    rw [hg_eq, hij]
  have h_mul_disj : ∑ i ∈ Finset.range m, (L i * L i).card ≤ (B_light * B_light).card := by
    let S_mul : ℕ → Finset ℕ := fun i => L i * L i
    have h_sig : ∀ i ∈ Finset.range m, ∀ z ∈ S_mul i,
        Nat.gcd z ((p ^ m) * (p ^ m)) = (p ^ i) * (p ^ i) := by
      intro i hi z hz
      have hi_lt : i < m := Finset.mem_range.mp hi
      rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
      have hxF := h_L_sub i hi_lt hx
      have hyF := h_L_sub i hi_lt hy
      rcases Finset.mem_filter.mp hxF with ⟨hxB, hxd⟩
      rcases Finset.mem_filter.mp hyF with ⟨hyB, hyd⟩
      have hcop_x : Nat.Coprime (x / Nat.gcd x (p ^ m)) (p ^ m) :=
        coprime_div_gcd_pow_of_lt_two_pow (hB_light x hxB).1 (hB_light x hxB).2
      have hcop_y : Nat.Coprime (y / Nat.gcd y (p ^ m)) (p ^ m) :=
        coprime_div_gcd_pow_of_lt_two_pow (hB_light y hyB).1 (hB_light y hyB).2
      rw [gcd_mul_sq_eq_gcd_mul_gcd_of_coprime_div hcop_x hcop_y, hxd, hyd]
    have h_disj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) S_mul := by
      intro i₁ hi₁ i₂ hi₂ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
      have heq : (p ^ i₁) * (p ^ i₁) = (p ^ i₂) * (p ^ i₂) :=
        (h_sig i₁ hi₁ z hz₁).symm.trans (h_sig i₂ hi₂ z hz₂)
      have heq_pow : p ^ i₁ = p ^ i₂ := Nat.mul_self_inj.mp heq
      exact Nat.pow_right_injective hp.two_le heq_pow
    rw [← Finset.card_biUnion h_disj]
    refine Finset.card_le_card fun z hz => ?_
    rcases Finset.mem_biUnion.mp hz with ⟨i, _, hzi⟩
    exact Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _) hzi
  have h_sum_diag := Finset.sum_le_sum h_diag_step
  rw [← Finset.mul_sum] at h_sum_diag
  have h_mul_sub : B_light * B_light ⊆ B * B :=
    Finset.mul_subset_mul (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h_add_sub : B_light + B_light ⊆ B + B :=
    Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h_diag_bound : ∑ i ∈ Finset.range m, (L i).card * (L i).card ≤ 4 * (p ^ k) * (B * B).card :=
    h_sum_diag.trans (Nat.mul_le_mul_left (4 * (p ^ k))
      (h_mul_disj.trans (Finset.card_le_card h_mul_sub)))
  have h_look_bound : ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card ≤ K * (B + B).card :=
    h_lookahead.trans (Nat.mul_le_mul_left K (Finset.card_le_card h_add_sub))
  calc
    B_light.card * B_light.card
      ≤ (2 * k - 1) * ∑ i ∈ Finset.range m, (L i).card * (L i).card +
          2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card := h_band
    _ ≤ (2 * k - 1) * (4 * (p ^ k) * (B * B).card) + 2 * (K * (B + B).card) :=
      Nat.add_le_add (Nat.mul_le_mul_left (2 * k - 1) h_diag_bound)
        (Nat.mul_le_mul_left 2 h_look_bound)
    _ = 4 * (2 * k - 1) * (p ^ k) * (B * B).card + 2 * K * (B + B).card := by ring

/-- General Prime-Power Optimal-Threshold Cubic Sum-Product Theorem: for any `B : Finset ℕ`,
odd prime `p` (`p.Prime`, `p ≠ 2`), and `m k : ℕ` with `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`
and `∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then
`B.card * B.card * B.card ≤ 16 * (2 * k - 1) * (p ^ k) * B.card * (B * B).card + 64 * (B + B).card * (B * B).card + 8 * B.card * (B + B).card`
(with zero `p ^ k` or `k` factor on `64 * (B + B).card * (B * B).card + 8 * B.card * (B + B).card`). -/
theorem card_cube_le_of_prime_pow_sq_gt_add
    (B : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    B.card * B.card * B.card ≤
      16 * (2 * k - 1) * (p ^ k) * B.card * (B * B).card +
        64 * (B + B).card * (B * B).card +
        8 * B.card * (B + B).card := by
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · rw [h0]
    simp
  · let K := (8 * (B * B).card) / B.card + 1
    have h_gt : 8 * (B * B).card < K * B.card := by
      have h1 : 8 * (B * B).card < B.card * K := Nat.lt_mul_div_succ (8 * (B * B).card) hpos
      rw [mul_comm B.card K] at h1
      exact h1
    rcases exists_light_subset_of_prime_pow_sq_gt_add B p m k K hp hp2 hk hB hB_lt with
      ⟨B_light, h_sub, h_heavy, h_light⟩
    have h_le_card : B_light.card ≤ B.card := Finset.card_le_card h_sub
    have h_not_heavy : ¬(B.card ≤ 2 * (B.card - B_light.card)) := by
      intro h_case1
      have h_le : K * B.card ≤ 8 * (B * B).card := by
        calc
          K * B.card ≤ K * (2 * (B.card - B_light.card)) := Nat.mul_le_mul_left K h_case1
          _ = 2 * (K * (B.card - B_light.card)) := by ring
          _ ≤ 2 * (4 * (B * B).card) := Nat.mul_le_mul_left 2 h_heavy
          _ = 8 * (B * B).card := by ring
      omega
    have h_le_2light : B.card ≤ 2 * B_light.card := by omega
    have h_sq : B.card * B.card ≤
        16 * (2 * k - 1) * (p ^ k) * (B * B).card + 8 * K * (B + B).card := by
      calc
        B.card * B.card ≤ (2 * B_light.card) * (2 * B_light.card) :=
          Nat.mul_le_mul h_le_2light h_le_2light
        _ = 4 * (B_light.card * B_light.card) := by ring
        _ ≤ 4 * (4 * (2 * k - 1) * (p ^ k) * (B * B).card + 2 * K * (B + B).card) :=
          Nat.mul_le_mul_left 4 h_light
        _ = 16 * (2 * k - 1) * (p ^ k) * (B * B).card + 8 * K * (B + B).card := by ring
    have h_KB : K * B.card ≤ 8 * (B * B).card + B.card := by
      dsimp [K]
      rw [add_one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self (8 * (B * B).card) B.card) B.card
    calc
      B.card * B.card * B.card
        ≤ (16 * (2 * k - 1) * (p ^ k) * (B * B).card + 8 * K * (B + B).card) * B.card :=
          Nat.mul_le_mul_right B.card h_sq
      _ = 16 * (2 * k - 1) * (p ^ k) * B.card * (B * B).card +
            8 * (K * B.card) * (B + B).card := by ring
      _ ≤ 16 * (2 * k - 1) * (p ^ k) * B.card * (B * B).card +
            8 * (8 * (B * B).card + B.card) * (B + B).card :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (B + B).card (Nat.mul_le_mul_left 8 h_KB)) _
      _ = 16 * (2 * k - 1) * (p ^ k) * B.card * (B * B).card +
            64 * (B + B).card * (B * B).card +
            8 * B.card * (B + B).card := by ring

/-- Scale-Free Layer-Spread Quadratic Bound: for any `W : Finset ℕ`, prime `p`, and `m k K : ℕ`
with `1 ≤ k`, if `∀ x ∈ W, 0 < x ∧ x < 2 ^ m`, every `σ_k`-fiber of `W` has cardinality at most `K`,
and every valuation layer `L i = W.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))` (`i < m`)
satisfies `2 * (2 * k - 1) * (L i).card ≤ W.card`, then
`W.card * W.card ≤ 4 * K * (W + W).card` (with zero `p ^ k` or `k` factor). -/
theorem card_sq_le_four_mul_card_add_of_layer_le
    (W : Finset ℕ) (p m k K : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hW : ∀ x ∈ W, 0 < x ∧ x < 2 ^ m)
    (hK : ∀ c, (W.filter (fun x =>
      (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k)) = c)).card ≤ K)
    (hL_le : ∀ i < m,
      2 * (2 * k - 1) * (W.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).card ≤ W.card) :
    W.card * W.card ≤ 4 * K * (W + W).card := by
  let L : ℕ → Finset ℕ := fun i => W.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))
  let Y_k : ℕ → Finset ℕ := fun i => W.filter (fun y => p ^ (i + k) ∣ y)
  let Y : ℕ → Finset ℕ := fun i => W.filter (fun y => p ^ i ∣ y)
  have hY_split : ∀ i, (Y i).card = (L i).card + (Y (i + 1)).card := by
    intro i
    have h_disj : Disjoint (L i) (Y (i + 1)) := by
      refine Finset.disjoint_left.mpr fun x hxL hxY => ?_
      exact (Finset.mem_filter.mp hxL).2.2 (Finset.mem_filter.mp hxY).2
    have h_union : L i ∪ Y (i + 1) = Y i := by
      ext x
      simp only [L, Y, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hxW, h1, _⟩ | ⟨hxW, h2⟩)
        · exact ⟨hxW, h1⟩
        · exact ⟨hxW, dvd_trans (pow_dvd_pow p (Nat.le_succ i)) h2⟩
      · rintro ⟨hxW, h1⟩
        by_cases h2 : p ^ (i + 1) ∣ x
        · exact Or.inr ⟨hxW, h2⟩
        · exact Or.inl ⟨hxW, h1, h2⟩
    rw [← h_union, Finset.card_union_of_disjoint h_disj]
  have h_sum_L_n : ∀ n, (Y 0).card = ∑ i ∈ Finset.range n, (L i).card + (Y n).card := by
    intro n
    induction' n with n ih
    · simp
    · rw [ih, Finset.sum_range_succ, hY_split n]
      ring
  have hY0 : Y 0 = W := by
    ext x
    simp only [Y, pow_zero, one_dvd, Finset.mem_filter, and_true]
  have hYm : (Y m).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hdvd
    have hx_pos : 0 < x := (hW x hx).1
    have hx_lt : x < 2 ^ m := (hW x hx).2
    have h2_le_p : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
    have hpm_le_x : p ^ m ≤ x := Nat.le_of_dvd hx_pos hdvd
    omega
  have h_sum_L : ∑ i ∈ Finset.range m, (L i).card = W.card := by
    have h1 := h_sum_L_n m
    rw [hY0, hYm, Nat.add_zero] at h1
    exact h1.symm
  have h_band := card_sq_le_mul_sum_card_sq_add_two_mul_sum_lookahead W p m k hp hk hW
  have h_look := sum_mul_card_lookahead_le_mul_card_add_of_smooth_mod_le W p m k K hp hk hW hK
  have h_diag_le : 2 * (2 * k - 1) * ∑ i ∈ Finset.range m, (L i).card * (L i).card ≤
      W.card * W.card := by
    have h_step : ∀ i ∈ Finset.range m,
        2 * (2 * k - 1) * ((L i).card * (L i).card) ≤ W.card * (L i).card := by
      intro i hi
      calc
        2 * (2 * k - 1) * ((L i).card * (L i).card)
          = (2 * (2 * k - 1) * (L i).card) * (L i).card := by ring
        _ ≤ W.card * (L i).card :=
          Nat.mul_le_mul_right (L i).card (hL_le i (Finset.mem_range.mp hi))
    calc
      2 * (2 * k - 1) * ∑ i ∈ Finset.range m, (L i).card * (L i).card
        = ∑ i ∈ Finset.range m, 2 * (2 * k - 1) * ((L i).card * (L i).card) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range m, W.card * (L i).card := Finset.sum_le_sum h_step
      _ = W.card * ∑ i ∈ Finset.range m, (L i).card := (Finset.mul_sum _ _ _).symm
      _ = W.card * W.card := by rw [h_sum_L]
  have h_band2 : 2 * (W.card * W.card) ≤
      2 * (2 * k - 1) * ∑ i ∈ Finset.range m, (L i).card * (L i).card +
        4 * (K * (W + W).card) := by
    calc
      2 * (W.card * W.card)
        ≤ 2 * ((2 * k - 1) * ∑ i ∈ Finset.range m, (L i).card * (L i).card +
            2 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card) :=
          Nat.mul_le_mul_left 2 h_band
      _ = 2 * (2 * k - 1) * ∑ i ∈ Finset.range m, (L i).card * (L i).card +
            4 * ∑ i ∈ Finset.range m, (L i).card * (Y_k i).card := by ring
      _ ≤ 2 * (2 * k - 1) * ∑ i ∈ Finset.range m, (L i).card * (L i).card +
            4 * (K * (W + W).card) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 4 h_look) _
  rw [← mul_assoc 4 K (W + W).card] at h_band2
  omega

/-- Scale-Free Cubic Bound vs. Single Heavy Valuation Layer Dichotomy: for any `B : Finset ℕ`,
odd prime `p` (`p.Prime`, `p ≠ 2`), and `m k : ℕ` with `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`
and `∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then either:
1. `B.card * B.card * B.card ≤ 128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card`
   (pure scale-free cubic sum-product bound with zero `p` or `k` factor!), or
2. There exists a single valuation layer `i < m` such that
   `B.card ≤ 4 * (2 * k - 1) * (B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).card`. -/
theorem card_cube_le_or_exists_heavy_layer_of_prime_pow_sq_gt_add
    (B : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    B.card * B.card * B.card ≤
      128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card ∨
    ∃ i < m, B.card ≤
      4 * (2 * k - 1) * (B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).card := by
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · left
    rw [h0]
    simp
  · let K := (8 * (B * B).card) / B.card + 1
    let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
    let B_light := B.filter (fun x => (B.filter (fun y => σ y = σ x)).card ≤ K)
    have h_split := mul_sub_card_light_le_four_mul_card_mul_of_smooth_mod
      B p m k K hp hp2 hk hB hB_lt
    rcases h_split with ⟨h_light_fib, h_heavy⟩
    have h_gt : 8 * (B * B).card < K * B.card := by
      have h1 : 8 * (B * B).card < B.card * K := Nat.lt_mul_div_succ (8 * (B * B).card) hpos
      rw [mul_comm B.card K] at h1
      exact h1
    have h_le_card : B_light.card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h_not_heavy : ¬(B.card ≤ 2 * (B.card - B_light.card)) := by
      intro h_case1
      have h_le : K * B.card ≤ 8 * (B * B).card := by
        calc
          K * B.card ≤ K * (2 * (B.card - B_light.card)) := Nat.mul_le_mul_left K h_case1
          _ = 2 * (K * (B.card - B_light.card)) := by ring
          _ ≤ 2 * (4 * (B * B).card) := Nat.mul_le_mul_left 2 h_heavy
          _ = 8 * (B * B).card := by ring
      omega
    have h_le_2light : B.card ≤ 2 * B_light.card := by omega
    by_cases h_all_le : ∀ i < m,
        2 * (2 * k - 1) * (B_light.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).card ≤
          B_light.card
    · left
      have hB_light : ∀ x ∈ B_light, 0 < x ∧ x < 2 ^ m :=
        fun x hx => hB x (Finset.mem_filter.mp hx).1
      have h_light_sq := card_sq_le_four_mul_card_add_of_layer_le
        B_light p m k K hp hk hB_light h_light_fib h_all_le
      have h_add_sub : B_light + B_light ⊆ B + B :=
        Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h_sq : B.card * B.card ≤ 16 * K * (B + B).card := by
        calc
          B.card * B.card ≤ (2 * B_light.card) * (2 * B_light.card) :=
            Nat.mul_le_mul h_le_2light h_le_2light
          _ = 4 * (B_light.card * B_light.card) := by ring
          _ ≤ 4 * (4 * K * (B_light + B_light).card) := Nat.mul_le_mul_left 4 h_light_sq
          _ ≤ 4 * (4 * K * (B + B).card) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (4 * K) (Finset.card_le_card h_add_sub))
          _ = 16 * K * (B + B).card := by ring
      have h_KB : K * B.card ≤ 8 * (B * B).card + B.card := by
        dsimp [K]
        rw [add_one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self (8 * (B * B).card) B.card) B.card
      calc
        B.card * B.card * B.card ≤ (16 * K * (B + B).card) * B.card :=
          Nat.mul_le_mul_right B.card h_sq
        _ = 16 * (K * B.card) * (B + B).card := by ring
        _ ≤ 16 * (8 * (B * B).card + B.card) * (B + B).card :=
          Nat.mul_le_mul_right (B + B).card (Nat.mul_le_mul_left 16 h_KB)
        _ = 128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card := by ring
    · right
      push Not at h_all_le
      rcases h_all_le with ⟨i, hi, h_gt_i⟩
      have h_sub_i : B_light.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x)) ⊆
          B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x)) :=
        Finset.filter_subset_filter _ (Finset.filter_subset _ _)
      have h_le_i := Finset.card_le_card h_sub_i
      refine ⟨i, hi, ?_⟩
      calc
        B.card ≤ 2 * B_light.card := h_le_2light
        _ ≤ 2 * (2 * (2 * k - 1) * (B_light.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).card) :=
          Nat.mul_le_mul_left 2 (Nat.le_of_lt h_gt_i)
        _ = 4 * (2 * k - 1) * (B_light.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).card := by ring
        _ ≤ 4 * (2 * k - 1) * (B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).card :=
          Nat.mul_le_mul_left (4 * (2 * k - 1)) h_le_i

/-- Scale-Free Cubic Bound vs. Smooth-Count Product Bound Dichotomy: for any `B : Finset ℕ`,
odd prime `p` (`p.Prime`, `p ≠ 2`), and `m k : ℕ` with `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`
and `∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then either:
1. `B.card * B.card * B.card ≤ 128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card`
   (pure scale-free cubic sum-product bound with zero `p` or `k` factor), or
2. `(B.image (fun x => Nat.gcd x (p ^ m))).card * B.card ≤ 4 * (2 * k - 1) * (B * B).card`
   (with zero exponential `p ^ k` factor, only linear `4 * (2 * k - 1)`). -/
theorem card_cube_le_or_card_gcd_pow_mul_card_le_of_prime_pow_sq_gt_add
    (B : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    B.card * B.card * B.card ≤
      128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card ∨
    (B.image (fun x => Nat.gcd x (p ^ m))).card * B.card ≤ 4 * (2 * k - 1) * (B * B).card := by
  rcases card_cube_le_or_exists_heavy_layer_of_prime_pow_sq_gt_add B p m k hp hp2 hk hB hB_lt with
    h_cube | ⟨i, hi, h_heavy_i⟩
  · left
    exact h_cube
  · right
    let G := B.image (fun x => Nat.gcd x (p ^ m))
    let L_i := B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))
    let F_i := B.filter (fun y => Nat.gcd y (p ^ m) = p ^ i)
    have h_sub : L_i ⊆ F_i := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, h_dvd_i, h_ndvd_succ⟩
      refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
      have hg_dvd_pm : Nat.gcd x (p ^ m) ∣ p ^ m := Nat.gcd_dvd_right x (p ^ m)
      rcases (Nat.dvd_prime_pow hp).mp hg_dvd_pm with ⟨j, _, hg_eq⟩
      have hpi_dvd_g : p ^ i ∣ Nat.gcd x (p ^ m) :=
        Nat.dvd_gcd h_dvd_i (pow_dvd_pow p (Nat.le_of_lt hi))
      rw [hg_eq] at hpi_dvd_g
      have hi_le_j : i ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpi_dvd_g
      have hj_le_i : j ≤ i := by
        by_contra h_gt
        have hi1_le_j : i + 1 ≤ j := by omega
        have h_dvd_g : p ^ (i + 1) ∣ Nat.gcd x (p ^ m) := by
          rw [hg_eq]
          exact pow_dvd_pow p hi1_le_j
        exact h_ndvd_succ (dvd_trans h_dvd_g (Nat.gcd_dvd_left x (p ^ m)))
      have hij : j = i := le_antisymm hj_le_i hi_le_j
      rw [hg_eq, hij]
    have h_GF : G.card * F_i.card ≤ (B * B).card :=
      card_gcd_pow_mul_card_filter_le_card_mul B p m (p ^ i) (pow_pos hp.pos i) hB
    calc
      G.card * B.card ≤ G.card * (4 * (2 * k - 1) * L_i.card) :=
        Nat.mul_le_mul_left G.card h_heavy_i
      _ ≤ G.card * (4 * (2 * k - 1) * F_i.card) :=
        Nat.mul_le_mul_left G.card (Nat.mul_le_mul_left (4 * (2 * k - 1)) (Finset.card_le_card h_sub))
      _ = 4 * (2 * k - 1) * (G.card * F_i.card) := by ring
      _ ≤ 4 * (2 * k - 1) * (B * B).card := Nat.mul_le_mul_left (4 * (2 * k - 1)) h_GF

/-- Pure Scale-Free Cubic Bound vs. Smooth-Count Product Dichotomy (`k = 1`): for any `B : Finset ℕ`,
odd prime `p` (`p.Prime`, `p ≠ 2`), and `m : ℕ`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and
`∀ x ∈ B, ∀ y ∈ B, x + y < p * p`, then with pure constants (completely independent of `p` and `m`),
either:
1. `B.card * B.card * B.card ≤ 128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card`, or
2. `(B.image (fun x => Nat.gcd x (p ^ m))).card * B.card ≤ 4 * (B * B).card`. -/
theorem card_cube_le_or_card_gcd_pow_mul_card_le_of_prime_sq_gt_add
    (B : Finset ℕ) (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < p * p) :
    B.card * B.card * B.card ≤
      128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card ∨
    (B.image (fun x => Nat.gcd x (p ^ m))).card * B.card ≤ 4 * (B * B).card := by
  have hB_lt1 : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ 1) * (p ^ 1) := by
    intro x hx y hy
    simpa [pow_one] using hB_lt x hx y hy
  simpa using card_cube_le_or_card_gcd_pow_mul_card_le_of_prime_pow_sq_gt_add
    B p m 1 hp hp2 le_rfl hB hB_lt1

/-- Unconditional Bit-Length Dichotomy Theorem (`k = m`): for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), and `1 ≤ m`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` (with no further scale hypothesis),
then either:
1. `B.card * B.card * B.card ≤ 128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card`
   (pure scale-free cubic sum-product bound with zero `p` or `m` factor), or
2. `(B.image (fun x => Nat.gcd x (p ^ m))).card * B.card ≤ 4 * (2 * m - 1) * (B * B).card`
   (with zero `p` factor and only linear `4 * (2 * m - 1)` in the bit-length `m`). -/
theorem card_cube_le_or_card_gcd_pow_mul_card_le_of_lt_two_pow
    (B : Finset ℕ) (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hm : 1 ≤ m)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m) :
    B.card * B.card * B.card ≤
      128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card ∨
    (B.image (fun x => Nat.gcd x (p ^ m))).card * B.card ≤ 4 * (2 * m - 1) * (B * B).card := by
  have hp3 : 3 ≤ p := by
    have h2 : 2 ≤ p := hp.two_le
    omega
  have hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ m) * (p ^ m) := by
    intro x hx y hy
    have hx_lt : x < 2 ^ m := (hB x hx).2
    have hy_lt : y < 2 ^ m := (hB y hy).2
    have h2_le_p : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
    have h3_le_pm : 3 ≤ p ^ m := by
      calc
        3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
        _ ≤ p ^ m := Nat.pow_le_pow_left hp3 m
    have h_add_lt : x + y < 3 * (2 ^ m) := by omega
    have h_mul_ge : 3 * (2 ^ m) ≤ (p ^ m) * (p ^ m) := Nat.mul_le_mul h3_le_pm h2_le_p
    omega
  exact card_cube_le_or_card_gcd_pow_mul_card_le_of_prime_pow_sq_gt_add
    B p m m hp hp2 hm hB hB_lt

/-- Scale-Free Cubic Bound vs. `p`-Rough Internal GCD Product Bound Dichotomy: for any `B : Finset ℕ`,
odd prime `p` (`p.Prime`, `p ≠ 2`), and `m k D : ℕ` with `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`,
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, and every `x ∈ B` has at most `D` internal GCD-divisors
in `B` for its `p`-rough part `x / Nat.gcd x (p ^ m)` (stripping all powers of `p`), then either:
1. `B.card * B.card * B.card ≤ 128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card`
   (pure scale-free cubic sum-product bound with zero `p`, `k`, or `D` factor), or
2. `B.card * B.card ≤ 4 * (2 * k - 1) * (B * B).card * (D * D)`
   (with zero exponential `p ^ k` factor and all powers of `p` stripped from `D`). -/
theorem card_cube_le_or_card_sq_le_mul_rough_gcd_sq_of_prime_pow_sq_gt_add
    (B : Finset ℕ) (p m k D : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k))
    (hD : ∀ x ∈ B, (B.image (fun z => Nat.gcd z (x / Nat.gcd x (p ^ m)))).card ≤ D) :
    B.card * B.card * B.card ≤
      128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card ∨
    B.card * B.card ≤ 4 * (2 * k - 1) * (B * B).card * (D * D) := by
  rcases card_cube_le_or_exists_heavy_layer_of_prime_pow_sq_gt_add B p m k hp hp2 hk hB hB_lt with
    h_cube | ⟨i, hi, h_heavy_i⟩
  · left
    exact h_cube
  · right
    let L_i := B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))
    let F_i := B.filter (fun y => Nat.gcd y (p ^ m) = p ^ i)
    have h_sub : L_i ⊆ F_i := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxB, h_dvd_i, h_ndvd_succ⟩
      refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
      have hg_dvd_pm : Nat.gcd x (p ^ m) ∣ p ^ m := Nat.gcd_dvd_right x (p ^ m)
      rcases (Nat.dvd_prime_pow hp).mp hg_dvd_pm with ⟨j, _, hg_eq⟩
      have hpi_dvd_g : p ^ i ∣ Nat.gcd x (p ^ m) :=
        Nat.dvd_gcd h_dvd_i (pow_dvd_pow p (Nat.le_of_lt hi))
      rw [hg_eq] at hpi_dvd_g
      have hi_le_j : i ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpi_dvd_g
      have hj_le_i : j ≤ i := by
        by_contra h_gt
        have hi1_le_j : i + 1 ≤ j := by omega
        have h_dvd_g : p ^ (i + 1) ∣ Nat.gcd x (p ^ m) := by
          rw [hg_eq]
          exact pow_dvd_pow p hi1_le_j
        exact h_ndvd_succ (dvd_trans h_dvd_g (Nat.gcd_dvd_left x (p ^ m)))
      have hij : j = i := le_antisymm hj_le_i hi_le_j
      rw [hg_eq, hij]
    have h_rough := card_mul_card_filter_gcd_pow_le_card_mul_mul_rough_gcd_sq
      B p m (p ^ i) D (pow_pos hp.pos i) hB hD
    calc
      B.card * B.card ≤ B.card * (4 * (2 * k - 1) * L_i.card) :=
        Nat.mul_le_mul_left B.card h_heavy_i
      _ ≤ B.card * (4 * (2 * k - 1) * F_i.card) :=
        Nat.mul_le_mul_left B.card (Nat.mul_le_mul_left (4 * (2 * k - 1)) (Finset.card_le_card h_sub))
      _ = 4 * (2 * k - 1) * (B.card * F_i.card) := by ring
      _ ≤ 4 * (2 * k - 1) * ((B * B).card * (D * D)) :=
        Nat.mul_le_mul_left (4 * (2 * k - 1)) h_rough
      _ = 4 * (2 * k - 1) * (B * B).card * (D * D) := by ring

/-- Scale-Free Cubic Bound vs. Residue-Rich Heavy Layer Dichotomy: for any `B : Finset ℕ`,
odd prime `p` (`p.Prime`, `p ≠ 2`), and `m k : ℕ` with `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m`
and `∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then either:
1. `B.card * B.card * B.card ≤ 128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card`
   (pure scale-free cubic sum-product bound with zero `p` or `k` factor), or
2. There exists a valuation layer `i < m` such that
   `B.card * B.card ≤ 4 * (2 * k - 1) * (8 * (B * B).card + B.card) * ((B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).image (fun x => (x / (p ^ i)) % (p ^ k))).card`. -/
theorem card_cube_le_or_exists_residue_rich_layer_of_prime_pow_sq_gt_add
    (B : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    B.card * B.card * B.card ≤
      128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card ∨
    ∃ i < m, B.card * B.card ≤
      4 * (2 * k - 1) * (8 * (B * B).card + B.card) *
        ((B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).image
          (fun x => (x / (p ^ i)) % (p ^ k))).card := by
  rcases Nat.eq_zero_or_pos B.card with h0 | hpos
  · left
    rw [h0]
    simp
  · let K := (8 * (B * B).card) / B.card + 1
    let σ : ℕ → ℕ × ℕ := fun x => (Nat.gcd x (p ^ m), (x / Nat.gcd x (p ^ m)) % (p ^ k))
    let B_light := B.filter (fun x => (B.filter (fun y => σ y = σ x)).card ≤ K)
    have h_split := mul_sub_card_light_le_four_mul_card_mul_of_smooth_mod
      B p m k K hp hp2 hk hB hB_lt
    rcases h_split with ⟨h_light_fib, h_heavy⟩
    have h_gt : 8 * (B * B).card < K * B.card := by
      have h1 : 8 * (B * B).card < B.card * K := Nat.lt_mul_div_succ (8 * (B * B).card) hpos
      rw [mul_comm B.card K] at h1
      exact h1
    have h_le_card : B_light.card ≤ B.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h_not_heavy : ¬(B.card ≤ 2 * (B.card - B_light.card)) := by
      intro h_case1
      have h_le : K * B.card ≤ 8 * (B * B).card := by
        calc
          K * B.card ≤ K * (2 * (B.card - B_light.card)) := Nat.mul_le_mul_left K h_case1
          _ = 2 * (K * (B.card - B_light.card)) := by ring
          _ ≤ 2 * (4 * (B * B).card) := Nat.mul_le_mul_left 2 h_heavy
          _ = 8 * (B * B).card := by ring
      omega
    have h_le_2light : B.card ≤ 2 * B_light.card := by omega
    have h_KB : K * B.card ≤ 8 * (B * B).card + B.card := by
      dsimp [K]
      rw [add_one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self (8 * (B * B).card) B.card) B.card
    by_cases h_all_le : ∀ i < m,
        2 * (2 * k - 1) * (B_light.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))).card ≤
          B_light.card
    · left
      have hB_light : ∀ x ∈ B_light, 0 < x ∧ x < 2 ^ m :=
        fun x hx => hB x (Finset.mem_filter.mp hx).1
      have h_light_sq := card_sq_le_four_mul_card_add_of_layer_le
        B_light p m k K hp hk hB_light h_light_fib h_all_le
      have h_add_sub : B_light + B_light ⊆ B + B :=
        Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have h_sq : B.card * B.card ≤ 16 * K * (B + B).card := by
        calc
          B.card * B.card ≤ (2 * B_light.card) * (2 * B_light.card) :=
            Nat.mul_le_mul h_le_2light h_le_2light
          _ = 4 * (B_light.card * B_light.card) := by ring
          _ ≤ 4 * (4 * K * (B_light + B_light).card) := Nat.mul_le_mul_left 4 h_light_sq
          _ ≤ 4 * (4 * K * (B + B).card) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (4 * K) (Finset.card_le_card h_add_sub))
          _ = 16 * K * (B + B).card := by ring
      calc
        B.card * B.card * B.card ≤ (16 * K * (B + B).card) * B.card :=
          Nat.mul_le_mul_right B.card h_sq
        _ = 16 * (K * B.card) * (B + B).card := by ring
        _ ≤ 16 * (8 * (B * B).card + B.card) * (B + B).card :=
          Nat.mul_le_mul_right (B + B).card (Nat.mul_le_mul_left 16 h_KB)
        _ = 128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card := by ring
    · right
      push Not at h_all_le
      rcases h_all_le with ⟨i, hi, h_gt_i⟩
      let L_light := B_light.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))
      let L_B := B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))
      let τ : ℕ → ℕ := fun x => (x / (p ^ i)) % (p ^ k)
      have h_gcd_eq : ∀ x ∈ L_light, Nat.gcd x (p ^ m) = p ^ i := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, h_dvd_i, h_ndvd_succ⟩
        have hg_dvd_pm : Nat.gcd x (p ^ m) ∣ p ^ m := Nat.gcd_dvd_right x (p ^ m)
        rcases (Nat.dvd_prime_pow hp).mp hg_dvd_pm with ⟨j, _, hg_eq⟩
        have hpi_dvd_g : p ^ i ∣ Nat.gcd x (p ^ m) :=
          Nat.dvd_gcd h_dvd_i (pow_dvd_pow p (Nat.le_of_lt hi))
        rw [hg_eq] at hpi_dvd_g
        have hi_le_j : i ≤ j := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpi_dvd_g
        have hj_le_i : j ≤ i := by
          by_contra h_gt
          have hi1_le_j : i + 1 ≤ j := by omega
          have h_dvd_g : p ^ (i + 1) ∣ Nat.gcd x (p ^ m) := by
            rw [hg_eq]
            exact pow_dvd_pow p hi1_le_j
          exact h_ndvd_succ (dvd_trans h_dvd_g (Nat.gcd_dvd_left x (p ^ m)))
        have hij : j = i := le_antisymm hj_le_i hi_le_j
        rw [hg_eq, hij]
      have h_fib_le : ∀ r ∈ L_light.image τ, (L_light.filter (fun x => τ x = r)).card ≤ K := by
        intro r _
        have h_sub_r : L_light.filter (fun x => τ x = r) ⊆
            B_light.filter (fun x => σ x = (p ^ i, r)) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxL, hτx⟩
          have hg := h_gcd_eq x hxL
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxL).1, ?_⟩
          dsimp [σ, τ] at hτx ⊢
          rw [hg, hτx]
        exact (Finset.card_le_card h_sub_r).trans (h_light_fib (p ^ i, r))
      have h_part_L : ∑ r ∈ L_light.image τ, (L_light.filter (fun x => τ x = r)).card =
          L_light.card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨τ x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
        · intro r₁ _ r₂ _ hne
          refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
          exact (Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2
      have h_L_le_K_img : L_light.card ≤ K * (L_light.image τ).card := by
        rw [← h_part_L]
        have h1 := Finset.sum_le_sum h_fib_le
        rw [Finset.sum_const, smul_eq_mul, mul_comm] at h1
        exact h1
      have h_img_sub : L_light.image τ ⊆ L_B.image τ :=
        Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have h_img_le : (L_light.image τ).card ≤ (L_B.image τ).card :=
        Finset.card_le_card h_img_sub
      have h_B_le_L : B.card ≤ 4 * (2 * k - 1) * L_light.card := by
        calc
          B.card ≤ 2 * B_light.card := h_le_2light
          _ ≤ 2 * (2 * (2 * k - 1) * L_light.card) :=
            Nat.mul_le_mul_left 2 (Nat.le_of_lt h_gt_i)
          _ = 4 * (2 * k - 1) * L_light.card := by ring
      refine ⟨i, hi, ?_⟩
      calc
        B.card * B.card ≤ (4 * (2 * k - 1) * L_light.card) * B.card :=
          Nat.mul_le_mul_right B.card h_B_le_L
        _ ≤ (4 * (2 * k - 1) * (K * (L_light.image τ).card)) * B.card :=
          Nat.mul_le_mul_right B.card (Nat.mul_le_mul_left (4 * (2 * k - 1)) h_L_le_K_img)
        _ ≤ (4 * (2 * k - 1) * (K * (L_B.image τ).card)) * B.card :=
          Nat.mul_le_mul_right B.card (Nat.mul_le_mul_left (4 * (2 * k - 1))
            (Nat.mul_le_mul_left K h_img_le))
        _ = 4 * (2 * k - 1) * (K * B.card) * (L_B.image τ).card := by ring
        _ ≤ 4 * (2 * k - 1) * (8 * (B * B).card + B.card) * (L_B.image τ).card :=
          Nat.mul_le_mul_right (L_B.image τ).card
            (Nat.mul_le_mul_left (4 * (2 * k - 1)) h_KB)

/-- Universal Residue-Slice Cancellation Dichotomy: for any `B : Finset ℕ`, odd prime `p`
(`p.Prime`, `p ≠ 2`), and `m k : ℕ` with `1 ≤ k`, if `∀ x ∈ B, 0 < x ∧ x < 2 ^ m` and
`∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)`, then either:
1. `B.card * B.card * B.card ≤ 128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card`, or
2. There exists a valuation layer `i < m` such that for every `Y : Finset ℕ` and `r₂ : ℕ` with
   `∀ y ∈ Y, y % (p ^ (i + k)) = r₂ % (p ^ (i + k))`,
   `B.card * B.card * Y.card ≤ 4 * (2 * k - 1) * (8 * (B * B).card + B.card) * (B + Y).card`. -/
theorem card_cube_le_or_exists_layer_mul_card_le_of_prime_pow_sq_gt_add
    (B : Finset ℕ) (p m k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hB : ∀ x ∈ B, 0 < x ∧ x < 2 ^ m)
    (hB_lt : ∀ x ∈ B, ∀ y ∈ B, x + y < (p ^ k) * (p ^ k)) :
    B.card * B.card * B.card ≤
      128 * (B + B).card * (B * B).card + 16 * B.card * (B + B).card ∨
    ∃ i < m, ∀ (Y : Finset ℕ) (r₂ : ℕ),
      (∀ y ∈ Y, y % (p ^ (i + k)) = r₂ % (p ^ (i + k))) →
        B.card * B.card * Y.card ≤
          4 * (2 * k - 1) * (8 * (B * B).card + B.card) * (B + Y).card := by
  rcases card_cube_le_or_exists_residue_rich_layer_of_prime_pow_sq_gt_add B p m k hp hp2 hk hB hB_lt with
    h_cube | ⟨i, hi, h_rich⟩
  · left
    exact h_cube
  · right
    refine ⟨i, hi, fun Y r₂ hY_mod => ?_⟩
    let L_B := B.filter (fun x => p ^ i ∣ x ∧ ¬(p ^ (i + 1) ∣ x))
    let τ : ℕ → ℕ := fun x => (x / (p ^ i)) % (p ^ k)
    have h_img_le : (L_B.image τ).card ≤ (L_B.image (fun x => x % (p ^ (i + k)))).card := by
      have h_sub : (L_B.image τ).image (fun r => (p ^ i) * r) ⊆
          L_B.image (fun x => x % (p ^ (i + k))) := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩
        rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
        have hx_dvd : p ^ i ∣ x := (Finset.mem_filter.mp hx).2.1
        refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
        dsimp [τ]
        conv_lhs => rw [← Nat.mul_div_cancel' hx_dvd, pow_add]
        exact Nat.mul_mod_mul_left (p ^ i) (x / (p ^ i)) (p ^ k)
      have h_inj : Set.InjOn (fun r => (p ^ i) * r) (L_B.image τ : Set ℕ) := by
        intro r₁ _ r₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) heq
      rw [← Finset.card_image_of_injOn h_inj]
      exact Finset.card_le_card h_sub
    have h_add_Y := card_mul_card_image_mod_le_card_add
      Y L_B (p ^ (i + k)) r₂ (pow_pos hp.pos (i + k)) hY_mod
    rw [add_comm Y L_B] at h_add_Y
    have h_sub_add : L_B + Y ⊆ B + Y :=
      Finset.add_subset_add (Finset.filter_subset _ _) Finset.Subset.rfl
    have h_Y_img : Y.card * (L_B.image τ).card ≤ (B + Y).card := by
      calc
        Y.card * (L_B.image τ).card ≤ Y.card * (L_B.image (fun x => x % (p ^ (i + k)))).card :=
          Nat.mul_le_mul_left Y.card h_img_le
        _ ≤ (L_B + Y).card := h_add_Y
        _ ≤ (B + Y).card := Finset.card_le_card h_sub_add
    calc
      B.card * B.card * Y.card
        ≤ (4 * (2 * k - 1) * (8 * (B * B).card + B.card) * (L_B.image τ).card) * Y.card :=
          Nat.mul_le_mul_right Y.card h_rich
      _ = 4 * (2 * k - 1) * (8 * (B * B).card + B.card) * (Y.card * (L_B.image τ).card) := by ring
      _ ≤ 4 * (2 * k - 1) * (8 * (B * B).card + B.card) * (B + Y).card :=
        Nat.mul_le_mul_left _ h_Y_img

/-- Unconditional quadratic sum-product lower bound for `B : Finset ℕ`:
`B.card * B.card ≤ 2 * (max (B + B).card (B * B).card) * (max (B + B).card (B * B).card)`. -/
theorem card_sq_le_two_mul_max_add_mul_sq (B : Finset ℕ) :
    B.card * B.card ≤
      2 * max (B + B).card (B * B).card * max (B + B).card (B * B).card := by
  let P := B ×ˢ B
  have hP : P.card = B.card * B.card := Finset.card_product B B
  have h1 := card_le_card_add_mul_card_mul_mul_two P
  have h_add : (P.image (fun p => p.1 + p.2)).card ≤ max (B + B).card (B * B).card := by
    refine le_trans (Finset.card_le_card fun z hz => ?_) (le_max_left _ _)
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact Finset.add_mem_add hx hy
  have h_mul : (P.image (fun p => p.1 * p.2)).card ≤ max (B + B).card (B * B).card := by
    refine le_trans (Finset.card_le_card fun z hz => ?_) (le_max_right _ _)
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact Finset.mul_mem_mul hx hy
  rw [← hP]
  calc
    P.card ≤ (P.image (fun p => p.1 + p.2)).card * (P.image (fun p => p.1 * p.2)).card * 2 := h1
    _ ≤ max (B + B).card (B * B).card * max (B + B).card (B * B).card * 2 :=
      Nat.mul_le_mul_right 2 (Nat.mul_le_mul h_add h_mul)
    _ = 2 * max (B + B).card (B * B).card * max (B + B).card (B * B).card := by ring

/-- Unconditional exponent-1 sum-product theorem over `ℤ`:
for every `A : Finset ℤ`, `max (A + A).card (A * A).card ≥ (1 / 6) * A.card`. -/
theorem erdos_52_exp_one :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) := by
  refine ⟨1 / 6, by norm_num, fun A => ?_⟩
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero]
    positivity
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hge2
    · have hA_ne : A.Nonempty := Finset.card_pos.mp hpos
      have hAA_pos : 1 ≤ (A + A).card := Finset.card_pos.mpr (hA_ne.add hA_ne)
      have h_max : (1 : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
        exact_mod_cast le_trans hAA_pos (le_max_left _ _)
      rw [← h1, Nat.cast_one]
      linarith
    · rcases exists_pos_nat_subset A with ⟨B, _, hA_le_B, h_add_le, h_mul_le⟩
      have hB_sq := card_sq_le_two_mul_max_add_mul_sq B
      let M := max (B + B).card (B * B).card
      change B.card * B.card ≤ 2 * M * M at hB_sq
      have h_B_le_2M : B.card ≤ 2 * M := by
        nlinarith [hB_sq]
      have h_A_le_6M : A.card ≤ 6 * M := by omega
      have h_M_le : M ≤ max (A + A).card (A * A).card := max_le_max h_add_le h_mul_le
      have h_A_le_6max : (A.card : ℝ) ≤ 6 * (max (A + A).card (A * A).card : ℝ) := by
        have : A.card ≤ 6 * max (A + A).card (A * A).card := le_trans h_A_le_6M (Nat.mul_le_mul_left 6 h_M_le)
        exact_mod_cast this
      linarith

/-- Reduces `erdos_52` for arbitrary `A : Finset ℤ` to positive natural numbers `B : Finset ℕ`. -/
theorem erdos_52_of_pos_nat {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (h_nat : ∀ (B : Finset ℕ), (∀ b ∈ B, 0 < b) → 1 ≤ B.card →
      (max (B + B).card (B * B).card : ℝ) ≥ C₀ * (B.card : ℝ) ^ (2 - ε)) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (A : Finset ℤ),
      (max (A + A).card (A * A).card : ℝ) ≥ C * (A.card : ℝ) ^ (2 - ε) := by
  let C := min 1 (C₀ / (3 : ℝ) ^ (2 - ε))
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (2 - ε) := Real.rpow_pos_of_pos (by norm_num) (2 - ε)
  have hC_pos : 0 < C := lt_min zero_lt_one (div_pos hC₀ h3_pos)
  refine ⟨C, hC_pos, fun A => ?_⟩
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos_card
  · have h_rpow : (A.card : ℝ) ^ (2 - ε) = 0 := by
      rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith)]
    rw [h_rpow, mul_zero]
    positivity
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos_card) with h1 | hge2
    · have hA_nonempty : A.Nonempty := Finset.card_pos.mp hpos_card
      have hAA_nonempty : (A + A).Nonempty := hA_nonempty.add hA_nonempty
      have hAA_pos : 1 ≤ (A + A).card := Finset.card_pos.mpr hAA_nonempty
      have h_max_ge : (1 : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
        exact_mod_cast le_trans hAA_pos (le_max_left _ _)
      have h_rpow : (A.card : ℝ) ^ (2 - ε) = 1 := by
        rw [← h1, Nat.cast_one, Real.one_rpow]
      have hC_le1 : C ≤ 1 := min_le_left _ _
      rw [h_rpow, mul_one]
      exact hC_le1.trans h_max_ge
    · rcases exists_pos_nat_subset A with ⟨B, hB_pos, hA_le_B, h_add_le, h_mul_le⟩
      have hB_card_pos : 1 ≤ B.card := by omega
      have hA_le_3B : (A.card : ℝ) ≤ 3 * (B.card : ℝ) := by
        have : A.card ≤ 3 * B.card := by omega
        exact_mod_cast this
      have h_rpow_le : (A.card : ℝ) ^ (2 - ε) ≤ (3 : ℝ) ^ (2 - ε) * (B.card : ℝ) ^ (2 - ε) := by
        calc
          (A.card : ℝ) ^ (2 - ε) ≤ (3 * (B.card : ℝ)) ^ (2 - ε) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le_3B (by linarith)
          _ = (3 : ℝ) ^ (2 - ε) * (B.card : ℝ) ^ (2 - ε) :=
            Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
      have hC_le : C * (3 : ℝ) ^ (2 - ε) ≤ C₀ := by
        have : C ≤ C₀ / (3 : ℝ) ^ (2 - ε) := min_le_right _ _
        exact (le_div_iff₀ h3_pos).mp this
      have h_B_bound := h_nat B hB_pos hB_card_pos
      have h_max_mono : (max (B + B).card (B * B).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
        exact_mod_cast max_le_max h_add_le h_mul_le
      calc
        (max (A + A).card (A * A).card : ℝ)
          ≥ (max (B + B).card (B * B).card : ℝ) := h_max_mono
        _ ≥ C₀ * (B.card : ℝ) ^ (2 - ε) := h_B_bound
        _ ≥ (C * (3 : ℝ) ^ (2 - ε)) * (B.card : ℝ) ^ (2 - ε) := by
          gcongr
        _ = C * ((3 : ℝ) ^ (2 - ε) * (B.card : ℝ) ^ (2 - ε)) := by ring
        _ ≥ C * (A.card : ℝ) ^ (2 - ε) := by
          gcongr

end Erdos52
