import FormalConjecturesUtil

/-! # Finite products for the far estimator

`on` keeps a factor on a finite set and is one elsewhere. For positive natural
radices, the product of the square-root factors between two prefixes is the
square root of the ratio of their place values.
-/

open Finset
open scoped BigOperators

namespace Erdos66.FarProducts

/-- Use the factor at `j` only if the slot is selected. -/
def on (S : Finset ℕ) (D : ℕ → ℝ) (j : ℕ) : ℝ := if j ∈ S then D j else 1

/-- Product of the factors on the selected slots. -/
noncomputable def mass (D : ℕ → ℝ) (S : Finset ℕ) : ℝ := ∏ j ∈ S, D j

theorem prod_on (S T : Finset ℕ) (D : ℕ → ℝ) :
    (∏ j ∈ T, on S D j) = mass D (S ∩ T) := by
  unfold on mass
  rw [prod_ite_mem, inter_comm T S]

theorem mass_inter_range_succ (D : ℕ → ℝ) (C : Finset ℕ) (m : ℕ) :
    mass D (C ∩ range (m + 1)) = mass D (C ∩ range m) * on C D m := by
  rw [← prod_on C (range (m + 1)), prod_range_succ, prod_on]

/-- Multiply the slotwise bounds; only the slots in `V` can contribute `K`. -/
theorem prefix_le (F C V : Finset ℕ) (m : ℕ) (U D Y : ℕ → ℝ) (K : ℝ)
    (hU : ∀ j, 0 ≤ U j) (hD : ∀ j, 0 ≤ D j) (hY : ∀ j, 0 ≤ Y j) (hK : 1 ≤ K)
    (hp : ∀ j < m, on F D j * on C D j * U j ≤ (if j ∈ V then K else 1) * Y j) :
    mass D (F ∩ range m) * mass D (C ∩ range m) * (∏ j ∈ range m, U j) ≤
      K ^ V.card * (∏ j ∈ range m, Y j) := by
  have hn (S : Finset ℕ) (j : ℕ) : 0 ≤ on S D j := by
    by_cases hj : j ∈ S <;> simp [on, hj, hD]
  calc
    _ = ∏ j ∈ range m, on F D j * on C D j * U j := by
      simp only [prod_mul_distrib, prod_on]
    _ ≤ ∏ j ∈ range m, (if j ∈ V then K else 1) * Y j :=
      prod_le_prod (fun j _ => mul_nonneg (mul_nonneg (hn F j) (hn C j)) (hU j))
        (fun j hj => hp j (mem_range.mp hj))
    _ = K ^ (range m ∩ V).card * (∏ j ∈ range m, Y j) := by
      rw [prod_mul_distrib, prod_ite_mem (range m) V (fun _ => K), prod_const]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hK (card_le_card inter_subset_right)) (prod_nonneg fun j _ => hY j)

/-- Place value of the `m`th slot. -/
def P (q : ℕ → ℕ) (m : ℕ) : ℕ := ∏ j ∈ range m, q j

/-- Square-root factor of one radix. -/
noncomputable def D (q : ℕ → ℕ) (j : ℕ) : ℝ := √(q j : ℝ)

theorem P_pos (q : ℕ → ℕ) (hq : ∀ j, 0 < q j) (m : ℕ) : 0 < P q m :=
  prod_pos fun j _ => hq j

theorem D_nonneg (q : ℕ → ℕ) (j : ℕ) : 0 ≤ D q j := Real.sqrt_nonneg _

theorem one_le_D (q : ℕ → ℕ) (hq : ∀ j, 0 < q j) (j : ℕ) : 1 ≤ D q j := by
  apply Real.one_le_sqrt.mpr
  exact_mod_cast Nat.succ_le_of_lt (hq j)

theorem prod_D_range (q : ℕ → ℕ) (m : ℕ) : mass (D q) (range m) = √(P q m : ℝ) := by
  unfold mass D P
  rw [Nat.cast_prod, Real.sqrt_prod _ fun j _ => Nat.cast_nonneg (q j)]

/-- Exact square-root cost of all slots between the two prefixes. -/
theorem mass_range_sdiff (q : ℕ → ℕ) (hq : ∀ j, 0 < q j) {m h : ℕ} (hm : m ≤ h) :
    mass (D q) (range h \ range m) = √((P q h : ℝ) / P q m) := by
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  have hne : √(P q m : ℝ) ≠ 0 :=
    (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr (P_pos q hq m))).ne'
  apply (eq_div_iff hne).mpr
  rw [← prod_D_range q m, ← prod_D_range q h]
  exact prod_sdiff (range_subset_range.mpr hm)

/-- Enlarging the part of `C` above the prefix to the whole suffix can only
increase its mass: every additional square-root factor is at least one. -/
theorem mass_suffix_le (q : ℕ → ℕ) (hq : ∀ j, 0 < q j) {C : Finset ℕ} {m h : ℕ}
    (hC : C ⊆ range h) (hm : m ≤ h) :
    mass (D q) C ≤ mass (D q) (C ∩ range m) * √((P q h : ℝ) / P q m) := by
  calc
    mass (D q) C = mass (D q) (C ∩ range m) * mass (D q) (C \ range m) :=
      (prod_inter_mul_prod_sdiff C (range m) (D q)).symm
    _ ≤ mass (D q) (C ∩ range m) * mass (D q) (range h \ range m) :=
      mul_le_mul_of_nonneg_left
        (prod_mono_set_of_one_le (one_le_D q hq) (sdiff_subset_sdiff_left _ hC))
        (prod_nonneg fun j _ => D_nonneg q j)
    _ = _ := by rw [mass_range_sdiff q hq hm]

/-- Keep the exact contribution at `m`, and bound only the slots strictly above it. -/
theorem mass_tail_le (q : ℕ → ℕ) (hq : ∀ j, 0 < q j) {C : Finset ℕ} {m h : ℕ}
    (hC : C ⊆ range h) (hm : m < h) :
    mass (D q) C ≤ mass (D q) (C ∩ range m) * on C (D q) m * √((P q h : ℝ) / P q (m + 1)) := by
  rw [← mass_inter_range_succ]
  exact mass_suffix_le q hq hC (Nat.succ_le_of_lt hm)

theorem cost (F C : Finset ℕ) : (F ∪ C).card ≤ F.card + C.card := card_union_le F C

theorem pow_cost (F C : Finset ℕ) {K : ℝ} (hK : 1 ≤ K) :
    K ^ (F ∪ C).card ≤ K ^ F.card * K ^ C.card := by
  rw [← pow_add]
  exact pow_le_pow_right₀ hK (cost F C)

end Erdos66.FarProducts
