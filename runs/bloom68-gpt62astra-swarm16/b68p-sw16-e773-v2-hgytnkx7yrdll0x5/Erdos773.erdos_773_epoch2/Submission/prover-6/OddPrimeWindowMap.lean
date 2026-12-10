import Mathlib

/-! # The index-two long-coordinate change for the odd-prime frame

The original variables range independently over *closed* integer intervals. There
is no factor of two in the summation formula: the parity filter counts the image
lattice exactly once. These lemmas are independent of any choice of short row.
-/

noncomputable section

namespace Erdos773.OddPrimeWindow
open Finset

abbrev Point := ℤ × ℤ

def box (R : ℕ) : Finset ℤ := Icc (-(R : ℤ)) R

def square (B : ℕ) : Finset Point := box B ×ˢ box B

def forward (v : Point) : Point := (v.1 + v.2, v.1 - v.2)

def backward (z : Point) : Point := ((z.1 + z.2) / 2, (z.1 - z.2) / 2)

@[simp] theorem backward_forward (v : Point) : backward (forward v) = v := by
  rcases v with ⟨t,h⟩; simp only [backward, forward, Prod.mk.injEq]; omega

theorem forward_backward {z : Point} (hp : z.1 % 2 = z.2 % 2) : forward (backward z) = z := by
  rcases z with ⟨x,y⟩; simp only [forward, backward, Prod.mk.injEq] at *; omega

theorem forward_injective : Function.Injective forward :=
  Function.LeftInverse.injective backward_forward

/-- The determinant-two image of the original box. -/
def diamond (R S : ℕ) : Finset Point := (box R ×ˢ box S).image forward

abbrev InWindow (R S : ℕ) (z : Point) : Prop :=
  |z.1 + z.2| ≤ 2 * (R : ℤ) ∧ |z.1 - z.2| ≤ 2 * (S : ℤ) ∧ z.1 % 2 = z.2 % 2

theorem mem_diamond {R S : ℕ} {z : Point} : z ∈ diamond R S ↔ InWindow R S z := by
  rcases z with ⟨x,y⟩
  constructor
  · rintro hz
    obtain ⟨⟨t,h⟩,hv,he⟩ := mem_image.mp hz
    rw [← he]
    simp only [mem_product, box, mem_Icc] at hv
    simp only [InWindow, forward, abs_le]; omega
  · intro hz
    have hp := hz.2.2
    refine mem_image.mpr ⟨backward (x,y), ?_, forward_backward hp⟩
    simp only [InWindow, abs_le] at hz
    simp only [backward, mem_product, box, mem_Icc]; omega

theorem mem_square {B : ℕ} {z : Point} : z ∈ square B ↔ |z.1| ≤ (B : ℤ) ∧ |z.2| ≤ (B : ℤ) := by
  simp only [square, mem_product, box, mem_Icc, abs_le]

theorem diamond_subset_square {R S B : ℕ} (hB : R + S ≤ B) : diamond R S ⊆ square B := by
  intro z hz
  obtain ⟨⟨t,h⟩,hv,rfl⟩ := mem_image.mp hz
  simp only [mem_product, box, mem_Icc] at hv
  simp only [mem_square, forward, abs_le]; omega

theorem filter_square_eq_diamond {R S B : ℕ} (hB : R + S ≤ B) :
    (square B).filter (InWindow R S) = diamond R S := by
  ext z
  rw [mem_filter, ← mem_diamond]
  exact and_iff_right_of_imp (fun h ↦ diamond_subset_square hB h)

/-- Number of original or transformed long samples, not the cardinality of the ambient square. -/
def volume (R S : ℕ) : ℕ := (2 * R + 1) * (2 * S + 1)

theorem card_box (R : ℕ) : (box R).card = 2 * R + 1 := by
  rw [box, Int.card_Icc]; omega

@[simp] theorem card_diamond (R S : ℕ) : (diamond R S).card = volume R S := by
  rw [diamond, card_image_of_injective _ forward_injective, card_product, card_box, card_box, volume]

theorem volume_pos (R S : ℕ) : 0 < volume R S := by unfold volume; positivity

section Sums
variable {A : Type*} [AddCommMonoid A]

/-- Exact bijective reindexing, for an arbitrary integrand on the transformed coordinates. -/
theorem sum_forward (R S : ℕ) (F : Point → A) :
    (∑ t ∈ box R, ∑ h ∈ box S, F (t + h, t - h)) = ∑ z ∈ diamond R S, F z := by
  rw [diamond, sum_image forward_injective.injOn]
  exact (sum_product' _ _ (fun t h : ℤ ↦ F (t + h, t - h))).symm

/-- Allows the integrand (including any weights) to depend on *both* coordinate systems. -/
theorem sum_reindex (R S : ℕ) (G : Point → Point → A) :
    (∑ t ∈ box R, ∑ h ∈ box S, G (t,h) (t+h,t-h)) =
      ∑ z ∈ diamond R S, G (backward z) z := by
  rw [← sum_forward]
  change _ = ∑ t ∈ box R, ∑ h ∈ box S, G (backward (forward (t,h))) (forward (t,h))
  simp only [backward_forward]; rfl

/-- A square containing the diamond, with the two strips and parity imposed inside the sum. -/
theorem sum_masked {R S B : ℕ} (hB : R + S ≤ B) (F : Point → A) :
    (∑ t ∈ box R, ∑ h ∈ box S, F (t+h,t-h)) =
      ∑ z ∈ square B, if InWindow R S z then F z else 0 := by
  rw [sum_forward, ← sum_filter, filter_square_eq_diamond hB]

end Sums

/-- Characteristic function, with value 1 even at the included strip endpoints. -/
def mask (R S : ℕ) (z : Point) : ℂ := if InWindow R S z then 1 else 0

theorem sum_mask_mul {R S B : ℕ} (hB : R + S ≤ B) (F : Point → ℂ) :
    (∑ t ∈ box R, ∑ h ∈ box S, F (t+h,t-h)) = ∑ z ∈ square B, mask R S z * F z := by
  rw [sum_masked hB]; simp only [mask, ite_mul, one_mul, zero_mul]

/-- The global unwrapped formula, also for an integrand with infinite support (the
mask itself has finite support). -/
theorem sum_mask_tsum (R S : ℕ) (F : Point → ℂ) :
    (∑ t ∈ box R, ∑ h ∈ box S, F (t+h,t-h)) = ∑' z : Point, mask R S z * F z := by
  rw [sum_forward, tsum_eq_sum (s := diamond R S) (fun z hz ↦ by
    rw [mask, if_neg (fun h ↦ hz (mem_diamond.mpr h)), zero_mul])]
  exact sum_congr rfl (fun z hz ↦ by rw [mask, if_pos (mem_diamond.mp hz), one_mul])

/-- Alternatively the *integrand* can be supported on the square. No relation between
`R+S` and `B` is required in this version. -/
theorem sum_mask_mul_of_support (R S B : ℕ) (F : Point → ℂ) (hF : ∀ z ∉ square B, F z = 0) :
    (∑ t ∈ box R, ∑ h ∈ box S, F (t+h,t-h)) = ∑ z ∈ square B, mask R S z * F z := by
  rw [sum_mask_tsum, tsum_eq_sum (s := square B) (fun z hz ↦ by rw [hF z hz, mul_zero])]

/-- Original uniform law, with a general row-dependent weight carried through the inverse. -/
theorem weighted_mean_reindex (R S : ℕ) (w F : Point → ℂ) :
    (∑ t ∈ box R, ∑ h ∈ box S, w (t,h) * F (t+h,t-h)) / (volume R S : ℂ) =
      (∑ z ∈ diamond R S, w (backward z) * F z) / (volume R S : ℂ) := by
  rw [sum_reindex R S (fun p z ↦ w p * F z)]

end Erdos773.OddPrimeWindow
