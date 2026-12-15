import Submission.Spec
import Submission.FoldedMatching

/-! Transfer the exact natural-number multiset condition in the specification
    to the abstract-group theorem over integers. -/

open Finset
namespace IndependentUpperBridge

def IsNatB3 (A : Finset ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ,
    m₁.card = 3 → m₂.card = 3 →
    (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
    m₁.sum = m₂.sum → m₁ = m₂

theorem nat_b3_to_int (A : Finset ℕ) (hA : IsNatB3 A) :
    IndependentUpperMatching.IsB3 (A.image (fun n : ℕ => (n : ℤ))) := by
  intro m₁ m₂ hm₁ hm₂ hmem₁ hmem₂ hsum
  have nonneg₁ : ∀ z ∈ m₁, 0 ≤ z := by
    intro z hz
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (hmem₁ z hz)
    exact Int.natCast_nonneg n
  have nonneg₂ : ∀ z ∈ m₂, 0 ≤ z := by
    intro z hz
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (hmem₂ z hz)
    exact Int.natCast_nonneg n
  have hid₁ : (m₁.map Int.toNat).map (fun n : ℕ => (n : ℤ)) = m₁ := by
    rw [Multiset.map_map]
    calc
      m₁.map ((fun n : ℕ => (n : ℤ)) ∘ Int.toNat) = m₁.map id := by
        apply Multiset.map_congr rfl
        intro z hz
        exact Int.toNat_of_nonneg (nonneg₁ z hz)
      _ = m₁ := Multiset.map_id m₁
  have hid₂ : (m₂.map Int.toNat).map (fun n : ℕ => (n : ℤ)) = m₂ := by
    rw [Multiset.map_map]
    calc
      m₂.map ((fun n : ℕ => (n : ℤ)) ∘ Int.toNat) = m₂.map id := by
        apply Multiset.map_congr rfl
        intro z hz
        exact Int.toNat_of_nonneg (nonneg₂ z hz)
      _ = m₂ := Multiset.map_id m₂
  have hnmem₁ : ∀ n ∈ m₁.map Int.toNat, n ∈ A := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hmem₁ z hz)
    simpa using ht
  have hnmem₂ : ∀ n ∈ m₂.map Int.toNat, n ∈ A := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hmem₂ z hz)
    simpa using ht
  have hnsum : (m₁.map Int.toNat).sum = (m₂.map Int.toNat).sum := by
    have hc : (((m₁.map Int.toNat).sum : ℕ) : ℤ) =
        (((m₂.map Int.toNat).sum : ℕ) : ℤ) := by
      simpa only [Nat.cast_multiset_sum, hid₁, hid₂] using hsum
    exact_mod_cast hc
  have heq := hA (m₁.map Int.toNat) (m₂.map Int.toNat)
    (by simpa using hm₁) (by simpa using hm₂) hnmem₁ hnmem₂ hnsum
  have hm := congrArg (fun m : Multiset ℕ => m.map (fun n : ℕ => (n : ℤ))) heq
  simpa only [hid₁, hid₂] using hm


/-- The matching bound applies directly to the natural-number condition in the
    specification, with all arithmetic differences taken in ℤ. -/
theorem spec_integer_fourReps_le {A : Finset ℕ} {y : ℤ} (hA : IsNatB3 A)
    (hy : ∀ u ∈ A, ∀ v ∈ A, y ≠ (u : ℤ) - (v : ℤ)) :
    (IndependentUpperMatching.FourReps (A.image (fun n : ℕ => (n : ℤ))) y).card
      ≤ 2 * A.card := by
  have hout : ∀ u ∈ A.image (fun n : ℕ => (n : ℤ)),
      ∀ v ∈ A.image (fun n : ℕ => (n : ℤ)), y ≠ u-v := by
    intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
    exact hy a ha b hb
  have h := IndependentUpperMatching.fourReps_card_le_twice (nat_b3_to_int A hA) hout
  have hc : (A.image (fun n : ℕ => (n : ℤ))).card = A.card :=
    Finset.card_image_of_injective A (Nat.cast_injective : Function.Injective (fun n : ℕ => (n : ℤ)))
  rw [hc] at h
  exact h

#print axioms spec_integer_fourReps_le
#print axioms nat_b3_to_int
end IndependentUpperBridge
