import Submission.Height

namespace Erdos126

theorem exists_diameter (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hA : A.Nonempty) :
    ∃ x ∈ A, ∃ z ∈ A, (∀ a ∈ A, ∀ b ∈ A, nsum a b ≤ nsum x z) ∧
      ∀ y ∈ A, nsum x z ≤ (nsum x y)^2 ∨ nsum x z ≤ (nsum z y)^2 := by
  obtain ⟨⟨x, z⟩, hxz, hmax⟩ :=
    (A ×ˢ A).exists_max_image (fun pair => nsum pair.1 pair.2) (hA.product hA)
  obtain ⟨hx, hz⟩ := Finset.mem_product.mp hxz
  refine ⟨x, hx, z, hz, fun a ha b hb => hmax (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩), ?_⟩
  intro y hy
  have ht := nsum_triangle (hpos x hx) (hpos y hy) (hpos z hz)
  rw [nsum_comm y z] at ht
  rcases le_total (nsum x y) (nsum z y) with h|h
  · right
    simpa only [pow_two] using ht.trans (Nat.mul_le_mul_right _ h)
  · left
    simpa only [pow_two] using ht.trans (Nat.mul_le_mul_left _ h)

end Erdos126
