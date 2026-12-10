import Submission.Framework

/-!
# Primitive normalization of a positive sum-supported set

Dividing every element by the finite set's gcd preserves positivity and
cardinality, makes the gcd equal to one, and leaves every new pair sum supported
on the same prescribed set `S`. No equality of exact prime supports is needed.
-/

namespace SumSupport

/-- A nonempty positive sum-supported set can be made primitive without changing
its cardinality or the prescribed prime support. -/
theorem exists_primitive_normalization (A S : Finset ℕ)
    (hpos : Positive A) (hsup : SumSupported A S) (hA : A.Nonempty) :
    ∃ B : Finset ℕ, Positive B ∧ Primitive B ∧ SumSupported B S ∧ B.card = A.card := by
  obtain ⟨a₀, ha₀⟩ := hA
  let g := A.gcd id
  have hg : 0 < g := Nat.pos_of_ne_zero
    (Finset.gcd_ne_zero_iff.mpr ⟨a₀, ha₀, ne_of_gt (hpos a₀ ha₀)⟩)
  have hdiv {a : ℕ} (ha : a ∈ A) : g ∣ a := Finset.gcd_dvd ha
  refine ⟨A.image (fun a => a / g), ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact Nat.div_pos (Nat.le_of_dvd (hpos a ha) (hdiv ha)) hg
  · unfold Primitive
    rw [Finset.gcd_image]
    exact Finset.gcd_div_id_eq_one ha₀ (ne_of_gt (hpos a₀ ha₀))
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hab : a ≠ b := fun h => hxy (congrArg (fun t => t / g) h)
    apply (hsup a ha b hb hab).of_dvd
    refine ⟨g, ?_⟩
    rw [Nat.add_mul, Nat.div_mul_cancel (hdiv ha), Nat.div_mul_cancel (hdiv hb)]
  · apply Finset.card_image_iff.mpr
    intro a ha b hb hab
    exact (Nat.div_left_inj (hdiv ha) (hdiv hb)).mp hab

end SumSupport
