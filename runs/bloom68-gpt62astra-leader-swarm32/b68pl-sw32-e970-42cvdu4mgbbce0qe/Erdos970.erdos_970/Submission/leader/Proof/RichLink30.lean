import Submission.Proof.Rich30
import Submission.Proof.Fiscal2

/-! # The rich-shelf input to the restricted Möbius estimate -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.RichLink30
open Filter Restrict30

theorem actualShelves : Erdos970.Shelf2.Shelves := by
  intro C
  refine ⟨12, by norm_num, ?_⟩
  filter_upwards [Rich30.shelves C (σ := 0.44) (by norm_num)] with x hx
  intro q hq hQ S
  obtain ⟨T, hT, hcard⟩ := hx q hq hQ S
  have ht : Shelf2.Thin T x q 12 := by
    intro a b u hlen
    have hab : a ≤ b := Nat.cast_le.mp <| sub_nonneg.mp <|
      (Real.rpow_nonneg (Nat.cast_nonneg x) _).trans hlen
    rw [← Nat.cast_sub hab] at hlen ⊢
    exact hcard a b u hlen
  rcases hT with rfl | rfl
  · exact Or.inl ht
  · exact Or.inr ht

theorem weighted (hfull : Shelf2.Full) (F K : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ y q : ℕ, x ≤ y → y ≤ 2*x → 0 < q → (q:ℝ) ≤ (Real.log x)^K →
      (x:ℝ)/(Real.log x)^F ≤ (y:ℝ)-x → ∀ (S : Set ℕ) (r : (ZMod q)ˣ),
      |∑ n ∈ ap x y r, mu S n * ((n:ℝ)/n.totient)| ≤ ((y:ℝ)-x)/((q:ℝ)*(Real.log x)^(0.25:ℝ)) :=
  Shelf2.weighted hfull actualShelves F K

end Erdos970.RichLink30
