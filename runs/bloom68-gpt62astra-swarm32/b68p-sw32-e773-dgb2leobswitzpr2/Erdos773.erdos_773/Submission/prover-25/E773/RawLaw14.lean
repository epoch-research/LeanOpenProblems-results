import Submission.E773.ReflectAnchor19

/-! # The physical unrounded simultaneous branch target -/

namespace E773

/-- The output labels of the physical extraction, with their actual common branch.
`J` allows separate threshold/density/trim exponents to be absorbed in one power. -/
structure RawHits {l : ℕ} (J : ℕ) (B : PrimeBand l) (R : Finset (Ang × ℤ))
    (zD zU zV : RF) : Prop where
  board : R ⊆ B.angles ×ˢ kBox l
  nonzero : ∀ y ∈ R, y.2 ≠ 0
  mass : bigN l ≤ J * R.card
  geom : ∀ y ∈ R, 0<y.1.2 ∧ y.1.2<y.1.1 ∧ y.1.1≤(short l:ℤ) ∧
    (height l:ℤ)≤(J:ℤ)*U y.1 ∧ (height l:ℤ)≤(J:ℤ)*V y.1 ∧ IsCoprime (U y.1) (V y.1)
  lag : ∀ y ∈ R, D y.1 * y.2 ∈ box (bigN l)
  hits : ∀ y ∈ R, ∃ t : T,
    1/(J:ℝ) ≤ ‖W (bigN l) zD (D y.1 * y.2) (D y.1 • t)‖ ∧
    1/(J:ℝ) ≤ ‖W (bigN l) zU (U y.1 * y.2) (-(U y.1 • t))‖ ∧
    1/(J:ℝ) ≤ ‖W (bigN l) zV (V y.1 * y.2) (-(V y.1 • t))‖

/-- Large first-anchor averages give true unrounded branch hits. `onPos` makes both
spectator inputs positive-supported. There is no hypothesis on the first-slot bias. -/
def RawLaw : Prop := ∃ E : ℕ, 0 < E ∧ ∀ (l K : ℕ) (B : PrimeBand l),
  Budget l K → B.enough K → K^E ≤ l → ∀ (s : Bool) (f₁ f₂ f₃ f₄ : RF),
  supp (pos (bigN l)) f₁ → supp (pos (bigN l)) f₂ →
  supp (Reflect19.win (bigN l) s) f₃ → supp (Reflect19.win (bigN l) s) f₄ →
  l2sq (bigN l) f₁ ≤ 1 → l2sq (bigN l) f₂ ≤ 1 →
  (∀ n, |f₃ n| ≤ 1) → (∀ n, |f₄ n| ≤ 1) →
  (K:ℝ)⁻¹ < avg B.angles (fun a => |form (bigN l) a f₁ f₂ f₃ f₄|) →
  ∃ R : Finset (Ang × ℤ), RawHits (K^E) B R (Reflect19.onPos s f₃) (Reflect19.onPos s f₄) f₁

end E773
