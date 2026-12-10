import FormalConjecturesUtil

/-! Integral open flow relations. A triple records initial input, differences at the splits,
and the flow which does not reach a successful exit. -/
namespace E1Walk

abbrev Triple (ι : Type) := ℤ × ((ι → ℤ) × ℤ)

def bits {ι : Type} (b : ι → Bool) : ι → ℤ := fun i => (b i).toNat

structure Episode (ι : Type) [Fintype ι] where
  flow : AddSubgroup (Triple ι)
  H : ℕ
  u : ℕ
  posH : 0 < H
  posu : 0 < u
  axis : ((H : ℤ), (0, (u : ℤ))) ∈ flow
  axis_eq : ∀ (h f : ℤ), (h, (0, f)) ∈ flow → (H : ℤ)*f = (u : ℤ)*h
  cover : ∀ (h : ℤ) (d : ι → ℤ), ∃ (b : ι → Bool) (f : ℤ), (h, (d - bits b, f)) ∈ flow
  sound : ∀ (h : ℤ) (d : ι → ℤ) (f : ℤ), (h, (d, f)) ∈ flow →
    (∀ i, |d i| ≤ 1) → 0 ≤ h → 0 ≤ f ∧ f ≤ h ∧
      (h = 0 → d = 0) ∧ (f = 0 → ∑ i, d i = h)

end E1Walk
