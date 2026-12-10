import FormalConjecturesUtil

/-!
# A conditional density-increment iteration

This module proves only the abstract iteration principle. It does not establish
that the geometric density increment required for Erdős 101 exists.
-/

namespace DensityIncrement

/-- Iterate an actual density increment while retaining enough size to apply it.
The threshold `R / c ^ k` explicitly accounts for all `k` size losses. -/
theorem iterate {α : Type*} (size density : α → ℝ) (P : α → Prop)
    {c a δ R : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 1 ≤ a)
    (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (step : ∀ x, P x → R ≤ size x → δ ≤ density x →
      ∃ y, P y ∧ c * size x ≤ size y ∧ a * density x ≤ density y)
    (k : ℕ) (x : α) (hx : P x) (hs : R / c ^ k ≤ size x)
    (hd : δ ≤ density x) :
    ∃ y, P y ∧ a ^ k * density x ≤ density y := by
  induction k generalizing x with
  | zero => exact ⟨x, hx, by simp⟩
  | succ k ih =>
    have hx₀ : 0 ≤ size x := (div_nonneg hR (pow_nonneg hc.le _)).trans hs
    have hprod : R ≤ size x * c ^ (k + 1) :=
      (div_le_iff₀ (pow_pos hc _)).mp hs
    have hlarge : R ≤ size x := hprod.trans
      (mul_le_of_le_one_right hx₀ (pow_le_one₀ hc.le hc₁))
    obtain ⟨y, hy, hys, hyd⟩ := step x hx hlarge hd
    have hys' : R / c ^ k ≤ size y := by
      apply (div_le_iff₀ (pow_pos hc k)).mpr
      calc
        R ≤ size x * c ^ (k + 1) := hprod
        _ = (c * size x) * c ^ k := by ring
        _ ≤ size y * c ^ k := mul_le_mul_of_nonneg_right hys (pow_nonneg hc.le _)
    have hyd' : δ ≤ density y := by
      have hxnonneg : 0 ≤ density x := hδ.trans hd
      calc
        δ ≤ density x := hd
        _ ≤ a * density x := by nlinarith
        _ ≤ density y := hyd
    obtain ⟨z, hz, hzd⟩ := ih y hy hys' hyd'
    refine ⟨z, hz, ?_⟩
    calc
      a ^ (k + 1) * density x = a ^ k * (a * density x) := by ring
      _ ≤ a ^ k * density y := mul_le_mul_of_nonneg_left hyd (pow_nonneg (by linarith) _)
      _ ≤ density z := hzd

/-- A uniform positive-factor macroscopic increment and a global density bound
exclude every sufficiently large object of density at least `δ`. -/
theorem eventually_density_lt {α : Type*} (size density : α → ℝ) (P : α → Prop)
    {c a δ R B : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1) (ha : 1 < a)
    (hδ : 0 < δ) (hR : 0 ≤ R)
    (bound : ∀ x, P x → density x ≤ B)
    (step : ∀ x, P x → R ≤ size x → δ ≤ density x →
      ∃ y, P y ∧ c * size x ≤ size y ∧ a * density x ≤ density y) :
    ∃ M : ℝ, ∀ x, P x → M ≤ size x → density x < δ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / δ) ha
  have hk' : B < a ^ k * δ := (div_lt_iff₀ hδ).mp hk
  refine ⟨R / c ^ k, ?_⟩
  intro x hx hs
  by_contra h
  have hd : δ ≤ density x := le_of_not_gt h
  obtain ⟨y, hy, hyd⟩ := iterate size density P hc hc₁ ha.le hδ.le hR step k x hx hs hd
  have : a ^ k * δ ≤ density y :=
    (mul_le_mul_of_nonneg_left hd (pow_nonneg (by linarith) k)).trans hyd
  exact (not_lt_of_ge (this.trans (bound y hy))) hk'

end DensityIncrement
