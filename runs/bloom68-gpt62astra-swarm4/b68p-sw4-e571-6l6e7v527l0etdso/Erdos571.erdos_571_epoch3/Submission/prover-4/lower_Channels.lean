import Submission.lower_Separation

/-! Polynomial sampling with one channel per base-field parameter. -/

namespace Erdos571.LowerChannels

open Erdos571.LowerSeparation

/-- Coefficients of `a` polynomials, built out of degree-`<m` univariate
    channels indexed by all base-field parameters. -/
abbrev Coeff (k : Type*) (a m : ℕ) := (Fin a × k) × Fin m

/-- A polynomial is a sum of univariate channels, each applied to a linear
    projection. Any small set of distinct nodes can be interpolated on one channel. -/
noncomputable def value {k R : Type*} [CommSemiring k] [Fintype k] [CommSemiring R]
    {a m d : ℕ} (φ : k →+* R) (c : Coeff k a m → R) (z : Fin d → R) (i : Fin a) : R :=
  ∑ η : k, lin (lin (φ η) z) (fun j ↦ c ((i, η), j))

@[simp] theorem map_lin {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {d : ℕ} (x : R) (z : Fin d → R) : f (lin x z) = lin (f x) (fun j ↦ f (z j)) := by
  simp [lin_apply]

@[simp] theorem map_value {k R S : Type*} [CommSemiring k] [Fintype k] [CommSemiring R]
    [CommSemiring S] {a m d : ℕ} (φ : k →+* R) (f : R →+* S)
    (c : Coeff k a m → R) (z : Fin d → R) (i : Fin a) :
    f (value φ c z i) = value (f.comp φ) (fun j ↦ f (c j)) (fun j ↦ f (z j)) i := by
  simp [value]

end Erdos571.LowerChannels
