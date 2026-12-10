import FormalConjecturesUtil

/-! # Local weighted block sieve for the rational-probe argument -/
namespace LocalBrun6
open Finset

noncomputable def volume (g : ℕ → ℝ) (B : Finset ℕ) : ℝ := ∏ p ∈ B, (1 - g p)
noncomputable def mass (g : ℕ → ℝ) (J : Finset ℕ) : ℝ := ∏ p ∈ J, g p
def modProd (J : Finset ℕ) : ℕ := ∏ p ∈ J, p
noncomputable def psum (r : ℕ) (B : Finset ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ j ∈ range r, (-1 : ℝ) ^ j * ∑ J ∈ B.powersetCard j, f J

noncomputable def count {X : Type*} (T : Finset X) (w : X → ℝ) (H : X → Finset ℕ)
    (P U : Finset ℕ) : ℝ :=
  ∑ t ∈ T, if Disjoint P (H t) ∧ U ⊆ H t then w t else 0

noncomputable def errSum (e : ℕ → ℝ) (P U : Finset ℕ) (D : ℕ) : ℝ :=
  ∑ K ∈ P.powerset with modProd K ≤ D, e (modProd (U ∪ K))

noncomputable def eps (j : ℕ) : ℝ := ((2 : ℝ)^(400*(j+1)))⁻¹
noncomputable def Approx {X : Type*} (T : Finset X) (w : X → ℝ) (H : X → Finset ℕ)
    (m : ℝ) (g e : ℕ → ℝ) (S P : Finset ℕ) (j D : ℕ) : Prop :=
  ∀ U ⊆ S, Disjoint U P → |count T w H P U - m * volume g P * mass g U| ≤
    m * volume g P * mass g U * eps j + errSum e P U D

end LocalBrun6
