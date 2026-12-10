import Submission.Proof.LinePack125Core

/-! # Normalized numerical target banks

Ready-made weights and window certificates for the uniform law of Common and
the normalized prime-reciprocal law of Cloud. No estimate for the number of
primes in an interval is assumed by the geometry.
-/
namespace Erdos970.Research.LinePack125
open Finset

theorem Bank.uniform_window {Q : Finset ℕ} (h : Q.Nonempty) (hp : ∀ q ∈ Q, Nat.Prime q)
    {Y : ℕ} (hY : 1 < Y) (lower : ∀ q ∈ Q, Y ≤ q) :
    Window (Bank.uniform Q h hp) Y (1 / (Q.card : ℚ)) := ⟨hY, lower, fun _ _ => le_rfl⟩

def recipMass (Q : Finset ℕ) : ℚ := ∑ q ∈ Q, 1 / (q : ℚ)

theorem recipMass_pos {Q : Finset ℕ} (h : Q.Nonempty) (hp : ∀ q ∈ Q, Nat.Prime q) :
    0 < recipMass Q := sum_pos (fun q hq => one_div_pos.mpr (by exact_mod_cast (hp q hq).pos)) h

def Bank.reciprocal (Q : Finset ℕ) (h : Q.Nonempty) (hp : ∀ q ∈ Q, Nat.Prime q) : Bank where
  Q := Q
  prime := hp
  weight := fun q => (1/(q : ℚ))/recipMass Q
  nonneg := by intro q _; have := recipMass_pos h hp; positivity
  total := by rw [← sum_div]; exact div_self (recipMass_pos h hp).ne'

theorem Bank.reciprocal_window {Q : Finset ℕ} (h : Q.Nonempty) (hp : ∀ q ∈ Q, Nat.Prime q)
    {Y : ℕ} (hY : 1 < Y) (lower : ∀ q ∈ Q, Y ≤ q) :
    Window (Bank.reciprocal Q h hp) Y (1 / (Y : ℚ) / recipMass Q) := by
  refine ⟨hY, lower, ?_⟩
  intro q hq
  exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by exact_mod_cast (show 0 < Y by omega))
    (by exact_mod_cast lower q hq)) (recipMass_pos h hp).le

/-- The (13) compatibility hypothesis follows directly from the physical
index congruence at hit targets. `r` is common, `c p` is the actual joint
representative, and `target q` is the installed physical digit. An erased
nonunit target needs no inverse. -/
theorem compatible_of_physical {X : OwnerBox} {B : Bank} {g : Glyph} {M : Menu}
    {m : ℕ} {r : ℤ} {c : ℕ → ℤ} {target : (q : ℕ) → ZMod q}
    (origin : ∀ p ∈ X.H, c p = r + m * X.a p)
    (unit : ∀ q ∈ B.Q, (M q).Nonempty → IsUnit (m : ZMod q))
    (indexEq : ∀ p ∈ X.H, ∀ q ∈ B.Q, g q p ∈ M q → (c p : ZMod q) + (p * m : ℕ) * g q p = target q) :
    Compatible X B g (fun q => (target q - (r : ZMod q)) * (m : ZMod q)⁻¹) M := by
  intro p hp q hq hit
  let : Fact q.Prime := ⟨B.prime q hq⟩
  have mu := unit q hq ⟨_, hit⟩
  have eqn := indexEq _ hp _ hq hit
  rw [origin _ hp] at eqn
  push_cast at eqn
  apply mu.mul_right_cancel
  rw [mul_assoc, inv_mul_cancel₀ mu.ne_zero, mul_one]
  linear_combination eqn

end Erdos970.Research.LinePack125
