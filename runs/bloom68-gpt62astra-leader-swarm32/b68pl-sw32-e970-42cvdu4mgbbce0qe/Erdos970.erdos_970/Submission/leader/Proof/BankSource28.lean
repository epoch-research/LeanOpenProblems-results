import Submission.Proof.BankControl29
import Submission.Proof.ScaleAp28

/-! # The integer interval sourcing the true frozen bank coefficient -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Ledger28
open Finset HostFreeze29

/-- `coeff_eq`'s natural slab gives the same integer interval even at negative
inputs: its lower endpoint is strictly positive whereas `m.toNat` is then zero. -/
theorem bank_coeff_eq_Icc (C : Palette) (A : Arm) {j K X E p : ℕ}
    (hj : 0 < j) (hK : 0 < K) (hE : 0 < E) (hp : 0 < p) (m : ℤ) :
    BankControl29.coeff C A j K X E p m.toNat =
      if m ∈ Icc (BankControl29.low A j K E p : ℤ) (BankControl29.high A j K X E p : ℤ) then
        ResMob2.muS (BankControl29.allowed C A j K) m.toNat * ((m.toNat : ℝ) / m.toNat.totient)
      else 0 := by
  rw [BankControl29.coeff_eq C A hj hK hE hp]
  have hpos : 0 < BankControl29.low A j K E p := Nat.succ_pos _
  have hcut : BankControl29.low A j K E p ≤ m.toNat ∧ m.toNat ≤ BankControl29.high A j K X E p ↔
      (BankControl29.low A j K E p : ℤ) ≤ m ∧ m ≤ (BankControl29.high A j K X E p : ℤ) := by omega
  simp only [hcut, mem_Icc, BankControl29.rho, mul_div_assoc]

/-- The `ClipCell.Sourced.source` field for the literal `BankControl29.coeff`
first amplitude, in the family of `rho_uniformAP`. No dyad size hypothesis. -/
theorem bank_source (C : Palette) (A : Arm) {j K X E p : ℕ}
    (hj : 0 < j) (hK : 0 < K) (hE : 0 < E) (hp : 0 < p) (M : ℕ) :
    ∃ (S : Set ℕ) (l r : ℤ), ∀ m ∈ Icc (M : ℤ) (2 * (M : ℤ) - 1),
      BankControl29.coeff C A j K X E p m.toNat = if m ∈ Icc l r then
        ResMob2.muS S m.toNat * ((m.toNat : ℝ) / m.toNat.totient) else 0 :=
  ⟨BankControl29.allowed C A j K, BankControl29.low A j K E p, BankControl29.high A j K X E p,
    fun m _ ↦ bank_coeff_eq_Icc C A hj hK hE hp m⟩

end Erdos970.Ledger28
