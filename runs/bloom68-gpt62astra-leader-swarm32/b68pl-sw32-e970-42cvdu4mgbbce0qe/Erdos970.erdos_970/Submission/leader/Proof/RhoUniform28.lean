import Submission.Proof.ClipFiscal2
import Submission.Proof.ScaleAp28

/-! # Uniform dyadic AP bound for the restricted Möbius weight -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Ledger28
open Filter

/-- The true weighted restricted Möbius coefficient satisfies the ledger's dyadic
AP bound with exponent `0.25` and common constant `1`. -/
theorem rho_uniformAP (hfull : Shelf2.Full) (hs : Shelf2.Shelves) :
    UniformAP (fun (j : Set ℕ) (z : ℤ) ↦
      ResMob2.muS j z.toNat * ((z.toNat : ℝ) / z.toNat.totient)) 0.25 := by
  intro F T
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [Shelf2.ap_bound hfull hs F T] with m hm
  intro j q hq hQ
  have h := hm q hq hQ j
  simp only [Shelf2.coeff_eq] at h
  simp only [one_div, one_mul]
  apply ap_mono (Int.natCast_pos.mpr hq) le_rfl _ h
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  rw [← div_div]
  exact div_le_div_of_nonneg_right (div_le_self (Nat.cast_nonneg m) hq1)
    (pow_nonneg (Real.log_natCast_nonneg m) F)

end Erdos970.Ledger28
