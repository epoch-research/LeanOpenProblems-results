import Submission.Proof.PaidCells4

/-! A single length threshold for every paid host shape, all query sets, and all
non-direct rectangles of the signed near-boundary Selberg sum. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Filter Finset Real
namespace Erdos970.Cell4
open HostFreeze29 HostScale31 HostCells31 Dyad27 Volume27
noncomputable section

/-- All analytic preliminary conditions on the signed coefficients are discharged
before seeing even the radius or the selected rectangle. -/
theorem nondirect : ∀ᶠ Y : ℕ in atTop, ∀ {rad δ₀ δ : ℝ} {J τ D v M : ℕ} {a c : ℤ}
    {P : Finset ℕ} {C : Palette} {A B : Arm} {b : Rect},
    HostPay31.Run rad δ₀ Y J τ D → b ∈ occ rad Y v C A B → ¬IsDirect Y J v a C b →
    Inputs Y J τ D v a C δ b → CRT23.Data v a c P C.F → ∀ L : CRT23.Lift M v a c P C.F,
    (HostPay31.upper rad Y)^2 ≤ M → A.allowed ⊆ (P:Set ℕ) → B.allowed ⊆ (P:Set ℕ) →
    |bill C A B (HostPay31.upper rad Y) (mode Y v C)
       (fun q ↦ Masked23.clippedErr 1 Y (CRT23.anchor 1 a v) q L.c) b| ≤
        (log Y * HostPay31.fee τ D) * b.vol := by
  obtain ⟨C₁,_hC,haux⟩ := Amp29.eventually_aux (d:=1) (by norm_num)
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (haux (ε:=1) (by norm_num))
  filter_upwards [h] with Y hu
  intro rad δ₀ δ J τ D v M a c P C A B b pay hmem nd inp data L hM hA hB
  exact paid_cell pay hu hmem nd inp data L hM hA hB

#print axioms nondirect
end
end Erdos970.Cell4
