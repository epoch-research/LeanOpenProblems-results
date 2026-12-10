import Submission.Proof.HostCells31
import Submission.Proof.SourceRect28

/-! # The finite direct schedule on occupied host rectangles

The two numerical receipts have different sources: the direct filter supplies
`LowInput`, while the selected low orientation supplies the first cofactor's
length. The ledger uses the fixed exponent `110 * J` and the original tag set
`C.T`. The CRT query set `P` need not be that tag set.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.HostReady28
open Finset Volume27 HostFreeze29 Dyad27 HostCells31 Ledger28 Reindex28
open scoped Classical

variable {rad δ₀ δ : ℝ} {J Y τ D v : ℕ} {a : ℤ} {C : Palette} {A B : Arm} {b : Rect}

/-- Membership in the native direct branch forces the two-cofactor orientation. -/
theorem mode_false (hd : IsDirect Y J v a C b) : mode Y v C (shell b) = false := hd.1

/-- The only identifications needed for these three fields are the *literal*
moduli of the low cell. In particular the matched modulus includes both tags. -/
theorem sizes (paid : HostPay31.Run rad δ₀ Y J τ D) (hd : IsDirect Y J v a C b)
    (inp : Inputs Y J τ D v a C δ b) {u : ClipCell}
    (hw : u.w = offMod C (shell b).g (shell b).r (shell b).E (shell b).E')
    (hs : u.s = baseMod C (shell b).g (shell b).r * b.a 4 * b.a 5) :
    u.SourcedSizes (12/25) (Real.log Y) Y v a (idx b) (110*J) :=
  low_input_sizes (D := box C v a b false) (Nat.mul_le_mul_right J (by decide : 108 ≤ 110))
    (by linarith only [paid.rad.l]) (inp.low hd.1).2.1 hd.2 hw hs rfl rfl

/-- The two off factors fit the *same* original (unreduced) period, which
itself fits the scheduling ceiling. No comparison with a tag prime is needed. -/
theorem period_bounds (paid : HostPay31.Run rad δ₀ Y J τ D) (hd : IsDirect Y J v a C b)
    (inp : Inputs Y J τ D v a C δ b) :
    let z := shell b
    let q := v * offMod C z.g z.r z.E z.E'
    z.E ≤ q ∧ z.E' ≤ q ∧ q ≤ HostPay31.direct J Y := by
  intro z q
  have f := (inp.low hd.1).1
  have hlog : 1 ≤ Real.log (Y : ℝ) := by linarith only [paid.rad.l]
  have hp : q ≤ HostPay31.direct J Y := (HostPay31.direct_box (one_le_pow₀ hlog) f hd.2).1
  have hz : 0 < part C.Fᶜ (z.g*z.r^2) := (on_part ..).1
  have hw : offMod C z.g z.r z.E z.E' ≤ q := Nat.le_mul_of_pos_left _ f.V
  have hE : z.E ≤ offMod C z.g z.r z.E z.E' :=
    (Nat.le_mul_of_pos_left z.E hz).trans (Nat.le_mul_of_pos_right _ f.E')
  have hE' : z.E' ≤ offMod C z.g z.r z.E z.E' :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hz f.E)
  exact ⟨hE.trans hw, hE'.trans hw, hp⟩

/-- The four outer ranges come from the actual occupied shell; the tag slots
(including the baseline dummy `1`) come from its low witness. -/
theorem row_allowed (paid : HostPay31.Run rad δ₀ Y J τ D) (hb : b ∈ occ rad Y v C A B)
    (hd : IsDirect Y J v a C b) (inp : Inputs Y J τ D v a C δ b) :
    ∀ k, row b k ∈ allowed (HostPay31.direct J Y) C.T k := by
  obtain ⟨hgr, hj, hk, _, _⟩ := mem_shells.mp (mem_occupied.mp hb).1
  obtain ⟨hg, hr⟩ := mem_product.mp hgr
  obtain ⟨he, he', hq⟩ := period_bounds paid hd inp
  have layer {n : ℕ} (hn : n ∈ Icc 1 (min (HostPay31.upper rad Y) (HostPay31.tr rad Y))) :
      n ≤ HostPay31.direct J Y := (mem_Icc.mp hn).2.trans ((min_le_right ..).trans paid.cap.tr_le)
  exact row_allowed_of_low (active_low hb hd.1) Subset.rfl (layer hg) (layer hr)
    (he.trans hq) (he'.trans hq) ((mem_Icc.mp hj).2.trans paid.cap.idx_le)
    ((mem_Icc.mp hk).2.trans paid.cap.idx_le)

/-- The two actual parents hit their levels at the physical upper radius. -/
theorem levels (hb : b ∈ occ rad Y v C A B) (hd : IsDirect Y J v a C b)
    (hcut : HostPay31.cut rad Y ≤ min A.mLo B.mLo) :
    idx b ∈ Ledger28.levels (HostPay31.cut rad Y) (HostPay31.upper rad Y) (arm1 (row b)) ×ˢ
      Ledger28.levels (HostPay31.cut rad Y) (HostPay31.upper rad Y) (arm2 (row b)) :=
  levels_of_low_radius (active_low hb hd.1) hcut

/-- Sourcing the exact signed banks of `SourceRect28.of_active`. The needed
radius bound at `d = 1` is already in the paid run. No new cell is defined. -/
theorem sourced (paid : HostPay31.Run rad δ₀ Y J τ D) (hb : b ∈ occ rad Y v C A B)
    (hd : IsDirect Y J v a C b) (inp : Inputs Y J τ D v a C δ b)
    {P : Finset ℕ} {c : ℤ} {C₀ ε : ℝ} (crt : CRT23.Data v a c P C.F)
    (hA : A.allowed ⊆ (P : Set ℕ)) (hB : B.allowed ⊆ (P : Set ℕ))
    (aux : Amp29.Aux 1 C₀ ε Y) :
    let z := shell b
    let R := HostPay31.upper rad Y
    let u : ClipCell := ⟨offMod C z.g z.r z.E z.E', baseMod C z.g z.r * b.a 4 * b.a 5, c,
      fun m : ℤ ↦ BankControl29.coeff C A z.j z.K (z.X R) z.E (b.a 4) m.toNat,
      fun m : ℤ ↦ BankControl29.coeff C B z.k z.K (z.X R) z.E' (b.a 5) m.toNat,
      shellPref z * axisPref b false, Amp29.bankB (restBank C B z.k z.K (z.X R))⟩
    u.Sourced SourceRect28.rho (12/25) (Real.log Y) (C₀^7) Y v a (row b) (idx b) (110*J) 7 := by
  apply SourceRect28.of_active hb hd.1 crt hA hB aux (by simpa only [Real.rpow_one] using paid.rad.ry)
  exact sizes paid hd inp rfl rfl

/-- The geometric inputs to the low reindexer for **any subset of the actual
direct filter**. The scheduler's `Inputs` need only be supplied on this subset. -/
theorem on_subset (paid : HostPay31.Run rad δ₀ Y J τ D) {S : Finset Rect}
    (hS : S ⊆ (occ rad Y v C A B).filter (IsDirect Y J v a C))
    (inp : ∀ b ∈ S, Inputs Y J τ D v a C δ b) (hcut : HostPay31.cut rad Y ≤ min A.mLo B.mLo) :
    S ⊆ occ rad Y v C A B ∧
    (∀ b ∈ S, mode Y v C (shell b) = false) ∧
    (∀ b ∈ S, ∀ k, row b k ∈ allowed (HostPay31.direct J Y) C.T k) ∧
    (∀ b ∈ S, idx b ∈ Ledger28.levels (HostPay31.cut rad Y) (HostPay31.upper rad Y) (arm1 (row b)) ×ˢ
      Ledger28.levels (HostPay31.cut rad Y) (HostPay31.upper rad Y) (arm2 (row b))) := by
  have h b (hb : b ∈ S) := mem_filter.mp (hS hb)
  exact ⟨fun _ hb ↦ (h _ hb).1, fun b hb ↦ mode_false (h b hb).2,
    fun b hb ↦ row_allowed paid (h b hb).1 (h b hb).2 (inp b hb),
    fun b hb ↦ levels (h b hb).1 (h b hb).2 hcut⟩

end Erdos970.HostReady28
