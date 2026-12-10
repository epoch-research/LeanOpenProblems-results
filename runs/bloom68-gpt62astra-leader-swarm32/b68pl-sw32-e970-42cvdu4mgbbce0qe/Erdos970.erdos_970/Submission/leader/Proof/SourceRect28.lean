import Submission.Proof.Reindex28
import Submission.Proof.AmpCrtFields28
import Submission.Proof.BankSource28

/-! # Sourcing the actual two-cofactor bank on a retained lower rectangle -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.SourceRect28
open Finset Filter Volume27 Dyad27 HostFreeze29 Ledger28 Reindex28

/-- The single analytic family, with the sign retained. -/
noncomputable abbrev rho (S : Set ℕ) (m : ℤ) : ℝ :=
  ResMob2.muS S m.toNat * ((m.toNat : ℝ) / m.toNat.totient)

/-- For the literal two-cofactor record, the signed class and every
non-size field follow from membership of *this* retained low address. -/
lemma of_active {C : Palette} {A B : Arm} {P : Finset ℕ} {b : Rect}
    {R j₀ j₁ : ℕ} {GR : Finset Pair} {mode : Shell → Bool}
    (hb : b ∈ occupied C A B R j₀ j₁ GR mode) (low : mode (shell b) = false)
    {v Y T : ℕ} {a c : ℤ} {κ d C₀ ε : ℝ}
    (crt : CRT23.Data v a c P C.F) (hA : A.allowed ⊆ (P : Set ℕ)) (hB : B.allowed ⊆ (P : Set ℕ))
    (aux : Amp29.Aux d C₀ ε Y) (hR : (R:ℝ) ≤ (Y:ℝ)^d) :
    let z := shell b
    let u : ClipCell := ⟨offMod C z.g z.r z.E z.E', baseMod C z.g z.r * b.a 4 * b.a 5, c,
      fun m : ℤ ↦ BankControl29.coeff C A z.j z.K (z.X R) z.E (b.a 4) m.toNat,
      fun m : ℤ ↦ BankControl29.coeff C B z.k z.K (z.X R) z.E' (b.a 5) m.toNat,
      shellPref z * axisPref b false, Amp29.bankB (restBank C B z.k z.K (z.X R))⟩
    u.SourcedSizes κ (Real.log Y) Y v a (idx b) T → u.Sourced rho κ (Real.log Y) (C₀^7) Y v a (row b) (idx b) T 7 := by
  classical
  intro z u sizes
  obtain ⟨_,_,_,hE,hE'⟩ := mem_shells.mp (mem_occupied.mp hb).1
  obtain ⟨p,n,p',t,hx,_,_,_,hpos,_,_,he,he',_⟩ := low_witness (active_low hb low)
  subst p; subst p'
  obtain ⟨hl,hr⟩ := mem_product.mp hx
  have leg := KeyCrt29.pair_legal crt hA hB (R:=R) (M:=R^2) le_rfl hE hE' hl hr
  refine AmpCrtFields28.sourced_of_legal (u:=u) (n:=n) (t:=t) crt leg aux hR (Amp29.keys_iff.mpr ⟨hE,hl⟩)
    (Amp29.keys_iff.mpr ⟨hE',hr⟩) rfl rfl rfl rfl rfl ?_ sizes
  have hjK : 0 < z.j*z.K := (mem_filter.mp hE).2.1.2.1
  exact bank_source C A (Nat.pos_of_mul_pos_right hjK) (Nat.pos_of_mul_pos_left hjK)
    (mem_Icc.mp (mem_filter.mp hE).1).1 hpos.1 (msize (idx b))

end Erdos970.SourceRect28
