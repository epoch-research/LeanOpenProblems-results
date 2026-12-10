import Submission.Proof.NatFloor4
import Submission.Proof.CellSheet4
import Submission.Proof.AmpShell4
import Submission.Proof.HostCells31

/-! # Payment of every true non-direct signed host cell

The conclusion is the actual clipped, lifted Selberg bill with the original occupied
rectangles and a single uniform price. No cancellation or per-modulus comparison is
assumed. The endpoint threshold inputs come from `HostCells31.select`. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset Real
namespace Erdos970.Cell4
open HostFreeze29 HostScale31 HostCells31 Dyad27 Volume27
noncomputable section

lemma cost_eq_fee (τ D : ℕ) : cost τ D = HostPay31.fee τ D := by unfold cost HostPay31.fee; ring

private lemma strong_width {B : NatBox} {Y:ℝ} {τ D:ℕ} (sel : B.BigInput Y τ D) : 2 < B.p := by
  obtain ⟨X,_,hX,hM,_⟩ := sel
  have h4 : 2 < 8^20 := by decide
  exact h4.trans_le ((Nat.pow_le_pow_left hX _).trans hM)

variable {C : Palette} {A B : Arm} {v Y J τ D M : ℕ} {a c : ℤ} {P : Finset ℕ}
  {rad δ₀ δ C₁ : ℝ} {b : Rect}
local notation "R₀" => HostPay31.upper rad Y
local notation "z₀" => shell b
local notation "mode₀" => mode Y v C
local notation "A₀" => HostCells31.box C v a b

/-- Exact non-direct bill receipt with the paid numerical selector output `inp`. -/
theorem paid_cell (pay : HostPay31.Run rad δ₀ Y J τ D) (aux : Amp29.Aux 1 C₁ 1 Y)
    (hmem : b∈occ rad Y v C A B) (nd : ¬IsDirect Y J v a C b) (inp : Inputs Y J τ D v a C δ b)
    (data : CRT23.Data v a c P C.F) (L : CRT23.Lift M v a c P C.F) (hM : R₀^2 ≤ M)
    (hA : A.allowed ⊆ (P:Set ℕ)) (hB : B.allowed ⊆ (P:Set ℕ)) :
    |bill C A B R₀ mode₀ (fun q ↦ Masked23.clippedErr 1 Y (CRT23.anchor 1 a v) q L.c) b| ≤
      (log Y * HostPay31.fee τ D) * b.vol := by
  let F := fun q ↦ Masked23.clippedErr 1 Y (CRT23.anchor 1 a v) q L.c
  obtain ⟨hs,act⟩ := mem_occupied.mp hmem
  obtain ⟨_,_,_,he,he'⟩ := mem_shells.mp hs
  have hR : (R₀:ℝ) ≤ (Y:ℝ)^(1:ℝ) := by simpa using pay.rad.ry
  have hτ := pay.pay.tau; have hD := pay.pay.Dpos
  have tp : 0<τ := by omega
  have hlog := zero_le_one.trans aux.large
  have hfee : 0 ≤ HostPay31.fee τ D := by unfold HostPay31.fee; positivity
  have hc := inp.factors
  change b ∈ active C A B R₀ z₀ (mode₀ z₀) at act
  change |bill C A B R₀ mode₀ F b| ≤ _
  cases hm : mode₀ z₀ with
  | true =>
    rw [hm] at hc act
    let Z := A₀ true
    have sel := inp.high hm
    have route : Z.period ≠ 1 := (NatBox.big_nontrivial Z hc (by omega) sel).ne'
    obtain ⟨U,V,hU,hV,hu,hb,hp⟩ := high_amp aux hR act he he'
    obtain ⟨sh⟩ := high_sheet act he he' data L hM hA hB hc.V (Or.inl route) hU hV hu hb
      (tag_bins_prime_of_two_lt (strong_width sel))
    apply bill_of_cell hm hlog hfee hp
    have s : Sheet true Z.p Z.n Z.off Z.hiBase Z.v Y Z.A c (cell C A B R₀ b true (test C z₀ F)) U V := by
      change Sheet true _ _ _ (baseMod C (z₀).g (z₀).r * b.a 5 * b.a 6) _ _ _ _ _ _ _
      rw [mul_assoc]; exact sh
    rw [←cost_eq_fee]; exact high_bound s hc.V tp hD sel
  | false =>
    rw [hm] at hc act
    let Z := A₀ false
    have sel := inp.low_nondirect nd hm
    have route : v * offMod C (z₀).g (z₀).r (z₀).E (z₀).E' ≠ 1 ∨ (v:ℤ)*Y < max |a| |(v:ℤ)*Y-a| := by
      rcases sel with m|⟨f,_⟩
      · exact Or.inl (NatBox.mod_nontrivial Z hτ hD m).ne'
      · exact Or.inr (height_route (B:=Z) hc.V f)
    obtain ⟨U,V,hU,hV,hu,hb,hp⟩ := low_amp aux hR act he he'
    obtain ⟨sh⟩ := low_sheet act he he' data L hM hA hB hc.V route hU hV hu hb
    apply bill_of_cell hm hlog hfee hp
    have s : Sheet false Z.n Z.t Z.off Z.loBase Z.v Y Z.A c (cell C A B R₀ b false (test C z₀ F)) U V := by
      change Sheet false _ _ _ (baseMod C (z₀).g (z₀).r * b.a 4 * b.a 5) _ _ _ _ _ _ _
      rw [mul_assoc]; exact sh
    rcases sel with m|⟨_,amp⟩
    · rw [←cost_eq_fee]; exact mod_bound s hc.V tp hD m
    · rw [←cost_eq_fee]; exact far_bound s hc.V tp pay.far.1 hc.N hc.T amp

#print axioms paid_cell
end
end Erdos970.Cell4
