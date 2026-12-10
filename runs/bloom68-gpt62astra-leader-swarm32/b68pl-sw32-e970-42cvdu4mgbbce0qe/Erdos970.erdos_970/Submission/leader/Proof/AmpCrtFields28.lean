import Submission.Proof.Amp29
import Submission.Proof.KeyCrt29
import Submission.Proof.DirectSize28

/-! # CRT units and the single-bank low price on a candidate ledger cell

This interface does not choose a cell or prove an identity for any bill. The
signed representative in `Data` is the cell's off-host class. It need not be
the `Lift.c` used to query a single combined modulus.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.AmpCrtFields28
open Finset HostFreeze29 Amp29 Ledger28
open scoped ArithmeticFunction.Moebius

/-- The signed unit and the three natural units have different sources:
`Legal.off` and `Data` supply the former; `Legal.unit` supplies the latter. -/
theorem legal_units {P : Finset ℕ} {F : Set ℕ} {v w s n t M : ℕ} {A b : ℤ}
    (data : CRT23.Data v A b P F) (h : KeyCrt29.Legal P F v w (s*n*t) M) :
    0 < w ∧ 0 < s ∧ IsCoprime ((v:ℤ)*b-A) ((v:ℤ)*w) ∧
      s.Coprime (v*w) ∧ n.Coprime (v*w) ∧ t.Coprime (v*w) := by
  have hw := (mem_Icc.mp h.hw).1
  have hs := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right (mem_Icc.mp h.hs).1)
  have hu := h.unit
  simp only [Nat.coprime_mul_iff_left] at hu
  exact ⟨hw, hs, by simpa only [neg_sub, Nat.cast_mul] using (CRT23.off_unit data hw h.off).neg_left,
    hu.1.1, hu.1.2, hu.2⟩

/-- The low branch pays the finite right-bank maximum **once**, even when
both tags are nontrivial. Both opened-index totient denominators remain. -/
theorem price_of_keys {C : Palette} {D D' : Arm} {R g r E E' p n p' t j k : ℕ}
    {d c ε Y : ℝ} (aux : Aux d c ε Y) (hR : (R : ℝ) ≤ Y^d)
    (hl : (E,p,n) ∈ keys C D j (g*r) (R/(g*r)))
    (hr : (E',p',t) ∈ keys C D' k (g*r) (R/(g*r))) :
    |((μ r : ℝ) * (offAmp j (g*r) E * offAmp k (g*r) E')) * (weight p * weight p')| *
        bankB (restBank C D' k (g*r) (R/(g*r))) ≤
      c^7 * (1+Real.log (Real.log Y))^7 * (j.totient:ℝ)⁻¹ * (k.totient:ℝ)⁻¹ := by
  obtain ⟨hK,hN⟩ := span_from_R hl hR
  simpa only [Low.Pref, frozenPref_eq, Low.B, div_eq_mul_inv, mul_inv_rev,
    mul_assoc, mul_left_comm, mul_comm] using (aux.occupied hK hN hl hr).1

/-- Constructor for the original f412 record on the literal eight-slot row.
`leg` can be the result of `KeyCrt29.pair_legal` on `hl` and `hr`.
Parent-provided `source` and `sizes` are passed through unchanged: there is
no AP estimate, reindexing, or physical discrepancy equality assumed here. -/
theorem sourced_of_legal {ι : Type*} {f : ι → ℤ → ℝ} {u : ClipCell}
    {C : Palette} {D D' : Arm} {P : Finset ℕ} {R g r E E' p n p' t j k M Y v T : ℕ}
    {A : ℤ} {i : ℕ × ℕ} {d c ε κ : ℝ}
    (data : CRT23.Data v A u.c P C.F)
    (leg : KeyCrt29.Legal P C.F v (offMod C g r E E') (matchMod C g r p n p' t) M)
    (aux : Aux d c ε Y) (hR : (R : ℝ) ≤ (Y:ℝ)^d)
    (hl : (E,p,n) ∈ keys C D j (g*r) (R/(g*r)))
    (hr : (E',p',t) ∈ keys C D' k (g*r) (R/(g*r)))
    (hw : u.w = offMod C g r E E') (hs : u.s = baseMod C g r * p * p')
    (hpref : u.pref = ((μ r : ℝ) * (offAmp j (g*r) E * offAmp k (g*r) E')) * (weight p * weight p'))
    (hb : u.b = fun m : ℤ ↦ BankControl29.coeff C D' k (g*r) (R/(g*r)) E' p' m.toNat)
    (hB : u.B = bankB (restBank C D' k (g*r) (R/(g*r))))
    (source : ∃ l : ι, ∃ a b : ℤ, ∀ m ∈ Icc (msize i : ℤ) (2*(msize i:ℤ)-1),
      u.a m = if m ∈ Icc a b then f l m else 0)
    (sizes : u.SourcedSizes κ (Real.log Y) Y v A i T) :
    u.Sourced f κ (Real.log Y) (c^7) Y v A ![g,r,E,E',p,p',j,k] i T 7 := by
  classical
  have he := (keys_iff.mp hl).1
  have hjK : 0 < j*(g*r) := (mem_filter.mp he).2.1.2.1
  have hK := Nat.pos_of_mul_pos_left hjK
  have hg := Nat.pos_of_mul_pos_right hK
  have hr₀ := Nat.pos_of_mul_pos_left hK
  have hmatch : baseMod C g r * p * p' * n * t = matchMod C g r p n p' t := by
    unfold matchMod; ac_rfl
  have leg' : KeyCrt29.Legal P C.F v u.w (u.s*n*t) M := by rwa [hw,hs,hmatch]
  obtain ⟨wp,sp,unit,_,_,_⟩ := legal_units data leg'
  refine { wp, sp, unit, factor := ?_, source, long := sizes.1, small := sizes.2.1,
           height := sizes.2.2, second := ?_, bp := ?_, cost := ?_ }
  · rw [hw,hs]
    change g*r^2*E*E'*p*p' = offMod C g r E E' * (baseMod C g r * p * p')
    simpa only [matchMod, mul_one, one_mul, mul_assoc, mul_left_comm, mul_comm] using
      modulus_eq C hg hr₀ E p 1 E' p' 1
  · intro m _
    rw [hb,hB]
    exact Low.coef_bound C D' k (g*r) (R/(g*r)) E' p' m
  · rw [hB]; exact zero_le_one.trans (bankB_one _)
  · rw [hpref,hB]
    exact price_of_keys aux hR hl hr

end Erdos970.AmpCrtFields28
