import Submission.R970.FieldBox10
import Submission.R970.SignedPacket10
import Submission.R970.ExceptionRates9

/-! # End-to-end physical box consumer on the original signed translate

The `SignedPacket10.Clean` import is Mathlib-only, so the mode and family
constructors need not import the large/small graph stack. The paid conclusion
is the very same pair of fields (certificate and physical cap) as used in
`F185.Family.Clean` on the specific tag `m × ps × gs`.
-/
namespace Erdos970.GraphSupply
open SignedPacket10 Annulus GraphBridge GraphConsumer F185 PhysicalBox10 LargeGraphRows10 Finset Filter Real
noncomputable section
variable {rates : Rates} {J K s H m : ℕ} {A Q R : ℝ} {ps : Finset ℕ} {gs : Finset (List ℕ)}

/-- Changing a prefix representative does not change its reduced row denominator.
The two divisibility comparisons are the `g=1` case of denominator control. -/
theorem denom_modEq {x y : ℤ} (B : ℚ) (hc : x ≡ y [ZMOD (m : ℤ)]) :
    (SourceLift14.row B m x).den = (SourceLift14.row B m y).den := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [SourceLift14.row]
  · apply Nat.dvd_antisymm
    · simpa only [mul_one] using SourceLift14.row_den_mul_dvd (g:=1) B hm hc
    · simpa only [mul_one] using SourceLift14.row_den_mul_dvd (g:=1) B hm hc.symm

/-- Allows the dictionary's choice of any coherent representative at the frozen prefix. -/
theorem rawEco_congr {rm rm' : ℤ} (B : ℚ) (h : rm ≡ rm' [ZMOD (m:ℤ)]) :
    rawEco H m rm B ↔ rawEco H m rm' B := by
  change ((SourceLift14.row B m rm).den : ℝ)*_ ≤ _ ↔ ((SourceLift14.row B m rm').den : ℝ)*_ ≤ _
  rw [denom_modEq B h]

theorem rawFits_congr {P : ℕ} {u v : ℤ} (B : ℚ) (he : u ≡ v [ZMOD (P:ℤ)]) :
    rawFits B P u ↔ rawFits B P v :=
  ⟨fun hu => (he.mul_left (B.den:ℤ)).symm.trans hu,fun hv => (he.mul_left (B.den:ℤ)).trans hv⟩

/-- Lift all endpoint tests to `SignedPacket10.Clean`. Only a congruence is required
between dictionary labels on the terminals and the actual signed translate. -/
theorem signedPacket_of_data (z rm : ℤ) (phase : ℕ → ℤ) (src : Option ℚ) (E : Finset ℕ)
    (hrm : (((z : ZMod m).val : ℕ) : ℤ) ≡ rm [ZMOD (m:ℤ)])
    (hphase : ∀ P ∈ ps, phase P ≡ z [ZMOD (P:ℤ)]) (econ : ∀ B ∈ src, rawEco H m rm B)
    (hE : (E.card : ℝ) ≤ R*(H:ℝ)^(-1/12500:ℝ))
    (hf : ∀ P ∈ ps, (∀ B ∈ src, ¬rawFits B P (phase P)) → P ∉ E →
      ∀ h, Squarefree h → h.primeFactors ⊆ core Q → h ≤ ⌊Q⌋₊^J →
      ∀ k : ℤ, k ≠ 0 → (k.natAbs : ℝ) ≤ (log H)^K → ∀ t : ℕ, t = 0 ∨ t = H →
        ‖mean gs m P h z k t‖ < 1/(log H)^K) : Clean H J K m Q R ps gs z :=
  ⟨src,E, fun B hB => (rawEco_congr B hrm).mpr (econ B hB),hE,
    fun P hP off hPe h sq sup bound k nz budget t ends =>
      (hf P hP (fun f hf hit => off f hf ((rawFits_congr f (hphase P hP)).mp hit)) hPe
        h sq sup bound k nz budget t ends).le⟩

abbrev cost (rates : Rates) (H : ℕ) : Prop := ∀ {R : ℝ}, (H:ℝ)^(0.37:ℝ) ≤ R → R ≤ (H:ℝ)^(0.43:ℝ) →
  ∀ {S E : Finset ℕ}, S = closedPrimes R → (E.card:ℝ) ≤ R*(H:ℝ)^(-1/12500:ℝ) →
    rates.c₁ * E.card ≤ rates.gain * S.card

theorem eventually_cost (rates : Rates) : ∀ᶠ H : ℕ in atTop, cost rates H :=
  ExceptionRates9.eventually_hsmall rates eventually_closed_pop

/-- Actual annular site observable on `[0,H)`, common shift at every modulus. -/
abbrev phys (H : ℕ) (Q : ℝ) (z : ℤ) := siteCount (sites 0 H Q (shift z) (shift z))

/-- The interface a clean-tag payoff needs: this is a certificate (data) in
`Nonempty`, followed by the independent physical cap. -/
theorem Dyad.paid (D : Dyad rates J K A s H Q) (w : cost rates H)
    (hlo : (H:ℝ)^(0.37:ℝ) ≤ R) (hhi : R ≤ (H:ℝ)^(0.43:ℝ))
    (f : GraphFields10.Fields s H Q R m ps gs) (z : ℤ) (packet : Clean H J K m Q R ps gs z) :
    let b := wordBox m ps gs
    Nonempty (b.Cert rates (Q/log Q) (phys H Q z)) ∧ b.Capped rates (Q/log Q) (phys H Q z) := by
  obtain ⟨src,E,eco,absE,test⟩ := packet
  let b := wordBox m ps gs
  have geom : Geometry b s H R Q := geometry_of_fields f
  have hcost := w hlo hhi geom.terms absE
  have econ : ∀ B ∈ src, Economy (shift z) H b.m B := by
    intro B hB
    have hh := eco B hB
    simpa only [rawEco,Economy, SourceLift14.row, shift, show (1/1000:ℝ)=0.001 by norm_num] using hh
  have tested : Tested J K (log H) Q b H (shift z) (off b.ps (shift z) src) E := by
    intro P hP hPE h sq sup cut t ht k hn hle
    obtain ⟨hS,offP⟩ := mem_off.mp hP
    have hpr : P.Prime := (f.terms P).mp hS |>.1
    have off' : ∀ B ∈ src, ¬rawFits B P z := fun B hB hit => offP B hB
      ((rawFits_congr B (shift_modEq hpr.pos z)).mpr hit)
    have ht' : t = 0 ∨ t = H := by simpa using ht
    change ‖(∑ g ∈ gs, Endpoint8.E ((k:ℝ)*((((z : ZMod (m*P*g.prod*h)).val : ℝ) - t)/(m*P*g.prod*h:ℕ)))) / (gs.card:ℂ)‖ ≤ ((log H)^K)⁻¹
    simpa only [mean,ch,Endpoint8.E,mul_div_assoc,one_div] using test P hS off' hPE h sq sup cut k hn hle t ht'
  exact ⟨⟨D.cert hlo hhi geom (shift_phase z) src econ E hcost tested⟩,D.cap hlo hhi geom 0⟩

/-- Absolute rates; one eventual bound before all signed shifts, boxes, and all
radii in the physical window. Only the bounded-height graph remains an input. -/
theorem paid_of_small (hs : SmallRows) : ∃ rates : Rates, ∃ J : ℕ, ∀ A : ℝ, 3 ≤ A →
    ∃ K : ℕ, K = endpointExponent A J ∧ 0 < K ∧ ∀ s : ℕ, ∀ᶠ H : ℕ in atTop,
      ∀ Q : ℝ, (log H)^A ≤ Q → Q ≤ (log H)^(2*A) → ∀ R : ℝ,
      (H:ℝ)^(0.37:ℝ) ≤ R → R ≤ (H:ℝ)^(0.43:ℝ) → ∀ (m : ℕ) (ps : Finset ℕ) (gs : Finset (List ℕ)),
      GraphFields10.Fields s H Q R m ps gs → ∀ z : ℤ, Clean H J K m Q R ps gs z →
      let b := wordBox m ps gs
      Nonempty (b.Cert rates (Q/log Q) (phys H Q z)) ∧ b.Capped rates (Q/log Q) (phys H Q z) := by
  obtain ⟨rates,J,allD⟩ := dyads_of_small hs
  refine ⟨rates,J, fun A hA => ?_⟩
  obtain ⟨K,hK,hKp,dyads⟩ := allD A hA
  refine ⟨K,hK,hKp, fun s => ?_⟩
  filter_upwards [dyads s,eventually_cost rates] with H all pay
  exact fun Q lo hi R rlo rhi _ _ _ f z packet => (all Q lo hi).paid pay rlo rhi f z packet

end
end Erdos970.GraphSupply
