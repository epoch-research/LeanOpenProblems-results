import Submission.E773.GramAssem31
import Submission.E773.GramSelected25

/-!
# Literal selected-model consumer of the finite assembly

This optional module instantiates `Work31.GramAssem` with the original `PlanarAtom`,
`EligibleAt`, `CoherentAt`, and `selectedModel`. `LocalTests` lists the *unaveraged*
analytic inputs, except for the omitted physical pair whose bound is naturally averaged.
It does not assume either of the desired weighted comparisons, the GramLaw, or positivity
of a mixed entry. For the generic assembly no selection/grid imports are needed.
-/

namespace E773.GramAssemConsumer31
noncomputable section
open GramElim GramLift3 GramEnd4 GramFinish GramPositive GramExpansion8 GramAssem31
open scoped ComplexConjugate

abbrev toAtom (t : Args) : PlanarAtom := ⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩
abbrev paramsOf (p : PlanarAtom) : Args := (p.α,p.c,p.β,p.γ)
abbrev PA (N : ℕ) (p : PlanarAtom) := atom N p.α p.c p.β p.γ
abbrev selected (l : ℕ) : Rows := fun t => selectedModel (short l) (bigN l) (toAtom t)
abbrev singleMajor (M N : ℕ) (p : PlanarAtom) := Maj (M^3000) ((M:ℝ)^3000/(N:ℝ)^2) p.c

/-- Check the actual f301 field order and the positive gate, including the zero extension. -/
theorem physical_selected {M N : ℕ} {p : PlanarAtom} (h : EligibleAt M N p) :
    Grid1.physical N (chosenLift h) = GramAssem31.physical N (paramsOf p) := chosen_physical h

/-- Check the scalar-model and box ABI against the original selected-model producer. -/
theorem selected_spec (l : ℕ) : curryRows (selected l) = GramSelected25.selectedAt l := rfl

abbrev rawAt (N : ℕ) (p q : PlanarAtom) (r : Ang × Ang) :=
  raw N (signedAngle r.swap) (PA N p) (PA N q)
abbrev modAt (l : ℕ) (p q : PlanarAtom) (r : Ang × Ang) :=
  modelSum (bigN l) (fun z => selectedModel (short l) (bigN l) p r.1 z *
    conj (selectedModel (short l) (bigN l) q r.2 z))
abbrev singleAt (l : ℕ) (p : PlanarAtom) (i : Ang) :=
  modelSum (bigN l) (selectedModel (short l) (bigN l) p i)

variable {l : ℕ}
local notation "M" => short l
local notation "N" => bigN l

/-- Real analytic inputs are bounds on norms; characters/cross-terms are complex.
Each coherent datum supplies its own positive denominator and only a comparison on
good rows. The minor branches require no period. The two crude caps are physical only. -/
structure LocalTests (B : PrimeBand l) : Prop where
  mean_cap : ∀ p : PlanarAtom, ‖atomMean N (PA N p)‖ ≤ 1
  raw_cap : ∀ p q : PlanarAtom, ∀ r ∈ B.reps.offDiag, ‖rawAt N p q r‖ ≤ 289
  mean_omit : ∀ p, ¬ EligibleAt M N p → ‖atomMean N (PA N p)‖ ≤ 1/(M:ℝ)
  pair_omit : ∀ p q, ¬ (EligibleAt M N p ∧ EligibleAt M N q) →
    offAvg B.reps (fun r => ‖raw N (signedAngle r) (PA N p) (PA N q)‖) ≤ 1/(M:ℝ) + 289/B.reps.card
  mean_minor : ∀ p, EligibleAt M N p → ¬ singleMajor M N p →
    ‖atomMean N (PA N p)‖ ≤ 1/(M:ℝ) ∧ ∀ i ∈ B.reps, ‖singleAt l p i‖ ≤ 1/(M:ℝ)
  pair_minor : ∀ p q, EligibleAt M N p → EligibleAt M N q → ¬ CoherentAt M N p q →
    ∀ r ∈ B.reps.offDiag, ‖rawAt N p q r‖ ≤ 1/(M:ℝ) ∧ ‖modAt l p q r‖ ≤ 1/(M:ℝ)
  mean_major : ∀ p, EligibleAt M N p → singleMajor M N p →
    ∃ d : ℕ, 0 < d ∧ d ≤ M^3660 ∧ ∀ i ∈ B.reps, ¬ (D i).toNat ∣ d →
      ‖singleAt l p i - atomMean N (PA N p)‖ ≤ 1/(M:ℝ)
  pair_major : ∀ p q, EligibleAt M N p → EligibleAt M N q → CoherentAt M N p q →
    ∃ d : ℕ, 0 < d ∧ d ≤ M^4320 ∧ ∀ r ∈ B.reps.offDiag,
      ¬ (D r.1).toNat ∣ d → ¬ (D r.2).toNat ∣ d → ‖rawAt N p q r - modAt l p q r‖ ≤ 1/(M:ℝ)

/-- Conductor exclusions, unit-row bounds, minor triangle inequalities, the omitted
physical terms, and the signed ordering are all joined here. -/
theorem LocalTests.toL1 {B : PrimeBand l} (h : LocalTests B) (hM : 16 ≤ M) :
    GramAssem31.PhysicalL1 N B.reps (selected l) (190320*rate l B.reps) (5425920*rate l B.reps) := by
  have hl : 0 < l := by by_contra! h'; simp [Nat.eq_zero_of_le_zero h', short] at hM
  have hN : 1 ≤ N := pow_pos hl _
  have h12 : 1/(M:ℝ) ≤ 2/(M:ℝ) := div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  have h2 : 1/(M:ℝ) + 1/(M:ℝ) = 2/(M:ℝ) := by ring
  have hu (t : Args) (i z : Ang) : ‖selected l t i z‖ ≤ 1 :=
    GramSelected25.norm_selectedModel_le_one M N (toAtom t) i z
  apply PhysicalL1.of_selected (sel := fun t => EligibleAt M N (toAtom t))
    (fun t _ i _ z _ => hu t i z) (fun _ ht => selectedModel_of_ineligible ht)
  · intro t ht
    let p := toAtom t
    have hb (i : Ang) (_hi : i ∈ B.reps) : meanErr N (selected l) t i ≤ 26 :=
      (norm_sub_le ..).trans ((add_le_add (norm_modelSum_le hN fun z _ => hu t i z) (h.mean_cap p)).trans_eq (by norm_num))
    have hgood (hc : singleMajor M N p) := h.mean_major p ht hc
    have hbad (hc : ¬ singleMajor M N p) (i : Ang) (hi : i ∈ B.reps) :
        meanErr N (selected l) t i ≤ 2/(M:ℝ) := by
      obtain ⟨hP,hG⟩ := h.mean_minor p ht hc
      exact (norm_sub_le ..).trans ((add_le_add (hG i hi) hP).trans_eq h2)
    have hrow := mean_le_of_cases (m := 3660) (F := meanErr N (selected l) t) B hM
      (by positivity : 0 ≤ 2/(M:ℝ)) (by norm_num : (0:ℝ) ≤ 26) hb
      (fun hc => by obtain ⟨d,hd,hdM,good⟩ := hgood hc; exact ⟨d,hd,hdM,fun i hi e => (good i hi e).trans h12⟩) hbad
    exact hrow.trans (split_rate_le l B.reps (by norm_num) (by norm_num))
  · intro t ht
    have hle := split_rate_le (a := 1) (b := 0) (C := 190320) l B.reps (by norm_num) (by norm_num)
    exact (h.mean_omit (toAtom t) ht).trans (by simpa using hle)
  · intro t u ht hu'
    let p := toAtom t
    let q := toAtom u
    have hprod (r : Ang × Ang) (z : Ang) : ‖selected l t r.1 z * conj (selected l u r.2 z)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hu t r.1 z)).trans (hu u r.2 z)
    have hb (r : Ang × Ang) (hr : r ∈ B.reps.offDiag) : pairErr N (selected l) t u r ≤ 314 :=
      (norm_sub_le ..).trans ((add_le_add (h.raw_cap p q r hr) (norm_modelSum_le hN fun z _ => hprod r z)).trans_eq (by norm_num))
    have hgood (hc : CoherentAt M N p q) := h.pair_major p q ht hu' hc
    have hbad (hc : ¬ CoherentAt M N p q) (r : Ang × Ang) (hr : r ∈ B.reps.offDiag) :
        pairErr N (selected l) t u r ≤ 2/(M:ℝ) := by
      obtain ⟨hP,hG⟩ := h.pair_minor p q ht hu' hc r hr
      exact (norm_sub_le ..).trans ((add_le_add hP hG).trans_eq h2)
    have hrow := pair_le_of_cases (m := 4320) (F := pairErr N (selected l) t u) B hM
      (by positivity : 0 ≤ 2/(M:ℝ)) (by norm_num : (0:ℝ) ≤ 314) hb
      (fun hc => by obtain ⟨d,hd,hdM,good⟩ := hgood hc; exact ⟨d,hd,hdM,fun r hr a b => (good r hr a b).trans h12⟩) hbad
    exact hrow.trans (split_rate_le l B.reps (by norm_num) (by norm_num))
  · intro t u htu
    rw [offAvg_norm_signedRaw]
    exact (h.pair_omit (toAtom t) (toAtom u) htu).trans (split_rate_le l B.reps (by norm_num) (by norm_num))

/-- Entire literal law from local analytic tests on the actual selected chirps.
The estimate proofs, not mere period sizes, remain upstream obligations. -/
theorem gramLaw_of_localTests {S : ℕ}
    (produce : ∀ (l K : ℕ) (B : PrimeBand l), Budget l K → B.enough K → K^S ≤ l →
      128 ≤ short l → LocalTests B) : GramLaw := by
  apply GramAssem31.gramLaw_of_physicalL1 (S := max S 4) (Cμ := 190320) (Cπ := 5425920)
  intro l K B hb hen hl
  have hk : 0 < K := lt_of_lt_of_le (by decide : 0 < 2) hb.1
  have hS := (Nat.pow_le_pow_right hk (le_max_left S 4)).trans hl
  have h4 := (Nat.pow_le_pow_right hk (le_max_right S 4)).trans hl
  have hl' : 16 ≤ l := (Nat.pow_le_pow_left hb.1 4).trans h4
  have hm : 128 ≤ short l := (show 128 ≤ 16^2 by decide).trans (Nat.pow_le_pow_left hl' 2)
  exact ⟨selected l,(produce l K B hb hen hS hm).toL1 (by omega)⟩

end
end E773.GramAssemConsumer31
