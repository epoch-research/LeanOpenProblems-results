import Submission.AgentAK_LimCoherence
import Submission.AgentAK_LimMeasurable
import Submission.AgentAK_Periodic
import Submission.AgentAK_MixedLog

/-!
# Actual collision events and their individual probabilities

Every mixed marked-code collision forces a long suffix to agree.  This file
uses the previously proved coherence and the one-dimensional Lebesgue bound
to control the probability of an individual labelled collision.  It does
not sum these estimates over prime quadruples.
-/

open Filter MeasureTheory
open AgentAK
open scoped ENNReal

namespace AgentAKLim

/-- The actual mixed equality for a fixed quadruple of stage labels. -/
def mixedEvent (i j p q r s : ℕ) : Set Slope :=
  {α | AgentP.markedCode realRadix (realLogDigit α.1 j p) j +
      AgentP.markedCode realRadix (realLogDigit α.1 i r) i =
    AgentP.markedCode realRadix (realLogDigit α.1 j q) j +
      AgentP.markedCode realRadix (realLogDigit α.1 i s) i}

/-- Fixed labelled mixed-collision events are measurable. -/
theorem measurableSet_mixedEvent (i j p q r s : ℕ) : MeasurableSet (mixedEvent i j p q r s) := by
  have hm (k x : ℕ) : Measurable (fun α : Slope =>
      AgentP.markedCode realRadix (realLogDigit α.1 k x) k) :=
    (measurable_realLogCode k x).comp measurable_subtype_coe
  exact measurableSet_eq_fun ((hm j p).add (hm i r)) ((hm j q).add (hm i s))

/-- A mixed collision forces a common-slope near-integer event, with
frequency equal to the absolute high-log difference. -/
theorem mixedEvent_subset_nearInteger (i j p q r s : ℕ) (hij : i < j) :
    mixedEvent i j p q r s ⊆ slopeNearInteger
      |(realPrecision i : ℝ)*(Real.log (p : ℝ)-Real.log (q : ℝ))|
      (1/(realTailModulus i j : ℝ)) := by
  intro α hα
  obtain ⟨k, hk⟩ := realLog_mixed_suffix_near_integer α.1 i j p q r s hij hα
  let L : ℝ := (realPrecision i : ℝ)*(Real.log (p : ℝ)-Real.log (q : ℝ))
  have hk' : |L*α.1 - (k : ℝ)| < 1/(realTailModulus i j : ℝ) := by
    have he : L*α.1 = (realPrecision i : ℝ)*α.1*
        (Real.log (p : ℝ)-Real.log (q : ℝ)) := by dsimp [L]; ring
    rw [he]
    exact hk
  change ∃ k : ℤ, abs ((abs L) * α.1 - (k : ℝ)) < 1/(realTailModulus i j : ℝ)
  by_cases hL : 0 ≤ L
  · refine ⟨k, ?_⟩
    simpa only [abs_of_nonneg hL] using hk'
  · refine ⟨-k, ?_⟩
    have hneg : L < 0 := lt_of_not_ge hL
    have he : |(-L)*α.1 - ((-k : ℤ) : ℝ)| = |L*α.1 - (k : ℝ)| := by
      simp only [Int.cast_neg]
      have hh : (-L)*α.1 - -(k : ℝ) = -(L*α.1 - (k : ℝ)) := by ring
      rw [hh, abs_neg]
    rw [abs_of_neg hneg, he]
    exact hk'

/-- A single fixed nontrivial high-prime pair has the precise kind of
periodic probability bound needed in a first-moment estimate. -/
theorem mixedEvent_measure_le_frequency (i j p q r s : ℕ) (hij : i < j)
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    slopeMeasure (mixedEvent i j p q r s) ≤
      ENNReal.ofReal (4*(1/(realTailModulus i j : ℝ)) +
        256*(1/(realTailModulus i j : ℝ)) /
          |(realPrecision i : ℝ)*(Real.log (p : ℝ)-Real.log (q : ℝ))|) := by
  let σ : ℝ := |(realPrecision i : ℝ)*(Real.log (p : ℝ)-Real.log (q : ℝ))|
  let δ : ℝ := 1/(realTailModulus i j : ℝ)
  have hTi : (0 : ℝ) < realPrecision i := by unfold realPrecision; positivity
  have hDnat : 0 < realTailModulus i j := by unfold realTailModulus; positivity
  have hD : (0 : ℝ) < realTailModulus i j := by exact_mod_cast hDnat
  have hD1 : (1 : ℝ) ≤ realTailModulus i j := by exact_mod_cast hDnat
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlogneq : Real.log (p : ℝ) ≠ Real.log (q : ℝ) := by
    intro h
    have hh := Real.log_injOn_pos (show (p : ℝ) ∈ Set.Ioi 0 from hpR)
      (show (q : ℝ) ∈ Set.Ioi 0 from hqR) h
    exact hpq (by exact_mod_cast hh)
  have hσ : 0 < σ := abs_pos.mpr (mul_ne_zero hTi.ne' (sub_ne_zero.mpr hlogneq))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    exact (div_le_one hD).2 hD1
  have hsub := mixedEvent_subset_nearInteger i j p q r s hij
  exact (measure_mono hsub).trans (slopeNearInteger_measure_le σ δ hσ hδ hδ1)

/-- Logarithmic high-pair gaps are at least the corresponding integer
separation divided by the high-stage prime ceiling. -/
theorem log_high_pair_gap (Q p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpQ : p ≤ Q) (hqQ : q ≤ Q) (hpq : p ≠ q) :
    |(p : ℝ)-(q : ℝ)|/(Q : ℝ) ≤ |Real.log (p : ℝ)-Real.log (q : ℝ)| := by
  rcases Nat.lt_or_gt_of_ne hpq with hlt | hgt
  · have hsep := log_nat_separation_difference hp hlt hqQ
    have hpqR : (p : ℝ) < q := by exact_mod_cast hlt
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hlog := Real.log_lt_log hpR hpqR
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    have hrew : -((p : ℝ)-(q : ℝ))/(Q : ℝ) = ((q : ℝ)-(p : ℝ))/Q := by ring
    rw [hrew]
    linarith only [hsep]
  · have hsep := log_nat_separation_difference hq hgt hpQ
    have hqpR : (q : ℝ) < p := by exact_mod_cast hgt
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hlog := Real.log_lt_log hqR hqpR
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    exact hsep

/-- The frequency bound with the logarithm eliminated.  The harmonic
factor `1/|p-q|` is explicit, and the numerator `Q` can be taken to be the
high-stage prime ceiling. -/
theorem mixedEvent_measure_le_arithmetic (i j p q r s Q : ℕ) (hij : i < j)
    (hp : 0 < p) (hq : 0 < q) (hpQ : p ≤ Q) (hqQ : q ≤ Q) (hpq : p ≠ q) :
    slopeMeasure (mixedEvent i j p q r s) ≤ ENNReal.ofReal
      (4*(realPrecision i : ℝ)/(realPrecision j : ℝ) +
       256*(Q : ℝ)/((realPrecision j : ℝ)*|(p : ℝ)-(q : ℝ)|)) := by
  let Ti : ℝ := realPrecision i
  let Tj : ℝ := realPrecision j
  let D : ℝ := realTailModulus i j
  let gap : ℝ := |(p : ℝ)-(q : ℝ)|
  let σ : ℝ := |(realPrecision i : ℝ)*(Real.log (p : ℝ)-Real.log (q : ℝ))|
  have hTi : 0 < Ti := by dsimp [Ti, realPrecision]; positivity
  have hD : 0 < D := by dsimp [D, realTailModulus]; positivity
  have hTj : 0 < Tj := by dsimp [Tj, realPrecision]; positivity
  have hQ : (0 : ℝ) < Q := by exact_mod_cast (lt_of_lt_of_le hp hpQ)
  have hgap : 0 < gap := by
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    intro h
    exact hpq (by exact_mod_cast h)
  have hlog := log_high_pair_gap Q p q hp hq hpQ hqQ hpq
  have hσ : Ti*(gap/(Q : ℝ)) ≤ σ := by
    have hh := mul_le_mul_of_nonneg_left hlog hTi.le
    dsimp [σ, Ti, gap]
    rw [abs_mul, abs_of_pos hTi]
    exact hh
  have hσbase : 0 < Ti*(gap/(Q : ℝ)) := mul_pos hTi (div_pos hgap hQ)
  have hδ : 0 ≤ (1 : ℝ)/D := by positivity
  have hrec : ((1 : ℝ)/D)/σ ≤ ((1 : ℝ)/D)/(Ti*(gap/(Q : ℝ))) :=
    div_le_div_of_nonneg_left hδ hσbase hσ
  have hTjD : Tj = Ti*D := by
    dsimp [Tj, Ti, D]
    exact_mod_cast realPrecision_mul_tail i j (le_of_lt hij)
  have hid1 : (1 : ℝ)/D = Ti/Tj := by
    rw [hTjD]
    field_simp
  have hid2 : ((1 : ℝ)/D)/(Ti*(gap/(Q : ℝ))) =
      (Q : ℝ)/(Tj*gap) := by
    rw [hTjD]
    field_simp
  have hexpr : 4*((1 : ℝ)/D) + 256*((1 : ℝ)/D)/σ ≤
      4*Ti/Tj + 256*(Q : ℝ)/(Tj*gap) := by
    rw [hid2] at hrec
    have hscaled : 256*((1 : ℝ)/D)/σ ≤ 256*(Q : ℝ)/(Tj*gap) := by
      calc
        256*((1 : ℝ)/D)/σ = 256*(((1 : ℝ)/D)/σ) := by ring
        _ ≤ 256*((Q : ℝ)/(Tj*gap)) :=
          mul_le_mul_of_nonneg_left hrec (by norm_num)
        _ = 256*(Q : ℝ)/(Tj*gap) := by ring
    have hfour : 4*((1 : ℝ)/D) = 4*Ti/Tj := by
      rw [hid1]
      ring
    linarith only [hscaled, hfour]
  exact (mixedEvent_measure_le_frequency i j p q r s hij hp hq hpq).trans
    (ENNReal.ofReal_le_ofReal hexpr)

#print axioms measurableSet_mixedEvent
#print axioms mixedEvent_subset_nearInteger
#print axioms mixedEvent_measure_le_frequency
#print axioms log_high_pair_gap
#print axioms mixedEvent_measure_le_arithmetic

end AgentAKLim
