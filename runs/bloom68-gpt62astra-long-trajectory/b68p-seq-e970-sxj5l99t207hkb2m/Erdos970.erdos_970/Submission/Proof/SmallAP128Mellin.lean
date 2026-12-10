import Submission.Proof.SmallAP128Period
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Complex.Convex

/-! Bounded primitives for the tail of a character, including its zero frequency.
The main term in the primitive is linear in the *real coordinate*, not in its floor. -/
namespace Erdos970.Research.SmallAP128
open Finset Real Filter MeasureTheory Asymptotics
open scoped Topology Classical
noncomputable section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def charMean : ℂ := (∑ a : ZMod q, χ a)/(q:ℂ)

theorem charMean_bound : ‖charMean χ‖ ≤ 1 := by
  rw [charMean,norm_div,Complex.norm_natCast,div_le_one (Nat.cast_pos.mpr (NeZero.pos q))]
  exact (norm_sum_le_of_le _ (fun a _ => χ.norm_le_one a)).trans_eq (by simp)

def afterCut (m : ℕ) (n : ℕ) := if m<n then χ n else 0

def walk (m : ℕ) (t : ℝ) := ∑ k∈Icc 1 ⌊t⌋₊,afterCut χ m k

def defect (m : ℕ) (t : ℝ) := walk χ m t-charMean χ*((t:ℂ)-m)

def clipped (m : ℕ) := (Set.Ioi (m:ℝ)).indicator (defect χ m)

omit [NeZero q] in
private theorem walk_range (m : ℕ) (t : ℝ) : walk χ m t=∑ i∈range (⌊t⌋₊-m),χ ((m+1+i:ℕ):ZMod q) := by
  rw [walk,afterCut_def_aux]
where
  afterCut_def_aux : (∑ k∈Icc 1 ⌊t⌋₊,afterCut χ m k) = ∑ i∈range (⌊t⌋₊-m),χ ((m+1+i:ℕ):ZMod q) := by
    simp only [afterCut,←sum_filter]; rw [show (Icc 1 ⌊t⌋₊).filter (fun k => m<k)=Ico (m+1) (⌊t⌋₊+1) by ext k; simp only [mem_filter,mem_Icc,mem_Ico]; omega, sum_Ico_eq_sum_range, show ⌊t⌋₊+1-(m+1)=⌊t⌋₊-m by omega]

theorem defect_bound (m : ℕ) {t : ℝ} (mt : (m:ℝ) ≤ t) : ‖defect χ m t‖ ≤ 2*q+1 := by
  have nle := Nat.le_floor mt
  have per := Short127.period_prefix χ χ.norm_le_one (m+1) (⌊t⌋₊-m)
  dsimp only at per
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at per
  change ‖(∑ i∈range (⌊t⌋₊-m),χ ((m+1:ℕ)+i:ZMod q))-((⌊t⌋₊-m:ℕ):ℂ)*charMean χ‖ ≤ 2*q at per
  rw [Nat.cast_sub nle] at per
  have fl := Nat.floor_le ((Nat.cast_nonneg m).trans mt); have hi := Nat.lt_floor_add_one t
  have rem : ‖charMean χ*((⌊t⌋₊:ℂ)-t)‖ ≤ 1 := by
    rw [norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr fl)]
    exact (mul_le_mul_of_nonneg_right (charMean_bound χ) (by linarith only [fl])).trans (by linarith only [hi])
  have eqn : defect χ m t = ((∑ i∈range (⌊t⌋₊-m),χ ((m+1:ℕ)+i:ZMod q))-((⌊t⌋₊:ℂ)-m)*charMean χ)+charMean χ*((⌊t⌋₊:ℂ)-t) := by
    rw [defect,walk_range]; push_cast; ring
  rw [eqn]; exact (norm_add_le ..).trans (add_le_add per rem)

private theorem clipped_bound (m : ℕ) (t : ℝ) : ‖clipped χ m t‖ ≤ 2*q+1 := by
  by_cases h : (m:ℝ)<t
  · simpa [clipped,h] using defect_bound χ m h.le
  · simp [clipped,h]; positivity

theorem defect_meas (m : ℕ) : Measurable (defect χ m) := by
  apply Measurable.sub
  · exact (measurable_of_countable (fun n : ℕ => ∑ k∈Icc 1 n, afterCut χ m k)).comp Nat.measurable_floor
  · fun_prop

/-- Mellin transform of the clipped primitive. It is analytic on Re s > 0,
including at 1 for principal characters. -/
def mellTail (m : ℕ) (s : ℂ) := mellin (clipped χ m) (-s)

theorem mellTail_diff {m : ℕ} (mp : 0 < m) {s : ℂ} (sp : 0 < s.re) : DifferentiableAt ℂ (mellTail χ m) s := by
  have hm : Measurable (clipped χ m) := (defect_meas χ m).indicator measurableSet_Ioi
  have loc : LocallyIntegrableOn (clipped χ m) (Set.Ioi 0) := (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr fun _ _ hc => IntegrableOn.of_bound hc.measure_lt_top hm.aestronglyMeasurable _ (ae_of_all _ (clipped_bound χ m))
  have top : clipped χ m =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := isBigO_iff.mpr ⟨2*q+1,Eventually.of_forall fun t => by simpa using clipped_bound χ m t⟩
  have bot : clipped χ m =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (Nat.cast_pos.mpr mp : (0:ℝ) < m))] with t ht
    simp [clipped,not_lt.mpr ht.le]
  exact (mellin_differentiableAt_of_isBigO_rpow loc top (by simpa using sp : (-s).re < 0) bot (by simp)).comp s (differentiableAt_id.neg)

theorem mellTail_integral (m : ℕ) (s : ℂ) : mellTail χ m s=∫ t in Set.Ioi (m:ℝ),(t:ℂ)^(-s-1)*defect χ m t := by
  simp only [mellTail,mellin,smul_eq_mul,clipped,←Set.indicator_mul_right (Set.Ioi (m:ℝ)) (fun t : ℝ => (t:ℂ)^(-s-1)) (defect χ m), setIntegral_indicator measurableSet_Ioi,Set.Ioi_inter_Ioi,max_eq_right (Nat.cast_nonneg m)]

theorem mellTail_bound {m : ℕ} (mp : 0 < m) {s : ℂ} (sp : 0 < s.re) : ‖mellTail χ m s‖ ≤ (2*q+1)*(m:ℝ)^(-s.re)/s.re := by
  rw [mellTail_integral]; have ex : -s.re-1 < -1 := by linarith
  have h := (integrableOn_Ioi_rpow_of_lt ex (Nat.cast_pos.mpr mp)).const_mul (2*(q:ℝ)+1)
  have b := norm_integral_le_of_norm_le (f:=fun t : ℝ => (t:ℂ)^(-s-1)*defect χ m t) h ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : (m:ℝ)<t) => by
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos ((Nat.cast_pos.mpr mp).trans ht),Complex.sub_re,Complex.neg_re,Complex.one_re,mul_comm (2*(q:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left (defect_bound χ m ht.le) (rpow_nonneg ((Nat.cast_nonneg m).trans ht.le) _)))
  rw [integral_const_mul,integral_Ioi_rpow_of_lt ex (Nat.cast_pos.mpr mp),sub_add_cancel] at b
  exact b.trans_eq (by ring)

end
end Erdos970.Research.SmallAP128
