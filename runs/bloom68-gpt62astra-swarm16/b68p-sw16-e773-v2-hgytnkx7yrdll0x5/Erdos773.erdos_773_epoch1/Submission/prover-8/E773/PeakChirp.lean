import Submission.E773.PeakRows
import Submission.E773.RayChirp

/-! # Finite chirp correlation from true peaks on integer triad labels

Only a polynomial size threshold and a finite divisor cap are imposed on the
ambient scale. In the parity version all norms in the hypotheses may come from
a single parity part, but the conclusion tests the original heavy wave. -/
noncomputable section
namespace E773.PeakChirp
open SliceRows (Label TruePeaks)

/-- Uniform budget for the output of slice selection and the finite divisor cap. -/
def budget (K : ℕ) : ℕ := K^60000

def rayCost (K : ℕ) : ℕ := RowBudget2.cost (budget K)

/-- One pure power for both the size condition and the final correlation loss. -/
def loss (K : ℕ) : ℕ := K^32000000000000

set_option exponentiation.threshold 32000000000000 in
lemma budgets {K : ℕ} (hK : 2 ≤ K) :
    SliceRows.threshold K ≤ budget K ∧ SliceRows.cost K ≤ budget K ∧
    budget K ≤ loss K ∧ rayCost K ≤ loss K ∧ WigRay.threshold (rayCost K) ≤ loss K := by
  obtain ⟨hth, hc⟩ := SliceRows.poly hK
  have hKp : 0 < K := by omega
  have h₉ : 512 ≤ K^9 := Nat.pow_le_pow_left hK 9
  have h₁₀ : 1024 ≤ K^10 := Nat.pow_le_pow_left hK 10
  have hr : rayCost K ≤ K^30724608 := calc
    _ ≤ (K^9 * K^60000)^512 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h₉) _
    _ = _ := by rw [←pow_add, ←pow_mul]
  refine ⟨hth,hc,Nat.pow_le_pow_right hKp (by decide),hr.trans (Nat.pow_le_pow_right hKp (by decide)),?_⟩
  calc
    _ ≤ (K^10 * K^30724608)^1028000 := Nat.pow_le_pow_left (Nat.mul_le_mul h₁₀ hr) _
    _ ≤ _ := by rw [←pow_add, ←pow_mul]; exact Nat.pow_le_pow_right hKp (by decide)

/-- Original prime axes and signed, nonzero gap; no ordering on the axes is needed. -/
abbrev ChartLabels (Y : ℕ) (F : Finset Label) : Prop :=
  ∀ m n d, (m,n,d) ∈ F → m ∈ palette Y ∧ n ∈ palette Y ∧ d ≠ 0 ∧ d ∈ SliceRows.DBox Y

/-- The only arithmetic cap; in particular, no pointwise energy assumption on the heavy leg. -/
abbrev TauBound (Y B : ℕ) : Prop := ∀ j ≤ 2*rootN Y, j.divisors.card ≤ B

set_option exponentiation.threshold 32000000000000 in
/-- Starts on the simultaneous true peaks, ends on the *same* wave `a`. `a` can already
be a restricted wave. No ray, exclusion count, or analytic inverse is assumed. -/
theorem of_true {Y K : ℕ} (F : Finset Label) (a fp fm : Wave) (u : Label → ℝ)
    (hK : 2 ≤ K) (hlarge : loss K ≤ Y) (hτ : TauBound Y (budget K))
    (hb : ChartLabels Y F) (hd : rootN Y ≤ K*F.card)
    (ha : Supported Y a) (hm : massSq Y a ≤ 1) (hfp : Supported Y fp) (hfm : Supported Y fm)
    (hup : UnitBound fp) (hum : UnitBound fm) (hpeaks : TruePeaks Y K F a fp fm u) :
    ∃ α β : ℝ, 1/(loss K:ℝ) ≤ ‖corr Y a α β‖ := by
  obtain ⟨hth,hcost,hB,hray,hdeep⟩ := budgets hK
  have hKp : 0 < K := by omega
  have hKB : K ≤ budget K := Nat.le_self_pow (by decide : 60000 ≠ 0) K
  have hrows := SliceRows.of_true F a fp fm u hKp (hth.trans (hB.trans hlarge)) hb hd
    hfp hfm hup hum hpeaks
  obtain ⟨D⟩ := PeakRows.of_slice hKp hKB hcost hrows
  obtain ⟨X,hX,hXd,hlocal⟩ := D.exact_rays (hK.trans hKB) (hray.trans hlarge) ha hm hτ
  have hr : 0 < rayCost K := RowBudget2.cost_pos (hKp.trans_le hKB)
  obtain ⟨α,β,h⟩ := RayChirp.of_local hr (hdeep.trans hlarge) ha hm hX hXd hlocal
  have hpos : 0 < WigRay.threshold (rayCost K) := Nat.pow_pos (Nat.mul_pos (by decide : 0 < 1024) hr)
  exact ⟨α,β,(one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hdeep)).trans h⟩

private lemma unit_part (p : Fin 2) {v : Wave} (hv : UnitBound v) : UnitBound (RayParity.part p v) := by
  intro z
  by_cases h : z%2 = (p.val:ℤ)
  · simpa only [RayParity.part,Wig.parPart,if_pos h] using hv z
  · simp [RayParity.part,Wig.parPart,h]

/-- All three input waves may be parity restricted, and the heavy input may optionally
be reflected and/or conjugated before restriction. No parity, reality, or symmetry
assumption is made on the original wave. With `r=c=false` this is the signed chart used
in actual prime-prime-gap extraction. -/
theorem of_parity {Y K : ℕ} (F : Finset Label) (p : Fin 2) (r c : Bool)
    (a fp fm : Wave) (u : Label → ℝ) (hK : 2 ≤ K) (hlarge : loss K ≤ Y)
    (hτ : TauBound Y (budget K)) (hb : ChartLabels Y F) (hd : rootN Y ≤ K*F.card)
    (ha : Supported Y a) (hm : massSq Y a ≤ 1) (hfp : Supported Y fp) (hfm : Supported Y fm)
    (hup : UnitBound fp) (hum : UnitBound fm)
    (hpeaks : TruePeaks Y K F (RayParity.part p (RayParity.orient r c a))
      (RayParity.part p fp) (RayParity.part p fm) u) :
    ∃ α β : ℝ, 1/(loss K:ℝ) ≤ ‖corr Y a α β‖ := by
  obtain ⟨_,_,h⟩ := of_true F _ _ _ u hK hlarge hτ hb hd (RayParity.supported_part_orient p r c ha)
    ((RayParity.mass_part_orient_le ..).trans hm) (Wig.supported_parPart hfp _) (Wig.supported_parPart hfm _)
    (unit_part p hup) (unit_part p hum) hpeaks
  exact RayParity.original_witness p r c h

end E773.PeakChirp
