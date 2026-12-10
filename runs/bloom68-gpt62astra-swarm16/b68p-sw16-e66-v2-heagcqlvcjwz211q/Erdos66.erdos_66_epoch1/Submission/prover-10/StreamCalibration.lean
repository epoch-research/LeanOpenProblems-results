import Submission.StreamCore
import Submission.Calibration

/-! # Bernoulli probabilities on the globally defined stream keys -/
namespace Erdos66.StreamCal
open Finset Erdos66.Stream Erdos66.Calibration

variable (C : Configuration)

/-- Inverse density of fixed digit masks (one factor `prime j` per constrained slot). -/
def boost (prime : ℕ → ℕ) (i : ℕ) : ℕ := ∏ j ∈ Ico (C.lo i) (C.hi i), prime j

/-- Uniform upper bound for the probability in the epoch; it is at the scale
`sqrt(log(U)/(prefix * (start / period)))`. -/
noncomputable def theta (i : ℕ) : ℝ := Real.sqrt <| Real.log (place C.B (i+1)) * place C.B (C.hi i) /
  ((place C.B (C.lo i):ℝ)*place C.B i)

/-- Probability of an independent key; cut=0 gives no early truncation. -/
noncomputable def weight (arc : ℕ → ℝ) (prime : ℕ → ℕ) (cut : ℕ) (k : Key) : ℝ :=
  if k.stage < cut then 0 else min 1
    ((boost C prime k.stage:ℝ) * arc (k.high * place C.B (C.hi k.stage)) *
      Real.sqrt (Real.log (k.high * place C.B (C.hi k.stage) : ℕ)))

theorem weight_mem_Icc (arc : ℕ → ℝ) (hnn : ∀ a, 0 ≤ arc a) (prime : ℕ → ℕ) (cut : ℕ) (k : Key) :
    weight C arc prime cut k ∈ Set.Icc (0:ℝ) 1 := by
  rw [weight]; split_ifs
  · simp
  · exact ⟨le_min zero_le_one (mul_nonneg (mul_nonneg (by positivity) (hnn _)) (Real.sqrt_nonneg _)), min_le_left ..⟩

theorem weight_eq_prob (arc : ℕ → ℝ) (prime : ℕ → ℕ) (cut i x : ℕ) (hcut : cut ≤ i) :
    weight C arc prime cut (C.key i x) = prob arc (boost C prime i:ℝ) (place C.B (C.hi i)) x := by
  simp [weight, Configuration.key,not_lt_of_ge hcut,prob,lower]

theorem place_pos {B : ℕ → ℕ} (hB : ∀ j, 0<B j) (j : ℕ) : 0<place B j :=
  prod_pos (fun a _ ↦ hB a)

theorem place_dvd {B : ℕ → ℕ} {l r : ℕ} (h : l≤r) : place B l ∣ place B r :=
  ⟨∏j ∈ Ico l r, B j, (prod_range_mul_prod_Ico B h).symm⟩

theorem boost_sq_mul_prefix {prime : ℕ → ℕ} (i : ℕ) (hband : C.lo i ≤ C.hi i)
    (hslot : ∀j ∈ Ico (C.lo i) (C.hi i), prime j ^2 ≤ C.B j) :
    boost C prime i ^2 * place C.B (C.lo i) ≤ place C.B (C.hi i) := by
  rw [Nat.mul_comm, boost,←prod_pow]
  exact (Nat.mul_le_mul_left _ (prod_le_prod' hslot)).trans_eq (prod_range_mul_prod_Ico C.B hband)

theorem weight_le_theta {arc : ℕ → ℝ} (hnn : ∀a, 0≤arc a) (harc : ∀a,(arc a)^2*((a:ℝ)+1)≤1)
    {prime : ℕ → ℕ} (cut : ℕ) {i x : ℕ} (hB : ∀j,0<C.B j) (hband : C.lo i ≤ C.hi i)
    (hhi : C.hi i ≤ i) (hslot : ∀j ∈ Ico (C.lo i) (C.hi i), prime j^2 ≤ C.B j)
    (hx : x∈C.cell i) : weight C arc prime cut (C.key i x) ≤ theta C i := by
  by_cases hc : cut ≤ i
  · rw [weight_eq_prob C arc prime cut i x hc]
    obtain ⟨hL,hR⟩ := mem_Ico.mp hx
    let P := place C.B (C.hi i)
    let E := place C.B (C.lo i)
    let Q := place C.B i
    let U := place C.B (i+1)
    let A := boost C prime i
    have hmask : (A:ℝ)^2 * E ≤ P := by exact_mod_cast boost_sq_mul_prefix C i hband hslot
    have hEpos : (0:ℝ)<E := by exact_mod_cast place_pos hB (C.lo i)
    have hQpos : (0:ℝ)<Q := by exact_mod_cast place_pos hB i
    have hUpos : 0<U := place_pos hB _
    have hlog : 0≤Real.log (U:ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hUpos.ne')
    have hL' : Q ≤ lower P x := le_lower_of_dvd (place_dvd hhi) hL
    have hp := prob_sq_mul_le hnn harc (C:=(A:ℝ)) (by positivity) hL' hR.le
    apply Real.le_sqrt_of_sq_le
    change (prob arc (A:ℝ) P x)^2 ≤ Real.log (U:ℝ)*P / ((E:ℝ)*Q)
    rw [le_div_iff₀ (mul_pos hEpos hQpos)]
    calc
      _ = ((prob arc (A:ℝ) P x)^2 * Q) * E := by ring
      _ ≤ ((A:ℝ)^2 * Real.log (U:ℝ))*E := mul_le_mul_of_nonneg_right hp hEpos.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hmask hlog]
  · simp [weight, Configuration.key,lt_of_not_ge hc, theta,Real.sqrt_nonneg]

theorem weight_near {arc : ℕ → ℝ} (hnn : ∀a, 0 ≤ arc a) (hanti : Antitone arc)
    (hreg : Monotone fun a : ℕ ↦ (a:ℝ)*arc a) (harc : ∀a, (arc a)^2*((a:ℝ)+1)≤1)
    {prime : ℕ → ℕ} {cut i x n : ℕ} (hcut : cut ≤ i) (hB : ∀ j,0<C.B j) (hhi : C.hi i ≤ i)
    (hx : x∈C.cell i) (hxn : x≤n) {ε:ℝ} (he : 0≤ε) (he1 : ε≤1)
    (hsep : ((boost C prime i:ℝ)^2)*Real.log (place C.B (i+1)) ≤ place C.B i)
    (hslow : (place C.B (C.hi i):ℝ) ≤ ε*place C.B i)
    (hnear : (1-ε)*Real.log n ≤ Real.log (place C.B i)) :
    (1-ε)*((boost C prime i:ℝ)*arc x*Real.sqrt (Real.log n)) ≤ weight C arc prime cut (C.key i x) ∧
    weight C arc prime cut (C.key i x) ≤ (1+ε)*((boost C prime i:ℝ)*arc x*Real.sqrt (Real.log n)) := by
  rw [weight_eq_prob C arc prime cut i x hcut]
  obtain ⟨hL,hR⟩ := mem_Ico.mp hx
  exact prob_near hnn hanti hreg harc (by positivity) he he1
    (le_lower_of_dvd (place_dvd hhi) hL) hR.le hxn hsep (place_pos hB _) hslow hnear

/-- The normalization used for the collapsed row. The mask indicator is scaled
by A·B and has arithmetic mean near 1; the Bernoulli product divided by
`(A·B log n)` interpolates the smooth weight arc(x)·arc(n-x). -/
theorem normalize_pair {p q A B u v L ε : ℝ} (hA : 0<A) (hB : 0<B) (hL : 0<L)
    (hu : 0≤u) (hv : 0≤v) (he : 0≤ε) (he1 : ε≤1)
    (hp : (1-ε)*(A*u*Real.sqrt L) ≤ p ∧ p ≤ (1+ε)*(A*u*Real.sqrt L))
    (hq : (1-ε)*(B*v*Real.sqrt L) ≤ q ∧ q ≤ (1+ε)*(B*v*Real.sqrt L)) :
    |p*q/(A*B*L) - u*v| ≤ (3*ε)*(u*v) := by
  have h := pair_calibrated (mul_nonneg (mul_nonneg hA.le hu) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg hB.le hv) (Real.sqrt_nonneg _)) he he1 hp hq
  have hroot := Real.sq_sqrt hL.le
  have hA' : (A*u*Real.sqrt L)*(B*v*Real.sqrt L) = (u*v)*(A*B*L) := by nlinarith only [congrArg (fun t ↦ u*v*A*B*t) hroot]
  have hd := mul_pos (mul_pos hA hB) hL
  rw [div_sub' hd.ne',abs_div,abs_of_pos hd,div_le_iff₀ hd]
  rw [hA',mul_comm (u*v) (A*B*L)] at h
  exact h.trans_eq (by ring)

end Erdos66.StreamCal
