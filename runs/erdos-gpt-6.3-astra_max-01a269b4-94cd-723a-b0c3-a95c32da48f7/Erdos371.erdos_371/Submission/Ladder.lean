import Submission.MRGains
import Submission.MRBad
import Submission.MRDecompose
import Submission.MRAmplify

/-!
# The prime ladder

Here is the short-interval estimate, specialized to the hypotheses that we have
for the truncated divisor sums. It is based on the method of Matomäki and
Radziwiłł. A convenient feature of the argument below is that on **each** rung
we re-apply the prime-factor decomposition to the **original** polynomial.
This incurs a new mean-square error `C/log L`, but these errors sum geometrically.
On the last rung the individual power saving of the original polynomial suffices.
-/
noncomputable section
namespace ET
open Real Filter Finset
namespace MR

/-- Data for a single rung. The same decomposition works on every subset
of frequencies in the range. -/
def CanSplit (C N L : ℝ) (F : ℤ → ℂ) : Prop :=
  ∃ (m : ℕ) (b : Fin m → Bin L) (g : Fin m → ℕ → ℂ), (m:ℝ) ≤ L^30 ∧
    (∀ i n, ‖g i n‖ ≤ 1) ∧ ∀ S : Finset ℤ, S ⊆ freqs N →
      (∑ t ∈ S, ‖F t‖^2) ≤ C / log L + L^30 * ∑ i, ∑ t ∈ S, ‖(b i).term N (g i) t‖^2

/-- Cost of one term, restricted to a set on which its prime sum is small. -/
lemma term_cost {D c N L : ℝ} (hL : 2 ≤ L) {S U : Finset ℤ} (hU : U ⊆ S)
    (h : Cheap D c N L S) (b : Bin L) (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1)
    (hb : ∀ t ∈ U, ‖b.poly t‖ ≤ cut c L b.P) :
    (∑ t ∈ U, ‖b.term N g t‖^2) * L^90 ≤ D := by
  refine le_trans ?_ (h b.P b.lower b.upper g hg)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ ↦ by positivity))
  intro t ht
  rw [Bin.term, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb t ht) _) (sq_nonneg _)

/-- A good set pays once for the variance error and once for the small-bin
estimate. Only the latter incurs a polynomial loss from the number of bins. -/
lemma good_cost {D c N L : ℝ} (hD : 0 < D) (hL : 2 ≤ L) {S U : Finset ℤ} (hU : U ⊆ S)
    (h : Cheap D c N L S) {m : ℕ} {b : Fin m → Bin L} {g : Fin m → ℕ → ℂ}
    (hm : (m:ℝ) ≤ L^30) (hg : ∀ i n, ‖g i n‖ ≤ 1) (hb : ∀ t ∈ U, ¬ Bad c b t) :
    L^30 * (∑ i, ∑ t ∈ U, ‖(b i).term N (g i) t‖^2) ≤ D / log L := by
  have hlog := log_pos (show 1 < L by linarith)
  have h1 : 1 ≤ L := by linarith
  have hpow : L^30 * log L * m ≤ L^90 := by
    calc
      _ ≤ L^30 * L * L^30 := mul_le_mul (mul_le_mul_of_nonneg_left
          (log_le_self (by linarith)) (by positivity)) hm (by positivity) (by positivity)
      _ ≤ L^90 := by
        rw [← pow_succ, ← pow_add]
        exact pow_le_pow_right₀ h1 (by decide)
  have hi (i : Fin m) := term_cost hL hU h (b i) (g i) (hg i)
    (fun t ht ↦ not_lt.mp fun hlt ↦ hb t ht ⟨i, hlt⟩)
  have htotal := sum_le_sum (s := univ) fun i _ ↦ hi i
  rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at htotal
  rw [le_div_iff₀ hlog]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < L^90)
  rw [mul_right_comm (L^30) _ (log L), mul_assoc (L^30 * log L)]
  calc
    _ ≤ L^30 * log L * ((m:ℝ) * D) := mul_le_mul_of_nonneg_left htotal (by positivity)
    _ ≤ D * L^90 := by
      rw [← mul_assoc, mul_comm D]
      exact mul_le_mul_of_nonneg_right hpow hD.le

/-- Climb the ladder until the last rung. The natural number `r` is just
an upper bound for the number of steps remaining: as `L` changes to `L⁴`,
it increases by at least one. -/
lemma climb {C D c N A : ℝ} (hC : 0 < C) (hD : 0 < D) (hc : 0 < c) (ha : AmpBound D)
    (F : ℤ → ℂ) (hF : ∀ t ∈ freqs N, ‖F t‖ ≤ N^(-c))
    (hstep : ∀ L : ℝ, A ≤ L → exp (L^3) ≤ N → 2 ≤ L ∧ Gains c L ∧ CanSplit C N L F)
    (r : ℕ) (L : ℝ) (hA : A ≤ L) (hN : exp (L^3) ≤ N) (hr : N < L + r)
    (S : Finset ℤ) (hS : S ⊆ freqs N) (hcheap : Cheap D c N L S) :
    (∑ t ∈ S, ‖F t‖^2) ≤ 4*(C+D)/log L := by
  classical
  induction r generalizing L S with
  | zero =>
    have hL := (hstep L hA hN).1
    have hLN : L ≤ N := (le_self_pow₀ (by linarith) (by decide : (3:ℕ) ≠ 0)).trans
      ((le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans hN))
    simp at hr
    exact False.elim ((not_lt.mpr hLN) hr)
  | succ r ih =>
    obtain ⟨hL, hg, m, b, g, hm, hgb, hsplit⟩ := hstep L hA hN
    have h1 : 1 ≤ L := by linarith
    have hl := log_pos (show 1 < L by linarith)
    let B := S.filter (Bad c b)
    let G := S.filter (fun t ↦ ¬ Bad c b t)
    have hB : B ⊆ freqs N := (filter_subset _ _).trans hS
    have hG : G ⊆ S := filter_subset _ _
    have hcost : (∑ t ∈ G, ‖F t‖^2) ≤ (C+D)/log L := by
      rw [add_div]
      exact (hsplit G (hG.trans hS)).trans (add_le_add le_rfl
        (good_cost hD hL hG hcheap hm hgb (fun _ ht ↦ (mem_filter.mp ht).2)))
    obtain ⟨hcarry, hstop⟩ := carry_or_stop hD ha hc hL hN hg hB b hm
      (fun _ ht ↦ (mem_filter.mp ht).2)
    have hbcost : (∑ t ∈ B, ‖F t‖^2) ≤ (C+D)/log L := by
      rcases le_total N (exp (L^12)) with hs | hs
      · refine le_trans ?_ (le_trans (hstop hs) (by gcongr; linarith))
        exact sum_le_sum fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hF t (hB ht)) _
      have hL4 : L+1 ≤ L^4 := by
        have h : L+1 ≤ L^2 := by nlinarith
        exact h.trans (pow_le_pow_right₀ h1 (by decide))
      have hr' : N < L^4 + r := by rw [Nat.cast_succ] at hr; linarith
      have hN' : exp ((L^4)^3) ≤ N := by rw [← pow_mul]; exact hs
      refine (ih (L^4) (by linarith) hN' hr' B hB (hcarry hs)).trans_eq ?_
      rw [log_pow, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
    rw [← sum_filter_add_sum_filter_not S (Bad c b)]
    refine (add_le_add hbcost hcost).trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hl.le

/-- The entire prime band lies below the stability threshold on each rung. -/
lemma within_stability {L N a : ℝ} (ha : 0 < a) (hL : a⁻¹ ≤ L) (hN : exp (L^3) ≤ N) :
    exp (L^2) ≤ N ^ a := by
  have hn := (exp_pos _).trans_le hN
  rw [rpow_def_of_pos hn, exp_le_exp]
  have h : 1 ≤ L * a := by
    simpa only [inv_mul_cancel₀ ha.ne'] using (mul_le_mul_of_nonneg_right hL ha.le)
  calc
    _ ≤ L^2 * (L * a) := le_mul_of_one_le_right (sq_nonneg _) h
    _ = L^3 * a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_log_iff_exp_le hn).mpr hN) ha.le

end MR

open MR in
/-- A short-interval energy bound from power saving and prime stability. -/
theorem energy_criterion : EnergyCriterion := by
  intro a c ε q ha hc hε hq
  obtain ⟨C, hC, hdec⟩ := mr_decompose
  obtain ⟨D, hD, hamp⟩ := mr_amplify
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((eventually_ge_atTop (2:ℝ)).and <|
    (eventually_ge_atTop a⁻¹).and <| (gains_eventually c hc).and (hdec q hq))
  obtain ⟨L, hL, hεL⟩ := ((eventually_ge_atTop A).and
    (tendsto_log_atTop.eventually_ge_atTop (4*(C+D)/ε))).exists
  obtain ⟨h2, -, hg, -⟩ := hA L hL
  have h1 := one_le_exp (by positivity : 0 ≤ L^2)
  refine ⟨exp (L^2), h1, ?_⟩
  filter_upwards [eventually_ge_atTop (exp (L^3))] with N hN
  intro f hf hs z hz hzq hF
  let F := scaled N (dyad N) (twist f z)
  have hstep (R : ℝ) (hR : A ≤ R) (hNR : exp (R^3) ≤ N) :
      2 ≤ R ∧ Gains c R ∧ CanSplit C N R F := by
    obtain ⟨h2R, har, hgR, hdR⟩ := hA R hR
    exact ⟨h2R, hgR, hdR N hNR f hf (fun p hp hpr ↦
      hs p hp (hpr.trans (within_stability ha har hNR))) z hz hzq⟩
  obtain ⟨r, hr⟩ := exists_nat_gt N
  have hN₀ := (exp_pos _).trans_le hN
  have hsub : freqs (N / exp (L^2)) ⊆ freqs N := fun t ht ↦ mem_freqs.mpr
    ((mem_freqs.mp ht).trans (div_le_self hN₀.le h1))
  refine le_trans (climb hC hD hc hamp F hF hstep r L hL hN (by linarith) _ hsub
    (first_cheap hD hamp h2 hN hg)) ?_
  rw [div_le_iff₀ (log_pos (by linarith : 1 < L)), mul_comm ε]
  exact (div_le_iff₀ hε).mp hεL

end ET
