import Submission.HNWork.PathLattice
import Submission.HNWork.PathForecast
import Submission.HNWork.PathCoding

/-! # Comparing two paths with the same finite record

Round *lifts* of the initial fine observation. For two samples with the same initial
tag, one small physical character aligns their fine charts. The corrected difference
annihilates the fine lattice at each subsequent epoch: good blocks use the forecast,
and flagged blocks instead use a fixed coarse tag at each of the four steps.
-/
noncomputable section
open Set Filter Function
namespace HNWork.GD.PathCover
open HNWork.Dual HNWork.GaussianTower

private def rep (t : T) : ℝ := AddCircle.equivIco (1:ℝ) 0 t
private lemma rep_coe (t : T) : ((rep t : ℝ) : T) = t := AddCircle.coe_equivIco
private lemma abs_rep_le (t : T) : |rep t| ≤ 1 := by
  have h := (AddCircle.equivIco (1:ℝ) 0 t).property
  unfold rep; rw [abs_of_nonneg h.1]; simpa using h.2.le

private def pairLift (m : ℕ) (x : Y) : ℂ :=
  ⟨rep (x.val (fineUnit m)), -rep (x.val (unitI*fineUnit m))⟩
private def liftParam (m : ℕ) (x : Y) : ℂ := pairLift m x * GaussianInt.toComplex den ^ m

private lemma norm_liftParam (m : ℕ) (x : Y) : ‖liftParam m x‖ ≤ 2*‖GaussianInt.toComplex den^m‖ := by
  rw [liftParam,norm_mul]; gcongr
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [pairLift,abs_neg]
  linarith [abs_rep_le (x.val (fineUnit m)), abs_rep_le (x.val (unitI*fineUnit m))]

private theorem normalized_kills (m : ℕ) (x : Y) : Kills m (x - physical (liftParam m x)) := by
  have e : liftParam m x * (fineUnit m : ℂ) = pairLift m x :=
    mul_inv_cancel_right₀ (pow_ne_zero _ den_ne_zero) _
  apply eval_gauss_of_pair
  · change x.val _ - ((((liftParam m x * (fineUnit m : ℂ)).re : ℝ) : T)) = 0
    rw [e, sub_eq_zero]; exact (rep_coe _).symm
  · have ei : liftParam m x * (unitI * fineUnit m : B).val = pairLift m x * Complex.I := by
      change liftParam m x * (Complex.I * (fineUnit m : ℂ)) = _
      rw [mul_comm Complex.I, ← mul_assoc, e]
    change x.val _ - ((((liftParam m x * (unitI * fineUnit m : B).val).re : ℝ) : T)) = 0
    rw [ei, Complex.mul_I_re, sub_eq_zero]; simp [pairLift,rep_coe]

/-- A fixed finite initial net suffices, independent of path length. -/
theorem initial_tags (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (N : ℕ) (tag : Y → Fin N), ∀ x y, tag x = tag y →
      ∃ c : ℂ, ‖c‖ ≤ ρ ∧ Kills m (x-y-physical c) := by
  obtain ⟨N,tag,ht⟩ := compact_tags (isCompact_closedBall (0:ℂ) (2*‖GaussianInt.toComplex den^m‖)) hρ
    (liftParam m) (fun x ↦ by simpa [Metric.mem_closedBall] using norm_liftParam m x)
  refine ⟨N,tag,fun x y h ↦ ⟨liftParam m x - liftParam m y, by simpa only [dist_eq_norm] using (ht x y h).le, ?_⟩⟩
  rw [physical_sub, show x-y-(physical (liftParam m x)-physical (liftParam m y)) =
    (x-physical (liftParam m x)) - (y-physical (liftParam m y)) by abel]
  intro a
  exact sub_eq_zero.mpr ((normalized_kills m x a).trans (normalized_kills m y a).symm)

private lemma base_dist {m : ℕ} {x y : Y} {c : ℂ} (hz : Kills m (x-y-physical c))
    {b : B0} {a : GaussianInt} (ha : incl b = gauss a * fineUnit m) :
    dist ((P x).val b) ((P y).val b) ≤ ‖c‖ * ‖(b:ℂ)‖ := by
  have e : (x-y-physical c).val (incl b) = 0 := ha ▸ hz a
  rw [dist_eq_norm, show (P x).val b - (P y).val b = (physical c).val (incl b) from sub_eq_zero.mp e]
  exact norm_physical_eval _ _

/-- If two samples have equal initial tags, equal bad-block masks, and equal payloads
on the flagged blocks, then their entire length-`< 4*k` paths are `r`-close. -/
theorem tracking_tags {K : Set Y} (hK : IsCompact K) (hp : InjOn P K)
    {r : ℝ} (hr : 0 < r) {M : ℕ} (phaseTag : T × T → Fin M)
    (hphase : ∀ a b, phaseTag a = phaseTag b → dist a b < 1/20) :
    ∃ (N : ℕ) (tag : Y → Fin N), ∀ (k : ℕ) (x y : Y), tag x = tag y →
      badBlocks K k x = badBlocks K k y →
      (∀ i ∈ badBlocks K k x, ∀ t : Fin 4,
        phaseTag (chart (4*i.val+(t.val+1)) x) = phaseTag (chart (4*i.val+(t.val+1)) y)) →
      ∀ j < 4*k, dist (chart j x) (chart j y) ≤ r := by
  classical
  obtain ⟨F,δ,hδ,forecast⟩ := compact_core_forecast hK hp 4 (by norm_num : (0:ℝ) < 1/20)
  obtain ⟨m,hm⟩ := common_denominator F
  let Bnd := ∑ b ∈ F, ‖(b:ℂ)‖
  have hB : 0 ≤ Bnd := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let ρ := min (min r (1/20)) (δ/(Bnd+1))
  have hρ : 0 < ρ := lt_min (lt_min hr (by norm_num)) (div_pos hδ (by linarith))
  have ρr : ρ ≤ r := (min_le_left ..).trans (min_le_left ..)
  have ρs : ρ ≤ 1/20 := (min_le_left ..).trans (min_le_right ..)
  have ρb (b : B0) (hb : b ∈ F) : ρ*‖(b:ℂ)‖ ≤ δ := by
    have hb' : ‖(b:ℂ)‖ ≤ Bnd := Finset.single_le_sum (fun (c : B0) _ ↦ norm_nonneg (c:ℂ)) hb
    exact (mul_le_mul_of_nonneg_left (show ‖(b:ℂ)‖ ≤ Bnd+1 by linarith) hρ.le).trans
      ((le_div_iff₀ (by linarith : 0 < Bnd+1)).mp (min_le_right ..))
  obtain ⟨N,tag,init⟩ := initial_tags m hρ
  refine ⟨N,tag,fun k x y he hmask hpay ↦ ?_⟩
  obtain ⟨c,hc,hz⟩ := init x y he
  let z := x-y-physical c
  have corr (j : ℕ) : shift j z = shift j x - shift j y - physical (c*v^j) := by
    simp only [z, map_sub, shift_physical]
  have nc (j : ℕ) : ‖c*v^j‖ = ‖c‖ := by simp [norm_pow,norm_v]
  have block (i : Fin k) (hs : Kills m (shift (4*i.val) z)) :
      ∀ t ≤ 4, Kills m (shift (4*i.val+t) z) := by
    intro t ht; rw [shift_add]; apply hs.block _ t ht
    intro j
    have close : dist (chart (j.val+1) (shift (4*i.val) x)) (chart (j.val+1) (shift (4*i.val) y)) < 1/20 := by
      by_cases hi : i ∈ badBlocks K k x
      · apply hphase; simpa only [chart_shift] using hpay i hi j
      · have hy : i ∉ badBlocks K k y := hmask ▸ hi
        apply forecast _ (by simpa only [shift_iterate, mem_badBlocks, not_not] using hi)
          _ (by simpa only [shift_iterate, mem_badBlocks, not_not] using hy) _ j
        intro b hb
        obtain ⟨a,ha⟩ := hm b hb
        rw [corr] at hs
        exact (base_dist hs ha).trans ((mul_le_mul_of_nonneg_right ((nc _).le.trans hc) (norm_nonneg _)).trans (ρb b hb))
    rw [corr,chart_sub,chart_sub]
    apply (norm_sub_le ..).trans_lt
    rw [← dist_eq_norm]
    have small := (norm_chart_physical (j.val+1) (c*v^(4*i.val))).trans (((nc _).le.trans hc).trans ρs)
    linarith
  have start : ∀ i ≤ k, Kills m (shift (4*i) z) := by
    intro i hi
    induction i with
    | zero => simpa only [Nat.mul_zero,shift_zero] using hz
    | succ i ih => exact block ⟨i,by omega⟩ (ih (by omega)) 4 le_rfl
  intro j hj
  have hi : j/4 < k := by omega
  have hlat := block ⟨j/4,hi⟩ (start _ hi.le) (j%4) (by omega)
  change Kills m (shift (4*(j/4)+j%4) z) at hlat
  rw [show 4*(j/4)+j%4 = j by omega] at hlat
  have h0 : chart j z = 0 := by simpa only [chart_shift,Nat.add_zero] using hlat.chart_zero
  have e : chart j x - chart j y = chart j (physical c) := sub_eq_zero.mp (by simpa only [z,chart_sub] using h0)
  rw [dist_eq_norm,e]; exact (norm_chart_physical j c).trans (hc.trans ρr)

end HNWork.GD.PathCover
