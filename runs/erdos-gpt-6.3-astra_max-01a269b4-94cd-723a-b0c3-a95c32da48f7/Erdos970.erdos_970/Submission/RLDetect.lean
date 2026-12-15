import Submission.Base
import Submission.RLargeDef
import Submission.Col
import Submission.RLDetectWeights

/-!
# Detection of exceptional aligned primes

On the initial part of the block the exceptional threshold is at least
`1.625*y / log y`. After factoring out `r`, all these columns fit into the
same interval of length `1.05*y`. The Selberg test on this interval costs
only `1.5*y / log y` in its main term. The remaining excess is detected by
the extended discrepancies, since on aligned primes they are actual
residue-class discrepancies.
-/

set_option autoImplicit false
noncomputable section
namespace E970.RatCol
open Real Finset Filter

namespace DetectAux

/-- Both the cutoff and all moduli `V*m` are below every `r` in the block. -/
private lemma block_size (C : ℕ) : ∀ᶠ R : ℝ in atTop, ∀ (y : ℝ) (z : ℕ) (U : ℤ) (V : ℕ),
    Params C R y z U V → (z:ℝ) ≤ R ∧ (V:ℝ)*y^3 ≤ R := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (isLittleO_log_rpow_rpow_atTop ((C*3:ℕ):ℝ) (show (0:ℝ) < 0.99 by norm_num)).bound
      zero_lt_one] with R hR hl y z U V h
  have hR0 := zero_lt_one.trans hR
  have hy0 := zero_lt_one.trans h.hy
  have hlog : (log R)^(C*3) ≤ R^(0.99:ℝ) := by
    simpa only [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (log_nonneg hR.le) _),
      Real.norm_of_nonneg (rpow_nonneg hR0.le _), one_mul] using hl
  have hsize : (V:ℝ)*y^3 ≤ R := by
    calc
      _ ≤ R^(0.01:ℝ) * ((log R)^C)^3 := mul_le_mul h.hV (pow_le_pow_left₀ hy0.le h.hhi _)
        (by positivity) (by positivity)
      _ ≤ R^(0.01:ℝ) * R^(0.99:ℝ) := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by rw [← rpow_add hR0, show (0.01:ℝ) + 0.99 = 1 by norm_num, rpow_one]
  have hz0 : (0:ℝ) < z := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.hz)
  have hV1 : (1:ℝ) ≤ V := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h.hv.ne'
  refine ⟨?_, hsize⟩
  calc
    _ ≤ y := (log_le_log_iff hz0 hy0).mp (by linarith [h.hzhi, log_pos h.hy])
    _ ≤ y^3 := by simpa using pow_le_pow_right₀ h.hy.le (show 1 ≤ 3 by decide)
    _ ≤ (V:ℝ)*y^3 := le_mul_of_one_le_left (by positivity) hV1
    _ ≤ _ := hsize

private lemma coprime_modulus {r V m : ℕ} {y : ℝ} (hp : r.Prime) (hv : 0 < V)
    (hsmall : (V:ℝ)*y^3 < r) (hm : m ∈ seg (y^3)) : r.Coprime (V*m) := by
  obtain ⟨hm0, hmY⟩ := mem_seg.mp hm
  have hlt : V*m < r := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hmY (Nat.cast_nonneg _)).trans_lt hsmall
  exact hp.coprime_iff_not_dvd.mpr fun hd ↦ hlt.not_ge (Nat.le_of_dvd (Nat.mul_pos hv hm0) hd)

/-- The change of variables costs less than one extra point in length,
since the remainder lies in `(-r,0]`. We use the upper endpoint of the
initial block only in the lower bound for the exceptional threshold. -/
private lemma shape {R y : ℝ} {a : ℤ} {r z : ℕ} (hy : 20 ≤ y) (hp : r.Prime)
    (hlo : R < (r:ℝ)) (hhi : (r:ℝ) ≤ 1.2*R) (hz : z < r)
    (he : 1.95 * (R*y/r) / log y < col (R*y) a r z) :
    1.625*y / log y ≤ col (1.05*y) (shift a r) 1 z := by
  have hy0 : 0 ≤ y := by linarith
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr hp.pos
  have hrough (p : ℕ) (hpz : p ∈ Nat.primesBelow z) : ¬ p ∣ r := by
    obtain ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp hpz
    exact fun hd ↦ (hlt.trans hz).ne ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hd)
  have hc := col_factor (R*y) a r 1 z hp.pos hrough
  rw [mul_one] at hc
  have hlen : (R*y - rem a r)/r ≤ 1.05*y := by
    have hrem : -(r:ℝ) < rem a r := by exact_mod_cast neg_lt_rem a r hp.pos
    rw [div_le_iff₀ hr0]
    calc
      _ ≤ (r:ℝ)*y + r := by linarith [mul_le_mul_of_nonneg_right hlo.le hy0]
      _ = (y+1)*r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr0.le
  calc
    _ ≤ 1.95 * (R*y/r) / log y := by
      refine div_le_div_of_nonneg_right ?_ (log_nonneg (by linarith))
      rw [← mul_div_assoc, le_div_iff₀ hr0]
      linarith only [mul_le_mul_of_nonneg_right hhi hy0]
    _ ≤ col (R*y) a r z := he.le
    _ = col ((R*y - rem a r)/r) (shift a r) 1 z := hc
    _ ≤ _ := col_mono hlen _ _ _

private lemma gap : ∀ᶠ y : ℝ in atTop, y^(0.95:ℝ) ≤ 0.125*y / log y := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop (show (0:ℝ) < 0.05 by norm_num)).bound
      (show (0:ℝ) < 0.125 by norm_num)] with y hy hl
  have hy0 := zero_lt_one.trans hy
  have hlog := log_pos hy
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (rpow_nonneg hy0.le _)] at hl
  rw [le_div_iff₀ hlog]
  calc
    _ ≤ y^(0.95:ℝ) * (0.125 * y^(0.05:ℝ)) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← rpow_add hy0, show (0.95:ℝ) + 0.05 = 1 by norm_num, rpow_one]

end DetectAux

open DetectAux

/-- One bounded test detects every exceptional prime in the initial block. -/
theorem detect (hm : Matching) : Detect := by
  intro C
  obtain ⟨Y, hY⟩ := eventually_atTop.mp ((eventually_ge_atTop (20:ℝ)).and (gap.and weights))
  have ht : Tendsto (fun R : ℝ ↦ (log R)^50) atTop atTop :=
    (tendsto_pow_atTop (by decide : 50 ≠ 0)).comp tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop Y, block_size C] with R hR hs
  intro y z a U V h
  obtain ⟨hy, hgap, w, hw, htest⟩ := hY y (hR.trans h.hlo)
  obtain ⟨hz, hV⟩ := hs y z U V h
  refine ⟨w, hw, fun r hr hp he ↦ ?_⟩
  obtain ⟨hrhi, hrlo⟩ := mem_sdiff.mp hr
  have hlo : R < (r:ℝ) := lt_of_not_ge fun hle ↦ hrlo (mem_seg.mpr ⟨hp.pos, hle⟩)
  have hshape := shape hy hp hlo (mem_seg.mp hrhi).2 (Nat.cast_lt.mp (hz.trans_lt hlo)) he.2
  calc
    _ ≤ 0.125*y / log y := hgap
    _ = 1.625*y / log y - 1.5*y / log y := by ring
    _ ≤ col (1.05*y) (shift a r) 1 z - 1.5*y / log y := sub_le_sub hshape le_rfl
    _ ≤ ∑ m ∈ seg (y^3), w m * (countMod (1.05*y) (shift a r) m - (⌊1.05*y⌋₊:ℝ)/m) :=
      htest (shift a r) z h.hz h.hzlo
    _ = _ := by
      -- Alignment makes the extended test exact, term by term.
      refine sum_congr rfl fun m hm' ↦ ?_
      rw [hm.actual _ a U V r m h.hv hp.pos (mem_seg.mp hm').1
        (coprime_modulus hp h.hv (hV.trans_lt hlo) hm') he.1]

end E970.RatCol
