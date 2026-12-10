import Submission.PrimeCutFrame773

/-! # Eventual input law at the canonical heights

All geometry, row probability caps, and the significant four-word count on the
surviving pairs have the same cut and envelope. This module does not assume a
particular choice of the favorable prime scale or a rate in the subpower bounds.
-/

namespace Erdos773.PrimeCut
set_option exponentiation.threshold 1024
noncomputable section
open Finset Filter GenuinePrimeCut

abbrev Scale (M : ℕ → ℕ) (k : ℕ) := M k ^ 1000

/-- The exact original form, not restricted to the good rows. -/
abbrev form (M : ℕ) (P : Finset ℕ) := FrameForm.form (M^1000)
  (FlatLaw.support P (2*M*(M^1000)) (M^999)) (FlatLaw.weight P (2*M*(M^1000)) (M^999)) FlatLaw.z

/-- A ready cut; includes the small-period room independently of the number of
surviving rows. No positivity of the words is required in `Ready.hit_pow`. -/
structure Ready (M : ℕ) (P : Finset ℕ) (D : ℝ) : Prop extends Geometry M P D where
  Mpos : 0 < M
  Jpos : 0 < P.card
  Jle : P.card ≤ M
  D_one : 1 ≤ D
  roomJ : 32*D ≤ P.card
  roomL : 128*D ≤ ((M^999:ℕ):ℝ)
  detFit : (geom M P.card D * (M:ℝ)^2)^2 ≤ ((M^1000:ℕ):ℝ)

/-- At this cut, the *same four* signed root words have significant correlation
under the row measure expected by `FrameWindowPhysical.hcount_pow`. -/
theorem Ready.hit_pow {M : ℕ} {P : Finset ℕ} {D : ℝ} (rdy : Ready M P D)
    (hp : ∀ p∈P, 0<p ∧ p ≤ 2*M) (w : Terminal.Words (M^1000)) (hw : ∀ i x, |w i x| ≤ 1)
    (ht : 1/D ≤ |Terminal.physical (form M P) w|) :
    1/(2*D) ≤ ‖∑ b ∈ cutPairs P D, (rowProb P b : ℂ) * FrameWindowPhysical.rowMean M (M^1000) b
      (cword (w 0)) (cword (w 1)) (cword (w 2)) (cword (w 3))‖ := by
  apply hit rdy.Mpos (pow_pos rdy.Mpos 999) (pow_succ' M 999) hp rdy.D_one rdy.roomJ rdy.roomL w hw
  change _ ≤ |Terminal.physical (FrameForm.form _ _ _ _) w| at ht
  simpa only [← pow_succ' M 999] using ht

/-- Point cap on the *original* (possibly zero-mass) labels; the natural CRT row
coordinates are not used to count the measure. -/
theorem Ready.joint {M : ℕ} {P : Finset ℕ} {D : ℝ} (rdy : Ready M P D) (b : ℕ×ℕ) (z : ℤ) :
    rowProb P b * FrameWindow.lagWeight (M^998) z ≤ (geom M P.card D)^2/((M^1000:ℕ):ℝ) :=
  joint_cap rdy.Mpos (pow_pos rdy.Mpos _) (pow_add M 2 998) rdy.Jpos rdy.Jle rdy.D_one b z

private theorem slow_le_short {M : ℕ → ℕ} {x : ℕ → ℝ} (hx : Slow (Scale M) x) :
    ∀ᶠ k in atTop, x k ≤ (M k:ℝ) := by
  filter_upwards [hx.bound (by norm_num : (0:ℝ)<1/1000)] with k hk
  simpa only [Scale, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _), Nat.cast_ofNat,
    show (1000:ℝ)*(1/1000)=1 by norm_num, Real.rpow_one] using hk

/-- Uniform original-label geometry and retained count at every sufficiently
large point of any sequence of prime pools with subpower inverse density. Apply
at `M := FlatScale.M ∘ s`, `P := FlatScale.P ∘ s` for any strict subsequence. -/
theorem ready_seq {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {P : ℕ → Finset ℕ}
    (hJ : ∀ᶠ k in atTop, 0 < (P k).card ∧ (P k).card ≤ M k)
    (hP : ∀ᶠ k in atTop, ∀ p ∈ P k, M k ≤ p ∧ p ≤ 2*M k)
    (hp : ∀ᶠ k in atTop, ∀ p ∈ P k, p.Prime ∧ p ≠ 2)
    (hC : Slow (Scale M) (fun k ↦ ratio (M k) (P k).card)) {D : ℕ → ℝ} (hD : Slow (Scale M) D) :
    Slow (Scale M) (fun k ↦ geom (M k) (P k).card (D k)) ∧
      Slow (Scale M) (fun k ↦ 2*D k) ∧ ∀ᶠ k in atTop, Ready (M k) (P k) (D k) := by
  have hn : Tendsto (Scale M) atTop atTop := (tendsto_pow_atTop (by decide : 1000≠0)).comp hM
  have c (a : ℝ) (ha : 1 ≤ a) := Slow.const hn ha
  have hK : Slow (Scale M) (fun k ↦ geom (M k) (P k).card (D k)) :=
    ((c 64 (by norm_num)).mul hD).mul (hC.pow 2)
  refine ⟨hK,(c 2 (by norm_num)).mul hD,?_⟩
  filter_upwards [hJ,hP,hp,hD.one_le, hM.eventually_ge_atTop 1, slow_le_short hK,
    slow_le_short (((c 32 (by norm_num)).mul hD).mul hC), slow_le_short ((c 128 (by norm_num)).mul hD)]
    with k hJ hP hp hd hm hKim h32 h128
  let m := M k; let J := (P k).card; let d := D k; let K := geom m J d
  have hm0 : 0 < m := hm
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ.1
  have hJD : 32*d ≤ J := by
    change 32*d*((m:ℝ)/J) ≤ m at h32
    rw [← mul_div_assoc] at h32
    have h31 := (div_le_iff₀ hJ').mp h32
    rw [mul_comm (m:ℝ) (J:ℝ)] at h31
    exact le_of_mul_le_mul_right h31 hm'
  have hK64 := geom_ge hJ.1 hJ.2 hd
  refine ⟨geometry hm0 hJ.1 hJ.2 hP hp hd, hm,hJ.1,hJ.2,hd,hJD,?_,?_⟩
  · exact h128.trans (by exact_mod_cast (Nat.le_pow (a:=m) (by decide : 0<999)))
  · change (K*(m:ℝ)^2)^2 ≤ ((m^1000:ℕ):ℝ)
    calc
      (K*(m:ℝ)^2)^2 ≤ ((m:ℝ)*(m:ℝ)^2)^2 := by gcongr
      _ = (m:ℝ)^6 := by ring
      _ ≤ _ := by rw [Nat.cast_pow]; exact pow_le_pow_right₀ hm1 (by decide)

end
end Erdos773.PrimeCut
