import Submission.Proof.Critical25

/-! Uniform true-interval sharp comparison and the classical critical `u=3`
lower bound, conditional only on the normalization, profiles and Selberg upper. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Stability25 Contract1 Real Finset Filter
open scoped BigOperators Classical
namespace Actual25

/-- Closed-form/exact normalization conditions on the standard one-dimensional
profiles beyond `Profiles.secant` and `.shift`. -/
structure LinearData (r:ℝ) extends Profiles where
  sandwich : ∀s ≥ (2:ℝ), lo s ≤ r ∧ r ≤ hi s
  below : ∀s > (0:ℝ), s<2 → lo s=0 ∧ hi s=2/s
  middle : ∀s ∈ Set.Icc (2:ℝ) 4, s * lo s = 2*log (s-1)

private lemma obs_nonneg (z:ℕ) (t a:ℝ) : 0 ≤ obs z t a := by unfold obs;positivity

/-- Comparison for all real signed intervals of length `exp t`. -/
theorem sharp {r:ℝ} (hr:0<r) (hn:Normalization r) (hBT:Critical) (F:LinearData r) :
    ∃ (Z:ℕ) (C:ℝ), 0<C ∧ ∀ z ≥ Z, ∀ t ≥ (1:ℝ), ∀ a:ℝ,
      let w := volume z/r
      2 ≤ t*w → t^2*(w*F.lo (t*w)-obs z t a) ≤ C*rate (t*w) ∧
        t^2*(obs z t a-w*F.hi (t*w)) ≤ C*rate (t*w) := by
  obtain ⟨δ,hd,_hd',hdstab⟩ := stable (α:=ℝ)
  obtain ⟨Z,P,hZ,hw,hm,hl⟩ := prices hr hd hn
  let S := observation Z P hm hl
  have hs j t a : S.val j t a = obs (Z+j) t a := rfl
  obtain ⟨K,hK,hK'⟩ := hn
  obtain ⟨B,hB,hB'⟩ := real_BT hBT K hK
  have hends : Endpoints P F.toProfiles S := by
    constructor
    · apply wheel_bound hr F.toProfiles P Z (by simpa using hw 0) F.sandwich
      intro t a;simpa using hs 0 t a
    · refine ⟨B,hB.le,?_⟩
      intro j t ht a hu
      have hcap := hK' (Z+j) (by omega)
      have ht' : t/2 < r/volume (Z+j) := by
        rw [hw] at hu
        rw [div_lt_div_iff₀ (by norm_num) (volume_pos _)]
        rw [←mul_div_assoc,div_lt_iff₀ hr] at hu;linarith
      have hb := hB' (Z+j) a t (by omega) ht (by linarith only [ht',(abs_le.mp hcap).2])
      have wp := P.wpos j
      have ht0 : 0<t := by linarith
      obtain ⟨h0,h2⟩ := F.below _ (mul_pos ht0 wp) hu
      have hε : P.w j * (2/(t*P.w j)) = 2/t := by field_simp
      unfold defect;rw [hs,h0,h2,hε,mul_zero,zero_sub]; apply max_le _ hb
      have hactual := obs_nonneg (Z+j) t a
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (neg_nonpos.mpr hactual)) hB.le
  obtain ⟨C,hC,h⟩ := hdstab P F.toProfiles S hends
  refine ⟨Z,C,hC,?_⟩
  intro z hz t ht a w hu
  have heq : Z+(z-Z)=z := by omega
  have hw' : P.w (z-Z) = w := by rw [hw,heq]
  have hroot := h (z-Z) t a ht (hw' ▸ hu)
  unfold defect at hroot
  rw [hs,heq,hw'] at hroot
  exact max_le_iff.mp hroot

private lemma log_floor_exp {t:ℝ} (ht:6 ≤ t) :
    let z := ⌊exp (t/3)⌋₊
    t/3-1 ≤ log z ∧ log z ≤ t/3 := by
  intro z
  have he := add_one_le_exp (t/3)
  have hz : exp (t/3)/2 ≤ z := by dsimp [z];linarith [Nat.lt_floor_add_one (exp (t/3))]
  have h := log_le_log (by positivity: 0< exp (t/3)/2) hz
  rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at h
  constructor
  · linarith [log_two_lt_d9]
  · exact (log_le_log (lt_of_lt_of_le (by positivity: 0<exp (t/3)/2) hz) (Nat.floor_le (exp_pos _).le)).trans_eq (log_exp _)

/-- At cutoff `⌊exp(t/3)⌋`, the exact density lower main term is `2 log(2)/t`
with an absolute (row- and length-independent) `O(t⁻²)` error. -/
theorem sharp_three_real {r:ℝ} (hr:0<r) (hn:Normalization r) (hBT:Critical) (F:LinearData r) :
    ∃ C > (0:ℝ), ∀ᶠ t:ℝ in atTop, ∀a:ℝ,
      t^2*(2*log 2/t-obs ⌊exp (t/3)⌋₊ t a) ≤ C := by
  obtain ⟨Z,C,hC,h⟩ := sharp hr hn hBT F
  obtain ⟨K,hK,hK'⟩ := hn
  refine ⟨C+24*(K+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (12*(K+1)),eventually_ge_atTop ((12:ℝ)+3*Z)] with t ht htZ
  intro a
  let z := ⌊exp (t/3)⌋₊
  have hz : Z ≤ z := (Nat.le_floor_iff (exp_pos _).le).mpr (by linarith [add_one_le_exp (t/3)])
  have hz4 : 4 ≤ z := (Nat.le_floor_iff (exp_pos _).le).mpr (by norm_num;linarith [add_one_le_exp (t/3)])
  have hlog := log_floor_exp (t:=t) (by linarith)
  have h1 : t/3-1 ≤ log z := hlog.1
  have h2 : log z ≤ t/3 := hlog.2
  let w := volume z/r
  let q := r/volume z
  let s := t*w
  have hp : 0<w := div_pos (volume_pos _) hr
  have hq : 0<q := div_pos hr (volume_pos _)
  have ht0 : 0<t := by linarith
  have ht' : q*s=t := by dsimp [q,s,w];field_simp [(volume_pos _).ne']
  have hq' : |q-log z| ≤ K := hK' _ hz4
  have hb := abs_le.mp hq'
  have hu : s ∈ Set.Icc 2 4 := by
    constructor
    · apply (le_of_mul_le_mul_left (a:=q) _ hq);rw [ht'];linarith
    · apply (le_of_mul_le_mul_left (a:=q) _ hq);rw [ht'];linarith
  have hmain := (h z hz t (by linarith) a hu.1).1
  have hcap : rate s ≤ 1 := by unfold rate; rw [exp_le_one_iff];linarith [le_max_left 0 (s-3)]
  have hmodel : t^2*(w*F.lo s-obs z t a) ≤ C := hmain.trans (mul_le_of_le_one_right hC.le hcap)
  have hl := F.middle s hu
  have hs2 : 1 ≤ s-1 := by linarith [hu.1]
  have hsl : log 2-log (s-1) ≤ max 0 (3-s) := by
    rw [←log_div (by norm_num) (by linarith)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0<s-1)]
    have hnn := le_max_left 0 (3-s);have hle := le_max_right 0 (3-s)
    nlinarith [mul_nonneg hnn (sub_nonneg.mpr hs2)]
  have hpar : t*max 0 (3-s) ≤ 12*(K+1) := by
    by_cases hs3 : 3 ≤ s
    · rw [max_eq_left (by linarith : 3-s ≤ 0)];linarith
    · rw [max_eq_right (by linarith : 0 ≤ 3-s)]
      have h' : q*(3-s) ≤ 3*(K+1) := by linarith only [ht',hb.2,h2]
      have ht4 : t ≤ 4*q := by linarith
      exact (mul_le_mul_of_nonneg_right ht4 (by linarith : 0 ≤ 3-s)).trans (by linarith only [h'])
  have h1' : t*(log 2-log (s-1)) ≤ 12*(K+1) := (mul_le_mul_of_nonneg_left hsl ht0.le).trans hpar
  have h2' : t^2 * (w*F.lo s) = t*(2*log (s-1)) := by rw [←hl];dsimp [s];ring
  change t^2*(2*log 2/t-obs z t a) ≤ _
  rw [mul_sub,show t^2*(2*log 2/t)=2*t*log 2 by field_simp]
  linarith only [hmodel,h1',h2']

private lemma int_eq (z H:ℕ) (a:ℤ) : rough z ((a:ℝ)-1) (H:ℝ) = intRough z H a := by
  ext x;rw [mem_rough,intRough,mem_filter,mem_Ico]
  have hx : ((a:ℝ)-1 < x ∧ (x:ℝ) ≤ (a:ℝ)-1+(H:ℝ)) ↔ (a ≤ x ∧ x < a+H) := by
    rw [show (a:ℝ)-1=((a-1:ℤ):ℝ) by push_cast;rfl,
      show (((a-1:ℤ):ℝ)+(H:ℝ))=(((a-1:ℤ)+(H:ℤ):ℤ):ℝ) by push_cast;rfl,
      Int.cast_lt,Int.cast_le]; omega
  rw [hx]

/-- The signed integer `u=3` input, in the exact form needed by a one-split
sieve argument with a second-order error term. -/
theorem sharp_three {r:ℝ} (hr:0<r) (hn:Normalization r) (hBT:Critical) (F:LinearData r) :
    ∃ C > (0:ℝ), ∀ᶠ H:ℕ in atTop, ∀a:ℤ,
      (H:ℝ)*(2*log 2)/log H - C*(H:ℝ)/(log H)^2 ≤
        (↑(intRough ⌊(H:ℝ)^(1/3:ℝ)⌋₊ H a).card:ℝ) := by
  obtain ⟨C,hC,hclose⟩ := sharp_three_real hr hn hBT F
  use C,hC
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually hclose,eventually_ge_atTop (2:ℕ)] with H hR hH
  intro a
  have hp : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hl : 0<log H := log_pos (by exact_mod_cast (show 1<H by omega))
  have hpow : exp (log H/3)=(H:ℝ)^(1/3:ℝ) := by rw [rpow_def_of_pos hp];congr 1; ring
  have hb := hR ((a:ℝ)-1)
  change (log H)^2*(2*log 2/log H-obs ⌊exp (log H/3)⌋₊ (log H) ((a:ℝ)-1)) ≤ C at hb
  rw [hpow,obs,exp_log hp,int_eq] at hb
  field_simp [hl.ne',hp.ne'] at hb ⊢; linarith only [hb]

#print axioms sharp_three
end Actual25
