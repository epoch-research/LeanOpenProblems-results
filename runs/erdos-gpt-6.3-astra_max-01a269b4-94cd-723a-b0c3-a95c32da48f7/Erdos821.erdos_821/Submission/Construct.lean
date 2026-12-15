import Submission.Depth
import Submission.LabelsOK
import Submission.Sources
/-! At each sufficiently large scale the correlated pair of test functions
and the two supplies of primes give a sieve frame. -/
noncomputable section
namespace E821
open Finset Real Filter

lemma sq_two (l : ℕ) (h : 4 ≤ l) : l*l ≤ 2^l := by
  induction l, h using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; nlinarith

private lemma size_log (k : ℕ) (hk : 100 ≤ k) : k^200*8 + 1 ≤ k^202 := by
  have hv : 10 ≤ k^2 := (show 10 ≤ k from by omega).trans (Nat.le_pow (by decide))
  have he : 0 < k^200 := pow_pos (by omega) _
  rw [show 202 = 200+2 by decide, pow_add]
  have := Nat.mul_le_mul_left (k^200) hv; omega

lemma moments_choice (k C : ℕ) (hk : 100 ≤ k) (hc : 202*2^500 ≤ C) :
    Moments ((k^C:ℕ):ℝ) ((2^(k^200))^8) 500 := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hb (n : ℕ) (hn : n ≤ (2^(k^200))^8) (i : ℕ) (hi : i ≤ 500) :
      (1+log (n:ℝ))^(2^i) ≤ ((k^C:ℕ):ℝ) := by
    have he : 1 + log (n:ℝ) ≤ (k:ℝ)^202 := by
      have hx : log (n:ℝ) ≤ ↑(k^200 * 8:ℕ) := by
        rcases n.eq_zero_or_pos with rfl|hp
        · simp
        rw [← pow_mul] at hn
        refine (log_le_log (by positivity : 0 < (n:ℝ)) (show (n:ℝ) ≤ (2:ℝ)^(k^200*8) by exact_mod_cast hn)).trans ?_
        rw [log_pow]; exact mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])
      refine (add_le_add le_rfl hx).trans ?_
      rw [add_comm]; exact_mod_cast size_log k hk
    refine (pow_le_pow_left₀ (by linarith [log_natCast_nonneg n]) he _).trans ?_
    rw [← pow_mul, Nat.cast_pow]
    generalize 500 = H at hi hc
    exact pow_le_pow_right₀ hk' ((Nat.mul_le_mul_left 202 (Nat.pow_le_pow_right (by decide : 0 < 2) hi)).trans hc)
  exact ⟨by rw [Nat.cast_pow]; exact one_le_pow₀ hk',
    fun n hn i hi => (tau_harm n i).trans (hb n hn i hi),
    fun n hn i hi => (tau_sum n i).trans (mul_le_mul_of_nonneg_left (hb n hn i hi) (by positivity))⟩

lemma marker_room (l C : ℕ) (hl : C*200000 ≤ l) : ((2^l)^C)^200000 ≤ (2:ℕ)^((2^l)^2) := by
  rw [← pow_mul,← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  rw [pow_two]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (hl.trans Nat.lt_two_pow_self.le)

lemma season_exists {d : ℕ} (hd : Stocks d) (C r : ℕ) (hr : 10 ≤ r) (hc : 202*2^500 ≤ C)
    (hc' : 100*d ≤ C) : ∀ᶠ l : ℕ in atTop, ∃ a : Frame, Season a l C r := by
  have hc0 : 202 ≤ C := (Nat.le_mul_of_pos_right _ (by positivity)).trans hc
  filter_upwards [Band.uniform C (40000*r) (by omega), eventually_ge_atTop (100000000*r),
    eventually_ge_atTop (C*200000), eventually_ge_atTop (16*d)] with l hcorr hrk hck hdk
  let k : ℕ := 2^l
  let X : ℕ := 2^(k^200)
  let B : ℕ := 2^(k^2)
  let Y : ℕ := 2^(k^22)
  let K := k^C
  let G := (2:ℕ)^(k^200/(20000*r))
  let U := (2:ℕ)^(k^200/(10000*r))
  have hlk : l ≤ k := Nat.lt_two_pow_self.le
  have hk : 1000000 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have hpoly : k^202 ≤ K := Nat.pow_le_pow_right hk0 hc0
  have hK : 1000000 ≤ K := hk.trans ((Nat.le_pow (by decide)).trans hpoly)
  have hrm : K^200000 ≤ B := marker_room l C hck
  have hg : Depth k r X Y B U G := depth_choice k r hr (hrk.trans hlk)
  have hd' : 2*d*l ≤ k := (Nat.mul_le_mul_right l (by omega : 2*d ≤ l)).trans (sq_two l (by omega))
  obtain ⟨b,hb⟩ := label_choice hd l k C rfl hdk (by omega) hd' hc' hrm
  obtain ⟨J,S,hj⟩ := short_choice hd k K (by omega) (by omega) hpoly
  have hgap : 2*J < 2^(k^19) := (Nat.mul_le_mul_left 2 hj.max).trans_lt hg.gap
  have hlabels (p : ℕ) (hp : p ∈ b.P) : 2*J < p ∧ p ≤ Y :=
    ⟨hgap.trans_le (hb.min _ hp), (hb.max _ hp).le⟩
  have hj' (j : ℕ) (h : j ∈ S) : j.Prime ∧ b.clean j := by
    refine ⟨hj.prime j h, fun p hp => Nat.not_dvd_of_pos_of_lt (hj.prime j h).pos ?_⟩
    exact (mem_Ico.mp (hj.block h)).2.trans (hlabels _ hp).1
  have hm : Moments (K:ℝ) (X^8) 500 := moments_choice k C (by omega) hc
  have hu : 8*Y^(k^8)*J*G ≤ U := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hj.max)).trans hg.len
  have hlog : X^8 ≤ 2^K := by
    unfold X; rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans ((size_log k (by omega)).trans hpoly))
  have hB : B ≤ B^20 := Nat.le_pow (by decide)
  have hkt : K^200000 ≤ 2^(k^8) := hrm.trans (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right hk0 (by decide)))
  let a : Frame := {
    X := X, K := K, U := U, Y := Y, t := k^8, Q := B^20, J := J, S := S, b := b, l := l
    kbig := hK
    kq := hrm.trans hB
    kt := hkt
    qj := hg.bg.trans_le hj.min
    jy := hgap.le.trans hg.gy
    yu := hg.yu
    ux := hg.ux
    logSize := hlog
    moments := hm
    block := hj.block
    prime := hj.prime
    supply := hj.supply
    labels := hlabels
    labelmass := hb.mass
    marker := hb.marker
    mean := hb.mean
    corr := hcorr b J G U S (by omega : 10000 ≤ K) hpoly hrm hm hb.cost hb.size hb.min hb.max
      hj.min hj.max hj.block hj' hg.xg hu }
  refine ⟨a, ?_, rfl, rfl, hb.primes⟩
  change ((2:ℕ)^l)^C = _
  rw [pow_mul]
end E821
