import Submission.Base
import Submission.SignalDef
import Submission.HighW
import Submission.Col
import Submission.ZSignalDisc

/-!
# Extracting a signal from bad columns

The high sieve uses a different length `y = x/p` at each prime, but all the
moduli lie in a single set `valS`. Scale its weights by `2*m/y` on the
moduli prime to `p`. In the response the factor `m` cancels the reciprocal
weight, and the factor `2` compensates for discarding half the signal.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip
open Real Finset Filter

namespace SignalAux

/-- High moduli are squarefree with sufficiently many primes above `T^10`. -/
private lemma high_subset {T y : ℝ} {a c k : ℕ} (ha : 10 ≤ a) (ht : 1 ≤ T)
    (hmax : y*T^(2*a) ≤ T^c) : high T y a k ⊆ valS T c k := by
  intro m hm
  obtain ⟨hs, hsf, -, hk⟩ := mem_filter.mp hm
  obtain ⟨hm0, hmle⟩ := mem_seg.mp hs
  refine mem_filter.mpr ⟨mem_seg.mpr ⟨hm0, hmle.trans hmax⟩, hsf, hk.trans (card_le_card ?_)⟩
  intro q hq
  obtain ⟨hq, hqT⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hq, lt_of_le_of_lt (pow_le_pow_right₀ ht (show 10 ≤ 3*a+5 by omega)) hqT⟩

/-- Zero off the desired support; in particular, no condition on the
original weights at multiples of `p` is needed. -/
private def scale (y : ℝ) (s : Finset ℕ) (p : ℕ) (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ∈ s.filter (fun t ↦ ¬p ∣ t) then 2 * ((m:ℝ)/y) * v m else 0

private lemma scale_bound {T y : ℝ} {a : ℕ} {s : Finset ℕ} {v : ℕ → ℝ}
    (ht : 2 ≤ T) (hy : 0 < y) (hs : s ⊆ seg (y*T^(2*a))) (hv : ∀ m, |v m| ≤ T)
    (p m : ℕ) : |scale y s p v m| ≤ T^(2*a+2) ∧ (p ∣ m → scale y s p v m = 0) := by
  have ht0 : 0 < T := by linarith
  unfold scale
  split
  · rename_i hm
    obtain ⟨hm, hpm⟩ := mem_filter.mp hm
    refine ⟨?_, fun h ↦ (hpm h).elim⟩
    have hm' : (m:ℝ)/y ≤ T^(2*a) := (div_le_iff₀' hy).mpr (mem_seg.mp (hs hm)).2
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * ((m:ℝ)/y) by positivity)]
    calc
      _ ≤ T * T^(2*a) * T := mul_le_mul (mul_le_mul ht hm' (by positivity) ht0.le)
        (hv m) (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add, sq]; ring
  · simp [pow_nonneg ht0.le]

/-- The response with reciprocal weights undoes the factor `m`. -/
private lemma resp_scale {y : ℝ} {s S : Finset ℕ} {p : ℕ} {v : ℕ → ℝ}
    {w : ℕ → ℕ → ℝ} (hy : 0 < y) (hs : ∀ m ∈ s, 0 < m) (hsS : s ⊆ S)
    (hw : w p = scale y s p v) (x : ℝ) (u : ℤ) (b : ℕ) :
    y/2 * resp x u S w (fun m ↦ 1/m) p b =
      ∑ m ∈ s with ¬p ∣ m, v m * disc x u m p b := by
  have hsub : s.filter (fun m ↦ ¬p ∣ m) ⊆ S := (filter_subset _ _).trans hsS
  rw [resp, mul_sum, ← sum_subset hsub]
  · refine sum_congr rfl fun m hm ↦ ?_
    have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (hs m (mem_filter.mp hm).1)
    rw [hw, scale, if_pos hm]
    field_simp
  · intro m _ hm
    rw [hw, scale, if_neg hm]
    simp

end SignalAux

open SignalAux

/-- A single family of tests works for all bad translations on the block. -/
theorem signal : Signal := by
  intro a k ha
  filter_upwards [high_weights a k (by omega), eventually_ge_atTop (2*a+3)] with b hb hb' c hc
  filter_upwards [hb c hc, eventually_ge_atTop (4:ℝ)] with T hhigh ht P x hP htb hxp hxc hsqrt
  have ht1 : 1 ≤ T := by linarith only [ht]
  have hP0 := zero_lt_one.trans hP
  have hx : 0 ≤ x := le_trans (by positivity) hxp
  have large (p : ℕ) (hp : p ∈ block P) : T^(2*a+3) ≤ p :=
    (pow_le_pow_right₀ ht1 hb').trans (htb.trans (mem_pr.mp hp).2.1.le)
  -- All the progression lengths are admissible: `p ≤ 2P` and `2P² ≤ x`.
  have lengths (p : ℕ) (hp : p ∈ block P) : T^b ≤ x/p ∧ x/p ≤ T^c := by
    obtain ⟨hprime, hlow, hupp⟩ := mem_pr.mp hp
    have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hprime.pos
    refine ⟨htb.trans ((le_div_iff₀ hp0).mpr ?_), (div_le_self hx (hP.trans hlow).le).trans hxc⟩
    calc
      _ ≤ P * (2*P) := mul_le_mul_of_nonneg_left hupp hP0.le
      _ = 2*P^2 := by ring
      _ ≤ _ := hxp
  -- Choose by length, before the translation `u` is specified.
  choose! v hv htest using hhigh
  let w := fun p : ℕ ↦ scale (x/p) (high T (x/p) a k) p (v (x/p))
  refine ⟨w, ?_, ?_⟩
  · intro p hp m _
    obtain ⟨hl, hu⟩ := lengths p hp
    have hy : 0 < x/p := zero_lt_one.trans_le ((one_le_pow₀ ht1).trans hl)
    have hs : high T (x/p) a k ⊆ seg (x/p*T^(2*a)) := filter_subset _ _
    exact scale_bound (by linarith only [ht]) hy hs (hv _ hl hu) p m
  intro u p hp hbad
  let y := x/p
  have hp' := (mem_pr.mp hp).1
  obtain ⟨hyl, hyu⟩ := lengths p hp
  have hy : 0 < y := zero_lt_one.trans_le ((one_le_pow₀ ht1).trans hyl)
  have hmax : y*T^(2*a) ≤ T^c := by
    have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp'.pos
    have hpow : T^(2*a) ≤ p :=
      (pow_le_pow_right₀ ht1 (show 2*a ≤ 2*a+3 by omega)).trans (large p hp)
    calc
      _ ≤ y * p := mul_le_mul_of_nonneg_left hpow hy.le
      _ = x := div_mul_cancel₀ x hp0.ne'
      _ ≤ _ := hxc
  have hs : high T y a k ⊆ seg (y*T^(2*a)) := filter_subset _ _
  have hbig := htest y hyl hyu x u p hp' rfl (hsqrt p hp) hbad
  have hcomp := SignalAux.compare ht hy hp' (show y = x/p from rfl) (large p hp) hs
    (hv y hyl hyu) u
  have hresp := resp_scale (w := w) (p := p) (v := v y) hy
    (fun m hm ↦ (mem_seg.mp (hs hm)).1) (high_subset ha ht1 hmax) rfl x u (u % (p:ℤ)).toNat
  -- The original gain `y/T` covers the error `y/(2*T)` and leaves the
  -- same amount for the normalized response.
  have hgap := hbig.trans_le hcomp
  rw [← hresp, show y/T = y/(2*T) + y/(2*T) by ring] at hgap
  refine le_of_mul_le_mul_left ?_ (show 0 < y/2 by positivity)
  rw [← mul_div_assoc, mul_one, div_div]
  exact (lt_of_add_lt_add_right hgap).le

end E970.Zip
