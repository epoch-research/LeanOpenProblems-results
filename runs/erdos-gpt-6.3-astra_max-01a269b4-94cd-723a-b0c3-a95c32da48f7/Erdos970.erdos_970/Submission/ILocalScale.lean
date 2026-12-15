import Submission.Base
import Submission.LocDef
import Submission.Col

/-!
# Scales after fixing `s` and `p`

Write `Q = log (x/(R*S))`. The logarithm of the length per first prime is
between `0.51 Q` and `0.55 Q`, allowing room for the dyadic blocks and the
change of endpoint. With `B,C` fixed, both `Q` and `log (J x)` are small
enough compared to `log R` to absorb the heights of the new centre.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Loc.LocalAux
open Real Filter

/-- Estimates for the whole window, before choosing primes in the blocks. -/
private structure Ready (K : ℕ) (A x R S P : ℝ) : Prop where
  w : Window x R S P
  hx : 0 < x
  hA : 1 ≤ A * log (log x)
  hB : 1000 * (A * log (log x)) ≤ log (x/(R*S))
  hlo : 50 * log (log R) ≤ 0.51 * log (x/(R*S))
  hhi : log (x/(R*S)) ≤ (K:ℝ) * log (log R)
  small : log (x/(R*S)) + 1 + 14 * √(log x) ≤ 0.01 * log R

/-- Choose the exponent `K` before sending `x` to infinity. In particular,
`R` eventually clears any fixed threshold `R₀` depending on this exponent. -/
private lemma ready {A B C : ℝ} {K : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hB : 1000*A ≤ B) (hK : 2*C*B ≤ (K:ℝ)) (R₀ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ R S P : ℝ, Regime B C x R S P → R₀ ≤ R ∧ Ready K A x R S P := by
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (10*R₀)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 20),
    (tendsto_sqrt_atTop.comp tendsto_log_atTop).eventually
      (eventually_ge_atTop (1000*(2*C*B + 15)))] with x hx hxR hL hsqrt
  change 20 ≤ log (log x) at hL
  change 1000*(2*C*B + 15) ≤ √(log x) at hsqrt
  rintro R S P ⟨w, hlo, hhi⟩
  have hx0 := zero_lt_one.trans hx
  have hS := zero_lt_one.trans w.hS
  have hSR : S < R := by linarith only [w.hR, hS]
  have hR := hS.trans hSR
  have hlR := log_pos (w.hS.trans hSR)
  have hlx := log_pos hx
  have hl : log x / 10 ≤ log R := w.hSlog.trans (log_le_log hS hSR.le)
  have hL0 : 0 ≤ log (log x) := by linarith only [hL]
  have ha : log (log x) ≤ A * log (log x) := le_mul_of_one_le_left hL0 hA
  have hq : 1000 * (A * log (log x)) ≤ log (x/(R*S)) := by
    linarith only [hlo, mul_le_mul_of_nonneg_right hB hL0]
  refine ⟨by linarith only [hl, hxR, log_le_sub_one_of_pos hR],
    w, hx0, by linarith only [hL, ha], hq, ?_, ?_, ?_⟩
  · have hr : log R ≤ log x := by
      rw [log_div hx0.ne' (by positivity), log_mul hR.ne' hS.ne'] at hq
      linarith only [hq, ha, hL, log_pos w.hS]
    linarith only [log_le_log hlR hr, hq, ha, hL]
  · have h := log_le_log hlx (show log x ≤ 10 * log R by linarith only [hl])
    rw [log_mul (by norm_num) hlR.ne'] at h
    have hll : log (log x) ≤ 2 * log (log R) := by
      linarith only [hL, h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
    linarith only [hhi, mul_le_mul_of_nonneg_right hK hL0,
      mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg (α := ℝ) K)]
  · -- `log u ≤ 2√u` suffices here, with plenty of room in `√(log x)`.
    have hCB : 0 ≤ C*B := mul_nonneg (by linarith only [hC]) (by linarith only [hB, hA])
    have hsmall : log (log x) ≤ 2 * √(log x) := by
      have h := log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlx)
      rw [log_sqrt hlx.le] at h
      linarith only [h]
    have hroot := mul_le_mul_of_nonneg_right hsqrt (sqrt_nonneg (log x))
    rw [mul_self_sqrt hlx.le] at hroot
    linarith only [hl, hhi, hroot, hL, hsmall, mul_le_mul_of_nonneg_left hsmall hCB]

/-- All estimates needed on the common length `R*y`, including the two
unreduced height bounds and the loss allowed in the exceptional threshold. -/
structure Scale (K : ℕ) (A x R y : ℝ) (a : ℤ) (s p : ℕ) : Prop where
  len : R*y = (x - rem a (s*p))/((s*p:ℕ):ℝ)
  shift_le : x - rem a (s*p) ≤ 1.01*x
  hy : 10 ≤ y
  hlo : (log R)^50 ≤ y
  hhi : y ≤ (log R)^K
  hzlo : 0.82 * log y ≤ log p
  hzhi : log p ≤ 0.96 * log y
  hV : J x ^ 14 * (p:ℝ) ≤ R ^ (0.01:ℝ)
  hU : (x - rem a (s*p))/s * J x ^ 14 ≤ R ^ (1.03:ℝ)
  hA : 1 ≤ A * log (log x)
  error : 200 * (A * log (log x)) ≤ log y

private lemma block_log {T : ℝ} {n : ℕ} (hT : 0 < T) (hn : n ∈ block T) :
    log T ≤ log n ∧ log n ≤ 1 + log T := by
  obtain ⟨-, h, h'⟩ := mem_pr.mp hn
  have hu := log_le_log (hT.trans h) h'
  rw [log_mul (by norm_num) hT.ne'] at hu
  exact ⟨log_le_log hT h.le, by linarith only [hu, log_two_lt_d9]⟩

/-- The change of endpoint costs at most one percent, uniformly in `a`.
The logarithmic estimates use only the block bounds and a large lower bound
on `Q`, not the residue. -/
private lemma make_scale {K : ℕ} {A x R S P : ℝ} (g : Ready K A x R S P) (a : ℤ)
    {s p : ℕ} (hs : s ∈ block S) (hp : p ∈ block P) : ∃ y : ℝ, Scale K A x R y a s p := by
  have hx := g.hx
  have hS := zero_lt_one.trans g.w.hS
  have hR1 : 1 < R := by linarith only [g.w.hS, g.w.hR]
  have hR := zero_lt_one.trans hR1
  have hlR := log_pos hR1
  have hs0 : (0:ℝ) < s := Nat.cast_pos.mpr (mem_pr.mp hs).1.pos
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr (mem_pr.mp hp).1.pos
  obtain ⟨hsl, hsu⟩ := block_log hS hs
  obtain ⟨hpl, hpu⟩ := block_log (zero_lt_one.trans g.w.hP) hp
  have hq : 1000 ≤ log (x/(R*S)) := by linarith only [g.hA, g.hB]
  have heq : log (x/(R*S)) = log x - (log R + log S) := by
    rw [log_div hx.ne' (by positivity), log_mul hR.ne' hS.ne']
  have hsp : 0 < s*p := Nat.mul_pos (mem_pr.mp hs).1.pos (mem_pr.mp hp).1.pos
  have hsp0 : (0:ℝ) < ((s*p:ℕ):ℝ) := Nat.cast_pos.mpr hsp
  have hspx : 100 * ((s*p:ℕ):ℝ) ≤ x := by
    apply (log_le_log_iff (by positivity) hx).mp
    rw [log_mul (by norm_num) hsp0.ne', Nat.cast_mul, log_mul hs0.ne' hp0.ne']
    linarith only [hq, heq, hsu, hpu, g.w.hhi, hlR,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
  let t := x - rem a (s*p)
  have hxt : x ≤ t := by
    have hrem : (rem a (s*p):ℝ) ≤ 0 := by exact_mod_cast rem_le a (s*p) hsp
    dsimp only [t]
    linarith only [hrem]
  have ht := hx.trans_le hxt
  have htx : t ≤ 1.01*x := by
    have hrem : -((s*p:ℕ):ℝ) < rem a (s*p) := by exact_mod_cast neg_lt_rem a (s*p) hsp
    dsimp only [t]
    linarith only [hspx, hrem]
  have hlt : log t ≤ 1 + log x := by
    have h := log_le_log ht htx
    rw [log_mul (by norm_num) hx.ne'] at h
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.01)]
  let y := t / ((s*p:ℕ):ℝ) / R
  have hy : 0 < y := div_pos (div_pos ht hsp0) hR
  have hlogy : log y = log t - (log s + log p) - log R := by
    dsimp only [y]
    rw [log_div (by positivity) hR.ne', log_div ht.ne' hsp0.ne', Nat.cast_mul,
      log_mul hs0.ne' hp0.ne']
  have hylo : 0.51 * log (x/(R*S)) ≤ log y := by
    linarith only [hq, heq, hlogy, log_le_log hx hxt, hsu, hpu, g.w.hhi]
  have hyhi : log y ≤ 0.55 * log (x/(R*S)) := by
    linarith only [hq, heq, hlogy, hlt, hsl, hpl, g.w.hlo]
  have hJ : 0 < J x := exp_pos _
  refine ⟨y, mul_div_cancel₀ _ hR.ne', htx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, g.hA, ?_⟩
  · apply (log_le_log_iff (by norm_num) hy).mp
    linarith only [hq, hylo, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)]
  · apply (log_le_log_iff (by positivity) hy).mp
    rw [log_pow]
    push_cast
    exact g.hlo.trans hylo
  · apply (log_le_log_iff hy (by positivity)).mp
    rw [log_pow]
    linarith only [hq, hyhi, g.hhi]
  · linarith only [hq, hyhi, hpl, g.w.hlo]
  · linarith only [hq, hylo, hpu, g.w.hhi]
  · apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) hp0.ne', log_pow, J, log_exp, log_rpow hR]
    push_cast
    linarith only [g.small, hpu, g.w.hhi, hq]
  · change t/s * J x ^ 14 ≤ R ^ (1.03:ℝ)
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_div ht.ne' hs0.ne', log_pow,
      J, log_exp, log_rpow hR]
    push_cast
    linarith only [g.small, heq, hlt, hsl, hlR]
  · linarith only [g.hB, hq, hylo]

lemma scales {A B C : ℝ} {K : ℕ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hB : 1000*A ≤ B) (hK : 2*C*B ≤ (K:ℝ)) (R₀ : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ R S P : ℝ, Regime B C x R S P → R₀ ≤ R ∧
      ∀ a : ℤ, ∀ s ∈ block S, ∀ p ∈ block P, ∃ y : ℝ, Scale K A x R y a s p := by
  filter_upwards [ready hA hC hB hK R₀] with x hx
  intro R S P hreg
  obtain ⟨hR, g⟩ := hx R S P hreg
  exact ⟨hR, fun a _ hs _ hp ↦ make_scale g a hs hp⟩

end E970.Loc.LocalAux
