import Submission.OrderFrame
import Submission.OrderTrim
import Submission.OrderDecode
import Submission.OrderRound
import Submission.OrderDesign
import Submission.CapTemplate

/-!
# The gap at the midpoint between squared powers of two

A finite estimate for the number of ordered Fano quadrangles in a linear,
`N`-free graph is the only external counting input.  Trimming and averaging
produce a table passing the decoder's threshold, so its order is close to a
power of two.  At the scale `n ∼ 2 * 4^k` this power would lie strictly
between `2^k` and `2^(k+1)`.
-/

namespace Cap713.OrderScale

open Filter
open scoped Topology

/-- Leave room both for the combinatorial error and for the factor `(1 + δ)^6`
when comparing the table's normalization `n * w^6` with `n^4`. -/
private noncomputable def slack : ℝ := 1 / 10 ^ 20

/-- Write `n = q^2`. Once `δ*q ≥ 1`, even the terms of order `q^7` in the
error are at most `δ*q^8`, while the missing-pair term already carries `δ`. -/
private lemma count_error {q w m δ : ℝ} (hq : 1 ≤ q) (hlarge : 1 ≤ δ * q)
    (hw : 0 ≤ w) (hcap : w ≤ 2*q) (hmiss : m ≤ δ*(q^2)^2)
    (hδ : 0 ≤ δ) :
    (q^2)^3 + (q^2)^2*w^3 + (m + q^2*w)*((q^2)^2 + w^4) ≤ 60*δ*q^8 := by
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  have h₆₇ : q^6 ≤ q^7 := pow_le_pow_right₀ hq (by decide)
  have h₇₈ : q^7 ≤ δ*q^8 := by
    linarith only [mul_le_mul_of_nonneg_right hlarge (pow_nonneg hq₀ 7)]
  calc
    _ ≤ (q^2)^3 + (q^2)^2*(2*q)^3 + (δ*(q^2)^2 + q^2*(2*q))*((q^2)^2 + (2*q)^4) := by
      gcongr
    _ = q^6 + 42*q^7 + 17*δ*q^8 := by ring
    _ ≤ _ := by linarith only [h₆₇, h₇₈]

/-- After averaging over frames the main term is `n*w^3*u`, where `u` is the
number of passing tests. Keep the loss from replacing `sqrt n` by `w` separate
from the loss in the count. -/
private lemma tests_of_count {x q w u m c δ : ℝ} (hx : q^2 = x)
    (hq : 1 ≤ q) (hlarge : 1 ≤ δ*q) (hw : 0 < w) (hcap : w ≤ (1+δ)*q)
    (hmiss : m ≤ δ*x^2) (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hδs : δ ≤ slack) (hcs : c*δ ≤ slack)
    (hcount : x^4 ≤ x*w^3*u + c*(x^3 + x^2*w^3 + (m + x*w)*(x^2 + w^4))) :
    ((10 : ℝ)^16 - 1)*w^3 ≤ 10^16*u := by
  subst x
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hws : w ≤ (1+slack)*q := hcap.trans (by gcongr)
  have hw₂ : w ≤ 2*q := hws.trans (mul_le_mul_of_nonneg_right (by norm_num [slack]) hq₀.le)
  have he := count_error hq hlarge hw.le hw₂ hmiss hδ
  have hlo : (1-60*slack)*q^8 ≤ q^2*w^3*u := by
    linarith only [hcount, mul_le_mul_of_nonneg_left he hc,
      mul_le_mul_of_nonneg_right hcs (pow_nonneg hq₀.le 8)]
  have hhi : q^2*w^6 ≤ (1+slack)^6*q^8 := calc
    _ ≤ q^2*((1+slack)*q)^6 := by gcongr
    _ = _ := by ring
  have hnum : ((10 : ℝ)^16 - 1)*(1+slack)^6 ≤ 10^16*(1-60*slack) := by norm_num [slack]
  apply le_of_mul_le_mul_left _ (show 0 < q^2*w^3 by positivity)
  linarith only [mul_le_mul_of_nonneg_left hhi (by norm_num : 0 ≤ (10 : ℝ)^16 - 1),
    mul_le_mul_of_nonneg_right hnum (pow_nonneg hq₀.le 8), hlo]

/-- A `2%` approximation to `w` by a power of two is impossible in this
whole fixed neighborhood of the midpoint. No limit assertion on `k` is needed. -/
private lemma midpoint_gap {x q w : ℝ} {k j : ℕ} (hsq : q^2 = x) (hq : 0 ≤ q)
    (hmid₁ : 3/4 < x / (2*(4 : ℝ)^k)) (hmid₂ : x / (2*(4 : ℝ)^k) < 5/4)
    (hw₁ : q ≤ w) (hw₂ : w ≤ (11/10)*q)
    (hp₁ : 98*w ≤ 100*(2 : ℝ)^j) (hp₂ : 100*(2 : ℝ)^j ≤ 102*w) : False := by
  let p := (2 : ℝ)^k
  have hp : 0 < p := by dsimp only [p]; positivity
  have hd : 0 < 2*(4 : ℝ)^k := by positivity
  have h₄ : (4 : ℝ)^k = p^2 := by norm_num [p, sq, ← mul_pow]
  have hlo := (lt_div_iff₀ hd).mp hmid₁
  have hhi := (div_lt_iff₀ hd).mp hmid₂
  rw [← hsq, h₄] at hlo hhi
  have hql : (11/10)*p < q := by
    apply lt_of_pow_lt_pow_left₀ 2 hq
    linarith only [hlo, sq_nonneg p]
  have hqu : q < (5/3)*p := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [hhi, sq_nonneg p]
  by_cases hj : j ≤ k
  · have h : (2 : ℝ)^j ≤ p := pow_le_pow_right₀ (by norm_num) hj
    linarith only [hql, hw₁, hp₁, h, hp.le]
  · have h : (2 : ℝ)^(k+1) ≤ (2 : ℝ)^j := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at h
    change p * 2 ≤ (2 : ℝ)^j at h
    linarith only [hqu, hw₂, hp₂, h, hp.le]

open scoped Classical in
/-- A near-extremal family of ordinary linear `N`-free graphs cannot have
sizes asymptotic to `2 * 4^k`. The sole finite counting input is `count`,
with any uniform constant `C` (including `C = 0`). -/
theorem not_midpoint_of_count (C : ℕ)
    (count : ∀ (m w : ℕ) (Y : SimpleGraph (Fin m)), OrderFrame.Linear Y → N.Free Y →
      (∀ v, Y.degree v ≤ w) →
      m^4 ≤ (OrderFrame.fanoQuadrangles Y).card +
        C*(m^3 + m^2*w^3 + ((OrderDesign.missing Y).card + m*w)*(m^2 + w^4)))
    (n k : ℕ → ℕ) (X : (i : ℕ) → SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop)
    (hnmid : Tendsto (fun i ↦ (n i : ℝ) / (2 * (4 : ℝ)^(k i))) atTop (𝓝 1))
    (hlin : ∀ i, OrderFrame.Linear (X i)) (hfree : ∀ i, N.Free (X i))
    (hdens : Tendsto (fun i ↦ (2 : ℝ) * (X i).edgeFinset.card / (n i : ℝ)^(3/2 : ℝ))
      atTop (𝓝 1)) : False := by
  let δ : ℝ := slack / ((C : ℝ) + 1)
  have hs : 0 < slack := by norm_num [slack]
  have hc : 0 < (C : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hs hc
  have hδs : δ ≤ slack := div_le_self hs.le (by linarith only [Nat.cast_nonneg (α := ℝ) C])
  have hbal : ((C : ℝ) + 1)*δ = slack := by dsimp only [δ]; field_simp [hc.ne']
  have hcs : (C : ℝ)*δ ≤ slack := by linarith only [hbal, hδ.le]
  have htrim := OrderTrim.eventually_exists_trim n X hn
    (fun i _ _ _ _ ha hb hc hd hne ↦ hlin i ha hb hc hd hne) hdens δ hδ
  have hq : Tendsto (fun i ↦ Real.sqrt (n i)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hscale : ∀ᶠ i in atTop, 1 ≤ Real.sqrt (n i) ∧ 1 ≤ δ * Real.sqrt (n i) :=
    (hq.eventually_ge_atTop 1).and ((hq.const_mul_atTop hδ).eventually_ge_atTop 1)
  have hmid := ((tendsto_order.mp hnmid).1 (3/4) (by norm_num)).and
    ((tendsto_order.mp hnmid).2 (5/4) (by norm_num))
  obtain ⟨i, ⟨Y, hsub, w, hw, hw₁, hw₂, hd, hm⟩, ⟨hq₁, hlarge⟩, hl, hu⟩ :=
    (htrim.and (hscale.and hmid)).exists
  have hYlin : OrderFrame.Linear Y := by
    intro a b l m ha hb hc hd hne
    exact hlin i (hsub ha) (hsub hb) (hsub hc) (hsub hd) hne
  have hYfree : N.Free Y := fun h ↦ hfree i (h.trans_le hsub)
  have hcount := count (n i) w Y hYlin hYfree hd
  obtain ⟨T, hT⟩ := OrderFrame.exists_table Y hYlin hd (le_refl _)
  have htotal := hcount.trans (Nat.add_le_add_right hT _)
  have hsq : (Real.sqrt (n i))^2 = (n i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hmiss : ((OrderDesign.missing Y).card : ℝ) ≤ δ * (n i : ℝ)^2 := by
    convert! hm using 3
    ext p
    simp [OrderDesign.missing, OrderDesign.Joins]
  have htest := tests_of_count (u := (T.tests : ℝ)) hsq hq₁ hlarge
    (Nat.cast_pos.mpr hw) hw₂ hmiss (Nat.cast_nonneg C) hδ.le hδs hcs (by exact_mod_cast htotal)
  obtain ⟨D⟩ := roundData_of_table hw T (by norm_num at htest ⊢; exact_mod_cast htest)
  obtain ⟨j, hj₁, hj₂⟩ := order_of_roundData hw D
  have hwloose : (w : ℝ) ≤ (11/10)*Real.sqrt (n i) := by
    apply hw₂.trans (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _))
    linarith only [hδs, show slack ≤ 1/10 by norm_num [slack]]
  exact midpoint_gap (j := j) hsq (Real.sqrt_nonneg _) hl hu hw₁ hwloose
    (by exact_mod_cast hj₁) (by exact_mod_cast hj₂)

end Cap713.OrderScale
