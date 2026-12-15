import Submission.BoseSharperChebyshev

/-!
# Correlated liminf/limsup estimates

This uses the two zero windows and three one windows on several common scales.
It yields an explicit unconditional fixed-width prime-interval theorem and
Bose lower bound, not the missing all-width gap condition.
-/

open Filter Finset Real Topology Asymptotics
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux
open BoseRefinedChebyshev PsiRefinements BoseCoupledBounds BoseSharperChebyshev

namespace BoseCorrelatedBounds

lemma tendsto_div_const {d : ℝ} (hd : 0 < d) :
    Tendsto (fun x : ℝ => x / d) atTop atTop := by
  simpa [div_eq_mul_inv, mul_comm] using
    (tendsto_id.const_mul_atTop (inv_pos.mpr hd))

lemma eventually_lower_div (d : ℝ) (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (L - η) * (x / d) ≤ ψ (x / d) :=
  (tendsto_div_const hd).eventually (eventually_psi_lower η hη)

lemma eventually_upper_div (d : ℝ) (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ψ (x / d) ≤ (H + η) * (x / d) :=
  (tendsto_div_const hd).eventually (eventually_psi_upper η hη)

lemma eventually_U_lower_div (d : ℝ) (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (a - η) * (x / d) ≤ U (x / d) :=
  (tendsto_div_const hd).eventually (eventually_U_lower η hη)

lemma eventually_U_upper_div (d : ℝ) (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, U (x / d) ≤ (a + η) * (x / d) :=
  (tendsto_div_const hd).eventually (eventually_U_upper η hη)

/-- The complement windows at `x` and `x/6`, with the shared value canceled. -/
theorem L_relation : (7/6 : ℝ)*a - (6/29 : ℝ)*H + (11/144 : ℝ)*L ≤ L := by
  apply le_of_forall_pos_sub_le
  intro η hη
  let δ := η / 10
  have hδ : 0 < δ := by dsimp [δ]; linarith
  apply le_liminf_of_le ratio_cobounded_below
  filter_upwards [eventually_U_lower δ hδ,
    eventually_U_lower_div 6 (by norm_num) δ hδ,
    eventually_lower_div 24 (by norm_num) δ hδ,
    eventually_lower_div 36 (by norm_num) δ hδ,
    eventually_lower_div 144 (by norm_num) δ hδ,
    eventually_upper_div 7 (by norm_num) δ hδ,
    eventually_upper_div 29 (by norm_num) δ hδ,
    eventually_upper_div 42 (by norm_num) δ hδ,
    eventually_upper_div 174 (by norm_num) δ hδ,
    eventually_ge_atTop (1 : ℝ)]
    with x hU1 hU6 hlo24 hlo36 hlo144 hup7 hup29 hup42 hup174 hx
  have hxpos : 0 < x := by linarith
  have hδx : 0 ≤ δ * x := mul_nonneg hδ.le hxpos.le
  have h1 := psi_two_increments_le_psi_sub_U x hxpos
  have h6 := psi_two_increments_le_psi_sub_U (x / 6) (by positivity)
  norm_num [div_div] at h6
  apply (le_div_iff₀ hxpos).2
  dsimp [δ] at *
  nlinarith

/-- Three one-window estimates, applied at the correlated scales `x`, `x/6`,
`x/10`, and the monotonicity of `ψ` produce the matching upper relation. -/
theorem H_relation : H ≤ (19/15 : ℝ)*a + (16/225 : ℝ)*H - (2/11 : ℝ)*L := by
  apply le_of_forall_pos_le_add
  intro η hη
  let δ := η / 10
  have hδ : 0 < δ := by dsimp [δ]; linarith
  apply limsup_le_of_le ratio_cobounded_above
  filter_upwards [eventually_U_upper δ hδ,
    eventually_U_upper_div 6 (by norm_num) δ hδ,
    eventually_U_upper_div 10 (by norm_num) δ hδ,
    eventually_lower_div 7 (by norm_num) δ hδ,
    eventually_lower_div 42 (by norm_num) δ hδ,
    eventually_lower_div 66 (by norm_num) δ hδ,
    eventually_upper_div 36 (by norm_num) δ hδ,
    eventually_upper_div 60 (by norm_num) δ hδ,
    eventually_upper_div 100 (by norm_num) δ hδ,
    eventually_ge_atTop (1 : ℝ)]
    with x hU1 hU6 hU10 hlo7 hlo42 hlo66 hup36 hup60 hup100 hx
  have hxpos : 0 < x := by linarith
  have hδx : 0 ≤ δ * x := mul_nonneg hδ.le hxpos.le
  have h1 := psi_three_increments_le_U x hxpos
  have h6 := psi_three_increments_le_U (x / 6) (by positivity)
  have h10 := psi_three_increments_le_U (x / 10) (by positivity)
  norm_num [div_div] at h6 h10
  have hmono1 : ψ (x / 12) ≤ ψ (x / 11) := Chebyshev.psi_mono (by linarith)
  have hmono2 : ψ (x / 72) ≤ ψ (x / 70) := Chebyshev.psi_mono (by linarith)
  have hmono3 : ψ (x / 120) ≤ ψ (x / 110) := Chebyshev.psi_mono (by linarith)
  apply (div_le_iff₀ hxpos).2
  dsimp [δ] at *
  nlinarith

/-- Eliminate the transform's main-term coefficient `a`. -/
theorem coupled_ratio : (2830696/3299765 : ℝ) * H ≤ L := by
  have hL := L_relation
  have hH := H_relation
  linarith

/-- The further improved fixed-ratio prime interval, still strictly weaker than an
all-width prime-gap theorem. -/
theorem eventually_prime_near (c : ℝ) (hc : 0 < c) (hc0 : c < 2830696/3299765) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ c*x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have hc1 : c < 1 := by linarith
  have hgap : 0 < L - H * c := by
    have h := mul_lt_mul_of_pos_left hc0 H_pos
    have hcoup := coupled_ratio
    nlinarith
  let η := (L - H*c) / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hcoeff : (H + η) * c < L - η := by
    have hfac : 0 < (L - H*c) * (3 - c) / 4 := by
      apply div_pos (mul_pos hgap (by linarith)) (by norm_num)
    have hid : (L - η) - ((H + η) * c) = (L - H*c) * (3 - c) / 4 := by
      dsimp [η]
      ring
    linarith
  have hcx : Tendsto (fun x : ℝ => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hlo := eventually_theta_lower η hη
  have hup := hcx.eventually (eventually_psi_upper η hη)
  filter_upwards [hlo, hup, eventually_ge_atTop (1 : ℝ)] with x hlo hup hx
  have hxpos : 0 < x := by linarith
  have hcx_le : c*x ≤ x := by nlinarith
  have hcst := mul_lt_mul_of_pos_right hcoeff hxpos
  have htheta : θ (c*x) < θ x := by
    have := Chebyshev.theta_le_psi (c*x)
    nlinarith
  by_contra h
  have hno : ∀ p : ℕ, p.Prime → c*x < (p : ℝ) → (p : ℝ) ≤ x → False := by
    intro p hp hlow hhigh
    exact h ⟨p, hp, hlow, hhigh⟩
  have heq := BosePrimeGap.theta_eq_of_no_prime hcx_le hno
  linarith

/-- The same fixed-width conclusion, expressed for prime powers as required by
Bose--Chowla. The cutoff remains bounded away from one. -/
theorem eventually_prime_power_near (c : ℝ) (hc : 0 < c)
    (hc0 : c < 2830696/3299765) :
    ∀ᶠ x : ℝ in atTop,
      ∃ q : ℕ, IsPrimePow q ∧ c*x < (q : ℝ) ∧ (q : ℝ) ≤ x := by
  filter_upwards [eventually_prime_near c hc hc0] with x hx
  obtain ⟨p, hp, hlo, hhi⟩ := hx
  exact ⟨p, hp.isPrimePow, hlo, hhi⟩

/-- The elementary estimates settle the `ψ` increment condition only below
this cutoff, not for every `c < 1`. -/
theorem eventually_psi_increment (c : ℝ) (hc : 0 < c)
    (hc0 : c < 2830696/3299765) :
    ∀ᶠ x : ℝ in atTop, ψ (c*x) < ψ x := by
  have hc1 : c < 1 := by linarith
  filter_upwards [eventually_prime_power_near c hc hc0,
    eventually_ge_atTop (1 : ℝ)] with x hx hxpos
  have hcx0 : 0 ≤ c*x := mul_nonneg hc.le (by linarith)
  have hcxle : c*x ≤ x := by nlinarith
  exact (PsiIntervals.psi_lt_iff_exists_prime_power hcx0 hcxle).2 hx

/-- The as-yet-unproved strict-increment input can be restricted to factors
from the fixed cutoff up to, but not including, one. -/
def HighPsiIncrements : Prop :=
  ∀ c : ℝ, (2830696/3299765 : ℝ) ≤ c → c < 1 →
    ∀ᶠ x : ℝ in atTop, ψ (c*x) < ψ x

/-- Because all smaller factors are covered unconditionally, the remaining
high-factor input is exactly the full relative-prime-power-gap condition. -/
theorem high_psi_increments_iff_prime_power_gaps :
    HighPsiIncrements ↔ PrimePowerGap.RelativePrimePowerGaps := by
  rw [PsiIntervals.relative_prime_power_gaps_iff_psi_increments]
  constructor
  · intro h c hc hc1
    by_cases hca : c < (2830696/3299765 : ℝ)
    · exact eventually_psi_increment c hc hca
    · exact h c (le_of_not_gt hca) hc1
  · intro h c hc hc1
    have hcpos : 0 < c := by
      have hcut : (0 : ℝ) < 2830696/3299765 := by norm_num
      linarith
    exact h c hcpos hc1

/-- The desired triple bound follows from the explicit remaining high-factor
input; this theorem does not establish that input. -/
theorem triple_liminf_ge_one_of_high_psi_increments (h : HighPsiIncrements) :
    (1 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop :=
  PrimePowerGap.triple_liminf_ge_one_of_prime_power_gaps
    (high_psi_increments_iff_prime_power_gaps.mp h)

/-- Every positive factor below `2830696/3299765` is an eventual Bose ratio bound. -/
theorem eventually_ratio_gt {r : ℕ} (hr : 2 ≤ r) (c : ℝ)
    (hc : 0 < c) (hc0 : c < 2830696/3299765) :
    ∀ᶠ N : ℕ in atTop, c < (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N := by
  have hr0 : r ≠ 0 := by omega
  have hroot := BoseAsymptotic.scale_tendsto r (by omega)
  filter_upwards [hroot.eventually (eventually_prime_near c hc hc0),
    eventually_ge_atTop 1] with N hN hNpos
  obtain ⟨p, hp, hlo, hup⟩ := hN
  have hp_powR : (p : ℝ)^r ≤ (N : ℝ) := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ (p : ℝ) by positivity) hup r
    simpa only [BoseAsymptotic.scale_pow r N hr0] using h
  have hp_pow : p^r ≤ N := by exact_mod_cast hp_powR
  have hp_sub : p^r - 1 ≤ N := by omega
  have hp_f : p ≤ Erdos241.f N r := BoseBound.bose_chowla_le_of_pow_le hp.isPrimePow hr hp_sub
  apply (lt_div_iff₀ (BoseAsymptotic.scale_pos (r := r) (by omega))).2
  exact hlo.trans_le (by exact_mod_cast hp_f)

/-- Unconditional liminf bound for every fixed `r ≥ 2`. -/
theorem liminf_ratio_ge_2830696_div_3299765 {r : ℕ} (hr : 2 ≤ r) :
    (2830696 / 3299765 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop := by
  let L₀ := Filter.liminf
    (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop
  have hhalf : (1/2 : ℝ) ≤ L₀ := BoseCounting.liminf_ratio_ge_half hr
  have hupper := BoseCounting.eventually_ratio_bounded (r := r) (by omega)
  have hco : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) :=
    IsCoboundedUnder.of_frequently_le hupper.frequently
  by_contra h
  have hL : L₀ < 2830696/3299765 := lt_of_not_ge h
  let c := (L₀ + 2830696/3299765) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc0 : c < 2830696/3299765 := by dsimp [c]; linarith
  have he := (eventually_ratio_gt hr c hc hc0).mono fun _ h => h.le
  have hb : c ≤ L₀ := le_liminf_of_le hco he
  dsimp [c] at hb
  linarith

/-- The preceding unconditional bound for the requested triple ratio. -/
theorem triple_liminf_ge_2830696_div_3299765 :
    (2830696 / 3299765 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop := by
  simpa only [BoseAsymptotic.scale, Nat.cast_ofNat] using
    (liminf_ratio_ge_2830696_div_3299765 (r := 3) (by decide))



/-- In particular, `(6*x/7,x]` contains a prime for every sufficiently
large `x`. The factor `6/7` is strictly below the proved cutoff. -/
theorem eventually_prime_in_six_sevenths :
    ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ (6/7 : ℝ)*x < (p : ℝ) ∧ (p : ℝ) ≤ x :=
  eventually_prime_near (6/7) (by norm_num) (by norm_num)

/-- A simpler exact corollary of the preceding rational bound. -/
theorem triple_liminf_ge_six_sevenths :
    (6 / 7 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop := by
  have h := triple_liminf_ge_2830696_div_3299765
  have hrat : (6 / 7 : ℝ) ≤ 2830696 / 3299765 := by norm_num
  exact hrat.trans h

#print axioms eventually_prime_near
#print axioms eventually_prime_power_near
#print axioms eventually_psi_increment
#print axioms high_psi_increments_iff_prime_power_gaps
#print axioms triple_liminf_ge_one_of_high_psi_increments
#print axioms eventually_prime_in_six_sevenths
#print axioms eventually_ratio_gt
#print axioms liminf_ratio_ge_2830696_div_3299765
#print axioms triple_liminf_ge_2830696_div_3299765
#print axioms triple_liminf_ge_six_sevenths

#print axioms L_relation
#print axioms H_relation
#print axioms coupled_ratio

end BoseCorrelatedBounds
