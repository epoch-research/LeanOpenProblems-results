import Submission.BoseNinetyExactLimits

/-!
# Improved unconditional prime intervals and Bose lower bounds

The exact cutoff is 56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 > 9/10. The conditional
all-relative-width prime-power-gap statement remains a separate hypothesis.
-/

open Filter Finset Real Topology Asymptotics
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux
open BoseRefinedChebyshev PsiRefinements BoseCoupledBounds BoseSharperChebyshev
open BoseNinetyExactLimits

namespace BoseNinetyLowerBound

/-- A further improved fixed-ratio prime interval, still strictly weaker than an
all-width prime-gap theorem. -/
theorem eventually_prime_near (c : ℝ) (hc : 0 < c) (hc0 : c < 56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ c*x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have hc1 : c < 1 := by linarith
  have hgap : 0 < L - H * c := by
    have h := mul_lt_mul_of_pos_left hc0 H_pos
    have hcoup := BoseNinetyExactLimits.coupled_ratio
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
    (hc0 : c < 56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400) :
    ∀ᶠ x : ℝ in atTop,
      ∃ q : ℕ, IsPrimePow q ∧ c*x < (q : ℝ) ∧ (q : ℝ) ≤ x := by
  filter_upwards [eventually_prime_near c hc hc0] with x hx
  obtain ⟨p, hp, hlo, hhi⟩ := hx
  exact ⟨p, hp.isPrimePow, hlo, hhi⟩

/-- The elementary estimates settle the `ψ` increment condition only below
this cutoff, not for every `c < 1`. -/
theorem eventually_psi_increment (c : ℝ) (hc : 0 < c)
    (hc0 : c < 56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400) :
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
  ∀ c : ℝ, (56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 : ℝ) ≤ c → c < 1 →
    ∀ᶠ x : ℝ in atTop, ψ (c*x) < ψ x

/-- Because all smaller factors are covered unconditionally, the remaining
high-factor input is exactly the full relative-prime-power-gap condition. -/
theorem high_psi_increments_iff_prime_power_gaps :
    HighPsiIncrements ↔ PrimePowerGap.RelativePrimePowerGaps := by
  rw [PsiIntervals.relative_prime_power_gaps_iff_psi_increments]
  constructor
  · intro h c hc hc1
    by_cases hca : c < (56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 : ℝ)
    · exact eventually_psi_increment c hc hca
    · exact h c (le_of_not_gt hca) hc1
  · intro h c hc hc1
    have hcpos : 0 < c := by
      have hcut : (0 : ℝ) < 56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 := by norm_num
      linarith
    exact h c hcpos hc1

/-- The desired triple bound follows from the explicit remaining high-factor
input; this theorem does not establish that input. -/
theorem triple_liminf_ge_one_of_high_psi_increments (h : HighPsiIncrements) :
    (1 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop :=
  PrimePowerGap.triple_liminf_ge_one_of_prime_power_gaps
    (high_psi_increments_iff_prime_power_gaps.mp h)

/-- Every positive factor below `56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400` is an eventual Bose ratio bound. -/
theorem eventually_ratio_gt {r : ℕ} (hr : 2 ≤ r) (c : ℝ)
    (hc : 0 < c) (hc0 : c < 56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400) :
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
theorem liminf_ratio_ge_exact {r : ℕ} (hr : 2 ≤ r) :
    (56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop := by
  let L₀ := Filter.liminf
    (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop
  have hhalf : (1/2 : ℝ) ≤ L₀ := BoseCounting.liminf_ratio_ge_half hr
  have hupper := BoseCounting.eventually_ratio_bounded (r := r) (by omega)
  have hco : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) :=
    IsCoboundedUnder.of_frequently_le hupper.frequently
  by_contra h
  have hL : L₀ < 56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 := lt_of_not_ge h
  let c := (L₀ + 56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc0 : c < 56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 := by dsimp [c]; linarith
  have he := (eventually_ratio_gt hr c hc hc0).mono fun _ h => h.le
  have hb : c ≤ L₀ := le_liminf_of_le hco he
  dsimp [c] at hb
  linarith

/-- The preceding unconditional bound for the requested triple ratio. -/
theorem triple_liminf_ge_exact :
    (56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop := by
  simpa only [BoseAsymptotic.scale, Nat.cast_ofNat] using
    (liminf_ratio_ge_exact (r := 3) (by decide))



/-- A particularly simple new prime-interval consequence. -/
theorem eventually_prime_in_nine_tenths :
    ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ (9/10 : ℝ)*x < (p : ℝ) ∧ (p : ℝ) ≤ x :=
  eventually_prime_near (9/10) (by norm_num) (by norm_num)

/-- Simple exact corollary in the triple normalization. -/
theorem triple_liminf_ge_nine_tenths :
    (9/10 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop := by
  have h := triple_liminf_ge_exact
  have hrat : (9/10 : ℝ) ≤ 56961428647560844239103195568015485482760228134041070257047526620619913/63239775659919900170548447189041160772478106313326364135484410498133400 := by norm_num
  exact hrat.trans h

#print axioms eventually_prime_near
#print axioms eventually_prime_power_near
#print axioms eventually_psi_increment
#print axioms high_psi_increments_iff_prime_power_gaps
#print axioms triple_liminf_ge_one_of_high_psi_increments
#print axioms eventually_ratio_gt
#print axioms liminf_ratio_ge_exact
#print axioms triple_liminf_ge_exact
#print axioms eventually_prime_in_nine_tenths
#print axioms triple_liminf_ge_nine_tenths

end BoseNinetyLowerBound
