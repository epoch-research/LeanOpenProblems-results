import Submission.PsiRefinements

/-!
# Coupled liminf/limsup Chebyshev estimates

The two disjoint weight-one windows and the zero window `[24,29)` give two
linear relations between `L = liminf ψ(x)/x` and `H = limsup ψ(x)/x`. Their
consequence `17024 H ≤ 19865 L` yields a fixed-width prime interval theorem
and a corresponding Bose--Chowla liminf bound, unconditionally.

No part of this argument proves that `L = H` or that primes occur in all fixed
relative intervals.
-/

open Filter Finset Real Topology Asymptotics
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux
open BoseRefinedChebyshev PsiRefinements

namespace BoseCoupledBounds

noncomputable def psiRatio (x : ℝ) : ℝ := ψ x / x
noncomputable def L : ℝ := Filter.liminf psiRatio atTop
noncomputable def H : ℝ := Filter.limsup psiRatio atTop

lemma ratio_eventually_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ psiRatio x := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact div_nonneg (Chebyshev.psi_nonneg x) (by linarith)

lemma ratio_eventually_upper :
    ∀ᶠ x : ℝ in atTop, psiRatio x ≤ (90/77 : ℝ) * a + 1 := by
  filter_upwards [BoseLimitBootstrap.psi_upper_fixed_point 1 (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with x hx hpos
  exact (div_le_iff₀ (show (0 : ℝ) < x by linarith)).2 hx

lemma ratio_bounded_above : IsBoundedUnder (· ≤ ·) atTop psiRatio :=
  isBoundedUnder_of_eventually_le ratio_eventually_upper

lemma ratio_bounded_below : IsBoundedUnder (· ≥ ·) atTop psiRatio :=
  isBoundedUnder_of_eventually_ge ratio_eventually_nonneg

lemma ratio_cobounded_above : IsCoboundedUnder (· ≤ ·) atTop psiRatio :=
  IsCoboundedUnder.of_frequently_ge ratio_eventually_nonneg.frequently

lemma ratio_cobounded_below : IsCoboundedUnder (· ≥ ·) atTop psiRatio :=
  IsCoboundedUnder.of_frequently_le ratio_eventually_upper.frequently

/-- The actual real liminf and limsup are finite and ordered. -/
theorem L_le_H : L ≤ H := liminf_le_limsup ratio_bounded_above ratio_bounded_below

/-- Eventually, `ψ` is above its liminf coefficient up to any positive error. -/
theorem eventually_psi_lower (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (L - η) * x ≤ ψ x := by
  have he : ∀ᶠ x : ℝ in atTop, L - η < psiRatio x :=
    eventually_lt_of_lt_liminf (show L - η < L by linarith) ratio_bounded_below
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with x hx hpos
  exact (le_div_iff₀ (show (0 : ℝ) < x by linarith)).1 hx.le

/-- Eventually, `ψ` is below its limsup coefficient up to any positive error. -/
theorem eventually_psi_upper (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ψ x ≤ (H + η) * x := by
  have he : ∀ᶠ x : ℝ in atTop, psiRatio x < H + η :=
    eventually_lt_of_limsup_lt (show H < H + η by linarith) ratio_bounded_above
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with x hx hpos
  exact (div_le_iff₀ (show (0 : ℝ) < x by linarith)).1 hx.le

/-- The basic Chebyshev lower coefficient survives in the liminf. -/
theorem a_le_L : a ≤ L := by
  apply le_of_forall_pos_sub_le
  intro η hη
  apply le_liminf_of_le ratio_cobounded_below
  filter_upwards [BoseChebyshev.eventually_theta_lower η hη,
    eventually_ge_atTop (1 : ℝ)] with x hx hpos
  have h := hx.trans (Chebyshev.theta_le_psi x)
  exact (le_div_iff₀ (show (0 : ℝ) < x by linarith)).2 h

theorem H_pos : 0 < H := lt_of_lt_of_le BoseChebyshev.a_pos (a_le_L.trans L_le_H)

/-- Remove higher prime powers from the liminf bound for `ψ`. -/
theorem eventually_theta_lower (η : ℝ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, (L - η) * x ≤ θ x := by
  let δ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdiff : (ψ - θ) =o[atTop] (id : ℝ → ℝ) :=
    Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO BosePrimeGap.sqrt_isLittleO_id
  have hd := hdiff.bound (c := δ) hδ
  filter_upwards [eventually_psi_lower δ hδ, hd, eventually_ge_atTop (1 : ℝ)]
    with x hlo hd hx
  have hxpos : 0 < x := by linarith
  have hd' : |ψ x - θ x| ≤ δ * x := by
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_pos hxpos] using hd
  have hdiff' : ψ x - θ x ≤ δ * x := (le_abs_self _).trans hd'
  dsimp [δ] at *
  nlinarith

/-- The zero window forces `L ≥ a + L/24 - H/29`. -/
theorem L_relation : a + L / 24 - H / 29 ≤ L := by
  apply le_of_forall_pos_sub_le
  intro η hη
  let δ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h24 : Tendsto (fun x : ℝ => x / 24) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1/24 by norm_num))
  have h29 : Tendsto (fun x : ℝ => x / 29) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1/29 by norm_num))
  apply le_liminf_of_le ratio_cobounded_below
  filter_upwards [eventually_U_lower δ hδ,
    h24.eventually (eventually_psi_lower δ hδ),
    h29.eventually (eventually_psi_upper δ hδ),
    eventually_ge_atTop (1 : ℝ)] with x hU hψ24 hψ29 hx
  have hxpos : 0 < x := by linarith
  have hinc := psi_increment_le_psi_sub_U x hxpos
  have hδx : 0 ≤ δ * x := mul_nonneg hδ.le hxpos.le
  apply (le_div_iff₀ hxpos).2
  dsimp [δ] at *
  nlinarith

/-- The two weight-one windows force `H ≤ a + 4H/15 - L/7`. -/
theorem H_relation : H ≤ a + (4/15 : ℝ) * H - L / 7 := by
  apply le_of_forall_pos_le_add
  intro η hη
  let δ := η / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h6 : Tendsto (fun x : ℝ => x / 6) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1/6 by norm_num))
  have h7 : Tendsto (fun x : ℝ => x / 7) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1/7 by norm_num))
  have h10 : Tendsto (fun x : ℝ => x / 10) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 1/10 by norm_num))
  apply limsup_le_of_le ratio_cobounded_above
  filter_upwards [eventually_U_upper δ hδ,
    h6.eventually (eventually_psi_upper δ hδ),
    h7.eventually (eventually_psi_lower δ hδ),
    h10.eventually (eventually_psi_upper δ hδ),
    eventually_ge_atTop (1 : ℝ)] with x hU hψ6 hψ7 hψ10 hx
  have hxpos : 0 < x := by linarith
  have hinc := psi_two_increments_le_U x hxpos
  have hδx : 0 ≤ δ * x := mul_nonneg hδ.le hxpos.le
  apply (div_le_iff₀ hxpos).2
  dsimp [δ] at *
  nlinarith

/-- Eliminate `a` from the two linear inequalities. -/
theorem coupled_ratio : (17024/19865 : ℝ) * H ≤ L := by
  have hL := L_relation
  have hH := H_relation
  linarith

/-- The improved fixed-ratio prime interval, still strictly weaker than an
all-width prime-gap theorem. -/
theorem eventually_prime_near (c : ℝ) (hc : 0 < c) (hc0 : c < 17024/19865) :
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

/-- Every positive factor below `17024/19865` is an eventual Bose ratio bound. -/
theorem eventually_ratio_gt {r : ℕ} (hr : 2 ≤ r) (c : ℝ)
    (hc : 0 < c) (hc0 : c < 17024/19865) :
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
theorem liminf_ratio_ge_17024_div_19865 {r : ℕ} (hr : 2 ≤ r) :
    (17024 / 19865 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop := by
  let L₀ := Filter.liminf
    (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop
  have hhalf : (1/2 : ℝ) ≤ L₀ := BoseCounting.liminf_ratio_ge_half hr
  have hupper := BoseCounting.eventually_ratio_bounded (r := r) (by omega)
  have hco : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) :=
    IsCoboundedUnder.of_frequently_le hupper.frequently
  by_contra h
  have hL : L₀ < 17024/19865 := lt_of_not_ge h
  let c := (L₀ + 17024/19865) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc0 : c < 17024/19865 := by dsimp [c]; linarith
  have he := (eventually_ratio_gt hr c hc hc0).mono fun _ h => h.le
  have hb : c ≤ L₀ := le_liminf_of_le hco he
  dsimp [c] at hb
  linarith

/-- The preceding unconditional bound for the requested triple ratio. -/
theorem triple_liminf_ge_17024_div_19865 :
    (17024 / 19865 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop := by
  simpa only [BoseAsymptotic.scale, Nat.cast_ofNat] using
    (liminf_ratio_ge_17024_div_19865 (r := 3) (by decide))

#print axioms L_le_H
#print axioms eventually_psi_lower
#print axioms eventually_psi_upper
#print axioms a_le_L
#print axioms H_pos
#print axioms eventually_theta_lower
#print axioms L_relation
#print axioms H_relation
#print axioms coupled_ratio
#print axioms eventually_prime_near
#print axioms eventually_ratio_gt
#print axioms liminf_ratio_ge_17024_div_19865
#print axioms triple_liminf_ge_17024_div_19865

end BoseCoupledBounds
