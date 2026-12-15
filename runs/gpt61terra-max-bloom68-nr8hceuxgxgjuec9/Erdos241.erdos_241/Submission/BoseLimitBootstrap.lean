import Submission.BoseRefinedChebyshev

/-!
# Limit of the elementary Chebyshev bootstrap

The affine upper-coefficient map established in `BoseRefinedChebyshev` is a
contraction. Taking a genuine real limsup yields its fixed-point coefficient,
`90/77`, without asserting convergence of `ψ(x)/x` or a prime number theorem.
-/

open Filter Finset Real Topology Asymptotics
open scoped Asymptotics Chebyshev
open LeanPool.Zeta3Irrational.ChebyshevAux
open BoseRefinedChebyshev

namespace BoseLimitBootstrap

/-- The limiting fixed-point upper bound obtainable from the two-window
Chebyshev bootstrap. -/
theorem psi_upper_fixed_point : PsiUpper (90/77 : ℝ) := by
  let g : ℝ → ℝ := fun x => ψ x / x
  let H := Filter.limsup g atTop
  have hevent : ∀ᶠ x : ℝ in atTop, g x ≤ ((6/5 : ℝ) * a + 1) := by
    filter_upwards [BoseChebyshev.eventually_psi_upper 1 (by norm_num),
      eventually_ge_atTop (1 : ℝ)] with x hx hpos
    have hxpos : 0 < x := by linarith
    exact (div_le_iff₀ hxpos).2 hx
  have hu : IsBoundedUnder (· ≤ ·) atTop g := isBoundedUnder_of_eventually_le hevent
  have hnonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ g x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Chebyshev.psi_nonneg x) (by linarith)
  have hco : IsCoboundedUnder (· ≤ ·) atTop g :=
    IsCoboundedUnder.of_frequently_ge hnonneg.frequently
  have ha0 : a ≠ 0 := ne_of_gt BoseChebyshev.a_pos
  have hHa : H / a * a = H := div_mul_cancel₀ H ha0
  have hHupper : PsiUpper (H / a) := by
    intro η hη
    have he : ∀ᶠ x : ℝ in atTop, g x < H + η :=
      eventually_lt_of_limsup_lt (show H < H + η by linarith) hu
    filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with x hx hpos
    have hxpos : 0 < x := by linarith
    have := (div_le_iff₀ hxpos).mp hx.le
    simpa only [hHa] using this
  have hboot := upper_bootstrap hHupper
  have hlim : H ≤ (1 + (4/15 : ℝ) * (H / a) - 1/7) * a := by
    apply le_of_forall_pos_le_add
    intro η hη
    apply limsup_le_of_le hco
    filter_upwards [hboot η hη, eventually_ge_atTop (1 : ℝ)] with x hx hpos
    exact (div_le_iff₀ (show (0 : ℝ) < x by linarith)).2 hx
  have hid : (1 + (4/15 : ℝ) * (H / a) - 1/7) * a =
      (6/7 : ℝ) * a + (4/15 : ℝ) * H := by
    calc
      _ = (6/7 : ℝ) * a + (4/15 : ℝ) * (H / a * a) := by ring
      _ = _ := by rw [hHa]
  rw [hid] at hlim
  have hHle : H ≤ (90/77 : ℝ) * a := by linarith
  intro η hη
  filter_upwards [hHupper η hη, eventually_ge_atTop (1 : ℝ)] with x hx hpos
  have hcoef : (H / a) * a + η ≤ (90/77 : ℝ) * a + η := by
    rw [hHa]
    linarith
  exact hx.trans (mul_le_mul_of_nonneg_right hcoef (by linarith))

/-- General transfer from a Chebyshev upper coefficient to prime intervals. -/
theorem prime_near_of_upper {b c : ℝ} (hupper : PsiUpper b) (hc : 0 < c)
    (hc1 : c < 1) (hbc : b*c < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ c*x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  let G := a - b * a * c
  have hG : 0 < G := by
    dsimp [G]
    have hp := mul_pos BoseChebyshev.a_pos (sub_pos.mpr hbc)
    nlinarith
  let η := G / 4
  have hη : 0 < η := by dsimp [η]; linarith
  have hcoeff : (b * a + η) * c < a - η := by
    have hfac : 0 < G * (3 - c) / 4 := by
      apply div_pos (mul_pos hG (by linarith)) (by norm_num)
    have hid : (a - η) - ((b * a + η) * c) = G * (3 - c) / 4 := by
      dsimp [η, G]
      ring
    linarith
  have hcx : Tendsto (fun x : ℝ => c*x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hlo := BoseChebyshev.eventually_theta_lower η hη
  have hup := hcx.eventually (hupper η hη)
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

/-- Unconditional prime existence for every left-endpoint factor strictly below
`77/90`. This is not an arbitrary relative-width theorem. -/
theorem eventually_prime_near (c : ℝ) (hc : 0 < c) (hc0 : c < 77/90) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ c*x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  apply prime_near_of_upper psi_upper_fixed_point hc (by linarith)
  nlinarith

/-- Every constant below `77/90` is an eventual Bose--Chowla ratio bound. -/
theorem eventually_ratio_gt {r : ℕ} (hr : 2 ≤ r) (c : ℝ)
    (hc : 0 < c) (hc0 : c < 77/90) :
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

/-- Unconditional lower-limit bound, improved from the original `5/6`. -/
theorem liminf_ratio_ge_77_div_90 {r : ℕ} (hr : 2 ≤ r) :
    (77 / 90 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop := by
  let L := Filter.liminf
    (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) atTop
  have hhalf : (1/2 : ℝ) ≤ L := BoseCounting.liminf_ratio_ge_half hr
  have hupper := BoseCounting.eventually_ratio_bounded (r := r) (by omega)
  have hco : IsCoboundedUnder (· ≥ ·) atTop
      (fun N : ℕ => (Erdos241.f N r : ℝ) / BoseAsymptotic.scale r N) :=
    IsCoboundedUnder.of_frequently_le hupper.frequently
  by_contra h
  have hL : L < 77/90 := lt_of_not_ge h
  let c := (L + 77/90) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc0 : c < 77/90 := by dsimp [c]; linarith
  have he := (eventually_ratio_gt hr c hc hc0).mono fun _ h => h.le
  have hb : c ≤ L := le_liminf_of_le hco he
  dsimp [c] at hb
  linarith

/-- The preceding unconditional improvement for triples, with exactly the
normalization in the specification. -/
theorem triple_liminf_ge_77_div_90 :
    (77 / 90 : ℝ) ≤ Filter.liminf
      (fun N : ℕ => (Erdos241.f N 3 : ℝ) / (N : ℝ)^((1 : ℝ)/3)) atTop := by
  simpa only [BoseAsymptotic.scale, Nat.cast_ofNat] using
    (liminf_ratio_ge_77_div_90 (r := 3) (by decide))

#print axioms psi_upper_fixed_point
#print axioms prime_near_of_upper
#print axioms eventually_prime_near
#print axioms eventually_ratio_gt
#print axioms liminf_ratio_ge_77_div_90
#print axioms triple_liminf_ge_77_div_90

end BoseLimitBootstrap
