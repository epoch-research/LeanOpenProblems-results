import Submission.R970.GraphLarge15

/-! # Uniform rare-exception corollary for raw tests on large rational graphs

No minimum exponent of `N` or upper polylog bound on `N` relative to the
physical scale is needed apart from `(log R)^2 ≤ N`. All rows are the real,
unweighted prime graph rows. -/
noncomputable section
open Finset Filter Erdos970.GraphSlope
open scoped Erdos970.GraphSlope
namespace Erdos970.GraphPoly

/-- Eliminate the height from the exact two-stage estimate in the wide range.
`K² ≤ R` and `N^(2J+2) ≤ K` pay for both complete-period costs. -/
theorem largeK_variance {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ) (c : ℕ → ℝ)
    (r : Labels) (J : ℕ) {C : ℝ} (hC : 0 ≤ C) (hN : 1 ≤ N) (hA : A ⊆ Icc 1 (N^J))
    (hd : ∀ d ∈ A, d ∣ period S) (hc : ∀ d ∈ A, |c d| ≤ C)
    {R : ℝ} {a b : ℤ} (hR : 0<R) (hb : 0<b) (hab : IsCoprime a b)
    (hmin : (N:ℝ)^(2*J+2) ≤ height R a b) (hmax : (height R a b)^2 ≤ R)
    (E : Finset ℕ) (hE : ∀ P ∈ E, P.Prime ∧ R < P ∧ (P:ℝ) ≤ 2*R ∧
       IsCoprime b (P:ℤ) ∧ ∀ p ∈ S, (p:ℕ)<P) :
    (∑ P ∈ E, (trialScore N s A c (primeWord S a b P r) - Radial.main N A c)^2) ≤
      C^2 * R * (24 * (1+(J:ℝ))^3+44) * N * (1+Real.log N)^3 := by
  let K := height R a b
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hk : 1 ≤ K := le_trans (one_le_pow₀ (by exact_mod_cast hN)) hmin
  have hkp : 0 < K := zero_lt_one.trans_le hk
  have hu : 7*R/K+1 ≤ 8*R/K := by
    apply (le_div_iff₀ hkp).mpr
    calc
      _ = 7*R+K := by field_simp
      _ ≤ _ := by nlinarith only [hmax, mul_nonneg hkp.le (sub_nonneg.mpr hk)]
  have hcard : (A.card : ℝ) ≤ (N:ℝ)^J := by
    exact_mod_cast (card_le_card hA).trans (by simp [Nat.card_Icc])
  have hB : (C * A.card * ((N:ℝ) + N))^2 ≤ 4*C^2*K := by
    calc
      _ ≤ (C * (N:ℝ)^J * ((N:ℝ) + N))^2 := by gcongr
      _ = 4*C^2*((N:ℝ)^(2*J+2)) := by rw [pow_add, mul_comm 2 J, pow_mul]; ring
      _ ≤ _ := by gcongr
  have hj : (1+Real.log ((N:ℝ)^J))^3 ≤ (1+(J:ℝ))^3*(1+Real.log N)^3 := by
    rw [Real.log_pow, ← mul_pow]; gcongr; nlinarith only [hL,(Nat.cast_nonneg J : 0≤(J:ℝ))]
  have hbox := prime_variance_le N s A c r hA hd hc hR hb hab E hE
  dsimp only at hbox
  simp only [Nat.cast_pow] at hbox
  refine hbox.trans ?_
  have hmain : 0 ≤ 1+Real.log ((N:ℝ)^J) := by rw [Real.log_pow]; positivity
  let V := C^2*N*((1+(J:ℝ))^3*(1+Real.log N)^3)
  have h23 : 2*K+1 ≤ 3*K := by linarith only [hk]
  have hv : C^2*N*(1+Real.log ((N:ℝ)^J))^3 ≤ V := by dsimp [V]; gcongr
  calc
    _ ≤ (8*R/K)*(3*K*V + 4*C^2*K) + 3*K*(4*C^2*K) := by gcongr
    _ = R*(24*V+32*C^2) + 12*C^2*K^2 := by field_simp; ring
    _ ≤ R*(24*V+32*C^2) + 12*C^2*R := by gcongr
    _ = 24*R*V+44*C^2*R := by ring
    _ ≤ 24*R*V+44*C^2*R*((N:ℝ)*(1+Real.log N)^3) := by
      apply add_le_add_right
      apply le_mul_of_one_le_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hN) (one_le_pow₀ (by linarith only [hL]))
    _ = _ := by dsimp [V]; ring

/-- A scalar version of the last large-height Markov estimate: log powers in
the loss are harmless since `N ≥ (log R)^2`. -/
private theorem eventually_power_bound (q : ℝ) (hq : 0 < q) : ∀ᶠ x : ℝ in atTop,
    (1+Real.log x)^5 ≤ q * Real.sqrt x := by
  have hx := (isLittleO_log_rpow_rpow_atTop (5:ℝ) (s:=(1/2:ℝ)) (by norm_num)).bound
    (show 0 < q/32 by positivity)
  filter_upwards [hx, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1:ℝ)] with x h hlog hpos
  have hl : 0 ≤ Real.log x := le_trans zero_le_one hlog
  have he : ‖(fun x:ℝ => Real.log x ^ (5:ℝ)) x‖ = (Real.log x)^5 := by
    change ‖Real.log x ^ ((5:ℕ):ℝ)‖ = _
    rw [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl _)]
  rw [he] at h
  change (Real.log x)^5 ≤ (q/32)*‖x^(1/2:ℝ)‖ at h
  rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] at h
  calc
    _ ≤ (2*Real.log x)^5 := by gcongr; linarith only [hlog]
    _ ≤ _ := by linarith only [h]

/-- Uniform exceptional-prime bound `o(R/log R)` on every large physical graph.
The threshold in `R` precedes the test, the graph, `N` and the subset of primes. -/
theorem eventually_few_largeK (J : ℕ) (C δ ε : ℝ) (hC : 0≤C) (hδ : 0<δ) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {S : Finset Nat.Primes} (N : ℕ) (_hN : (Real.log R)^2 ≤ (N:ℝ))
    (s : ℤ) (A : Finset ℕ) (c : ℕ → ℝ) (r : Labels) (_hA : A ⊆ Icc 1 (N^J))
    (_hd : ∀ d ∈ A, d ∣ period S) (_hc : ∀ d ∈ A, |c d| ≤ C) {a b : ℤ} (_hb : 0<b)
    (_hab : IsCoprime a b) (_hmin : (N:ℝ)^(2*J+2) ≤ height R a b) (_hmax : (height R a b)^2 ≤ R)
    (E : Finset ℕ) (_hE : ∀ P ∈ E, P.Prime ∧ R < P ∧ (P:ℝ) ≤ 2*R ∧
       IsCoprime b (P:ℤ) ∧ ∀ p ∈ S, (p:ℕ)<P)
    (_hbad : ∀ P ∈ E, δ*N/(1+Real.log N) ≤
      |trialScore N s A c (primeWord S a b P r) - Radial.main N A c|),
      (E.card:ℝ) ≤ ε * R / Real.log R := by
  let U := (C^2+1)*(24*(1+(J:ℝ))^3+44)
  have hU : 0 < U := by dsimp [U]; positivity
  let q := ε*δ^2/U
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨X,hX⟩ := eventually_atTop.mp (eventually_power_bound q hq)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 2 X),eventually_gt_atTop (1:ℝ)] with R hr hR'
  intro S N hN s A c r hA hd hc a b hb hab hmin hmax E hE hbad
  have hR : 0<R := zero_lt_one.trans hR'
  have hr2 : 2 ≤ Real.log R := le_trans (le_max_left ..) hr
  have hrn : Real.log R ≤ (N:ℝ) := (by nlinarith only [hr2, sq_nonneg (Real.log R-1),hN])
  have hn1 : 1 ≤ (N:ℝ) := by linarith only [hr2,hrn]
  have hl := hX N ((le_max_right _ _).trans (hr.trans hrn))
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hn1
  have den : 0 < 1+Real.log N := by linarith
  have hα : (0:ℝ) < δ * N / (1+Real.log N) := by positivity
  have hvar := largeK_variance N s A c r J hC (by exact_mod_cast hn1) hA hd hc hR hb hab hmin hmax E hE
  have hmiss : (E.card:ℝ) * (δ*N/(1+Real.log N))^2 ≤
      C^2 * R * (24*(1+(J:ℝ))^3+44) * N * (1+Real.log N)^3 := by
    refine le_trans ?_ hvar
    rw [← nsmul_eq_mul, ← sum_const]; apply sum_le_sum; intro P hm
    rw [← sq_abs (trialScore .. - _)]
    exact (sq_le_sq₀ hα.le (abs_nonneg _)).mpr (hbad P hm)
  have hlogR : 0 < Real.log R := by linarith only [hr2]
  have haux : U * (1+Real.log N)^5 * Real.log R ≤ ε*δ^2*N := calc
    _ ≤ U * (q * Real.sqrt N) * Real.sqrt N := mul_le_mul (mul_le_mul_of_nonneg_left hl hU.le)
      (Real.le_sqrt_of_sq_le hN) hlogR.le (by positivity)
    _ = (U*q)*(Real.sqrt N)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]; dsimp [q]; field_simp
  have hless : (E.card:ℝ)*δ^2*(N:ℝ)^2 ≤ R*U*N*(1+Real.log N)^5 := by
    field_simp at hmiss
    have hC' : C^2*(24*(1+(J:ℝ))^3+44) ≤ U := by
      dsimp [U]; gcongr; linarith
    calc
      _ ≤ R*(C^2*(24*(1+(J:ℝ))^3+44))*N*(1+Real.log N)^5 := by
        linarith only [mul_le_mul_of_nonneg_right hmiss (Nat.cast_nonneg N : (0:ℝ)≤N)]
      _ ≤ _ := by gcongr
  apply (le_div_iff₀ hlogR).mpr
  have hpos : 0 < δ^2 * (N:ℝ)^2 := by positivity
  apply le_of_mul_le_mul_right (a:=δ^2 * (N:ℝ)^2) _ hpos
  calc
    _ = ((E.card:ℝ)*δ^2*(N:ℝ)^2)*Real.log R := by ring
    _ ≤ (R*U*N*(1+Real.log N)^5)*Real.log R := mul_le_mul_of_nonneg_right hless hlogR.le
    _ = (R*N)*(U*(1+Real.log N)^5*Real.log R) := by ring
    _ ≤ (R*N)*(ε*δ^2*N) := mul_le_mul_of_nonneg_left haux (by positivity)
    _ = _ := by ring

#print axioms eventually_few_largeK
end Erdos970.GraphPoly
