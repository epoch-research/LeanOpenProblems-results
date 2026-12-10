import FormalConjecturesUtil

/-! # Finite-scale arithmetic for extracting a rough frame from many paths

The dimension scale is `q = sqrt n`, and `b,c` include diagonal codegrees.  The cube
inequality allows separate bad-pair lists on the two sorts, but both cutoffs may use the
same number `k` when a fixed-threshold tail is available. -/

namespace Erdos713.RoughNum
open Filter

/-- Abstract real-valued path bound. All counts are unnormalized. -/
private theorem path_lower {q eps K rho t d f p b c P : ℝ}
    (hq : 0 < q) (heps : 0 < eps) (hr : 0 < rho)
    (ht : eps*q/8 ≤ t) (ht' : t ≤ eps*q/4) (hd : 0 ≤ d) (hd' : d ≤ K*q)
    (hf : eps*q^3 ≤ f) (hb : b+c ≤ 4*rho*q^4) (hu : 4*K*rho ≤ p)
    (hp : p*2 ≤ eps^3/128)
    (hP : f*t^2 ≤ P + (q^2 + q^2)*t^3 + d*(b+c)) :
    p*q^5 ≤ P := by
  have hrem : eps*q^3/2 ≤ f - (q^2+q^2)*t := by
    nlinarith only [hf, mul_le_mul_of_nonneg_left ht' (show 0 ≤ q^2 + q^2 by positivity)]
  have hk : eps*q^3/2*(eps*q/8)^2 ≤ (f-(q^2+q^2)*t)*t^2 :=
    mul_le_mul hrem (pow_le_pow_left₀ (by positivity) ht 2) (by positivity) ((by positivity : 0 ≤ eps*q^3/2).trans hrem)
  have hcost : d*(b+c) ≤ 4*K*rho*q^5 := calc
    _ ≤ d * (4*rho*q^4) := mul_le_mul_of_nonneg_left hb hd
    _ ≤ (K*q) * (4*rho*q^4) := mul_le_mul_of_nonneg_right hd' (by positivity)
    _ = _ := by ring
  nlinarith only [hP, hk, hcost, mul_le_mul_of_nonneg_right hu (show 0 ≤ q^5 by positivity),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ q^5 by positivity)]

/-- Sufficient surplus of path triples after removing the two clipped bad-pair costs. -/
private theorem cube_upper {q K p lam rho d P b c L k : ℝ}
    (hq : 0 < q) (hK : 0 < K) (hp : 0 < p) (hr : 0 < rho)
    (hk : 0 ≤ k) (hd : 0 ≤ d) (hd' : d ≤ K*q)
    (hP : p*q^5 ≤ P) (hb : b+c ≤ 4*rho*q^4) (hL : 0 ≤ L) (hL' : L ≤ lam*q^2)
    (hlam : K^3*lam ≤ p^3/4) (hcut : 12*K*k^3*rho ≤ p^3/4) :
    (q^2 * q^2)^2 * (q^2*d^3*L + 3*d*k^3*(q^2*b+q^2*c)) < P^3 := by
  have hu : d^3*L ≤ (K*q)^3*(lam*q^2) := mul_le_mul (pow_le_pow_left₀ hd hd' 3) hL' hL (by positivity)
  have hcost : d*(b+c) ≤ (K*q)*(4*rho*q^4) := le_trans (mul_le_mul_of_nonneg_left hb hd)
    (mul_le_mul_of_nonneg_right hd' (by positivity))
  calc (q^2*q^2)^2*(q^2*d^3*L+3*d*k^3*(q^2*b+q^2*c)) =
        q^10*(d^3*L)+(3*k^3*q^10)*(d*(b+c)) := by ring
       _ ≤ q^10*((K*q)^3*(lam*q^2))+(3*k^3*q^10)*((K*q)*(4*rho*q^4)) :=
         add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
           (mul_le_mul_of_nonneg_left hcost (by positivity))
       _ = (K^3*lam+12*K*k^3*rho)*q^15 := by ring
       _ < (p*q^5)^3 := by
         rw [mul_pow,← pow_mul]
         exact mul_lt_mul_of_pos_right (by nlinarith only [hlam,hcut,show 0<p^3 by positivity]) (by positivity)
       _ ≤ P^3 := pow_le_pow_left₀ (by positivity) hP 3

/-- For a fixed density floor, maximum-degree constant and pair-codegree cutoff there are
fixed positive raw-frame density and tail tolerances.  If the input has side size `n`,
`b` and `c` are the weighted codegrees of all bad pairs including the diagonal, `f` its
number of flags and `P` the clipped path total, then the displayed path-count estimate
implies the surplus of path triples needed to recover a frame with `>⌊lam*n⌋` raw rows. -/
theorem path_cube_budget {K eps : ℝ} (hK : 0 < K) (heps : 0 < eps) (k : ℕ) :
    ∃ lam rho : ℝ, 0 < lam ∧ 0 < rho ∧ ∀ᶠ n : ℕ in atTop,
      let q := Real.sqrt (n : ℝ)
      let d := ⌊K*q⌋₊
      let t := ⌊eps*q/4⌋₊
      let L := ⌊lam*(n:ℝ)⌋₊
      ∀ f P b c : ℕ, eps * (n:ℝ) * q ≤ f → f ≤ n*d →
        (b:ℝ) ≤ f + rho * (n:ℝ)^2 → (c:ℝ) ≤ f + rho * (n:ℝ)^2 →
        f*t^2 ≤ P + (n+n)*t^3 + d*(b+c) →
        (n*n)^2 * (n*d^3*L + 3*d*k^3*(n*b+n*c)) < P^3 := by
  let p := eps^3/256
  let lam := p^3/(4*K^3)
  let rho := min (p/(4*K)) (p^3/(48*K*((k:ℝ)+1)^3))
  have hp : 0 < p := by dsimp [p]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hrho : 0 < rho := lt_min (by positivity) (by positivity)
  refine ⟨lam,rho,hlam,hrho,?_⟩
  have hqtop : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hqtop.eventually_gt_atTop 0, hqtop.eventually_ge_atTop (8/eps),
    hqtop.eventually_ge_atTop (K/rho)] with n hq' ht' hb'
  dsimp only
  let q := Real.sqrt (n : ℝ)
  let d := ⌊K*q⌋₊
  let t := ⌊eps*q/4⌋₊
  let L := ⌊lam*(n:ℝ)⌋₊
  change 0 < q at hq'
  change 8/eps ≤ q at ht'
  change K/rho ≤ q at hb'
  have hnq : (n:ℝ) = q^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
  change ∀ f P b c : ℕ, eps * (n:ℝ) * q ≤ f → f ≤ n*d →
    (b:ℝ) ≤ f + rho*(n:ℝ)^2 → (c:ℝ) ≤ f + rho*(n:ℝ)^2 →
    f*t^2 ≤ P + (n+n)*t^3 + d*(b+c) →
    (n*n)^2 * (n*d^3*L + 3*d*k^3*(n*b+n*c)) < P^3
  intro f P b c hf hfmax hb hc hpath
  have hdhi : (d:ℝ) ≤ K*q := Nat.floor_le (by positivity)
  have hthi : (t:ℝ) ≤ eps*q/4 := Nat.floor_le (by positivity)
  have htlo : eps*q/8 ≤ (t:ℝ) := by
    have hh := (div_le_iff₀ heps).1 ht'
    have hh' := Nat.lt_floor_add_one (eps*q/4)
    dsimp only [t]; linarith
  have hL : (L:ℝ) ≤ lam*q^2 := hnq ▸ Nat.floor_le (a := lam*(n:ℝ)) (by positivity)
  have hfhi : (f:ℝ) ≤ K*q^3 := calc
    _ ≤ (n:ℝ)*(d:ℝ) := by exact_mod_cast hfmax
    _ ≤ (n:ℝ)*(K*q) := mul_le_mul_of_nonneg_left hdhi (by positivity)
    _ = _ := by rw [hnq]; ring
  have hflo : eps*q^3 ≤ (f:ℝ) := by rw [hnq] at hf; linarith
  have hbc : (b:ℝ)+c ≤ 4*rho*q^4 := by
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hrho).1 hb') (show 0 ≤ q^3 by positivity)
    rw [hnq] at hb hc
    nlinarith only [hb,hc,hfhi,h₁]
  have hPr : (f:ℝ)*(t:ℝ)^2 ≤ P + (q^2+q^2)*(t:ℝ)^3 + (d:ℝ)*(b+c) := by
    rw [← hnq]; exact_mod_cast hpath
  have hsmall : 4*K*rho ≤ p := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*K)).1 (min_le_left _ _ : rho ≤ p/(4*K)); linarith
  have hsmall' : 12*K*(k:ℝ)^3*rho ≤ p^3/4 := by
    have hk := pow_le_pow_left₀ (Nat.cast_nonneg k) (show (k:ℝ) ≤ k+1 by linarith) 3
    have h := (le_div_iff₀ (by positivity : 0 < 48*K*((k:ℝ)+1)^3)).1 (min_le_right _ _ : rho ≤ p^3/(48*K*((k:ℝ)+1)^3))
    nlinarith only [h, mul_le_mul_of_nonneg_right hk (show 0 ≤ 48*K*rho by positivity)]
  have hh := path_lower hq' heps hrho htlo hthi (Nat.cast_nonneg d) hdhi hflo hbc hsmall
    (show p*2 ≤ eps^3/128 by dsimp [p]; linarith) hPr
  have hfinal := cube_upper hq' hK hp hrho (Nat.cast_nonneg k) (Nat.cast_nonneg d) hdhi hh hbc (Nat.cast_nonneg L) hL
    (show K^3*lam ≤ p^3/4 by dsimp [lam]; field_simp; nlinarith) hsmall'
  rw [← hnq] at hfinal
  exact_mod_cast hfinal

end Erdos713.RoughNum

#print axioms Erdos713.RoughNum.path_cube_budget
