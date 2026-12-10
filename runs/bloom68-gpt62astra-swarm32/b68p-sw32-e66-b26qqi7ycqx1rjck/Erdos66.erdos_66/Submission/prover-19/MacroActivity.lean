import FormalConjecturesUtil

/-!
# Bernoulli intensities on mixed-radix macro cells

Freezing a profile asymptotic to `c * sqrt(log n / n)` at the start of a period cell
preserves its asymptotic size if the period is `o(n)`. Multiplying the frozen profile by
the reciprocal density of a digit template gives a sparse admissible probability when a
sufficiently long free high suffix is reserved. The estimates do not depend on the
presentation of the tags or whether they index Bernoulli masks or categorical choices.
-/

namespace Erdos66.MacroActivity

open Filter Real
open scoped Topology

/-- Start of the period cell. -/
def base (P n : ℕ) : ℕ := n / P * P

private theorem mod_add_base (P n : ℕ) : n%P + base P n = n := by
  simpa [base, Nat.mul_comm] using Nat.mod_add_div n P

/-- A profile representative. Its values at 0 and 1 are harmless. -/
noncomputable def shape (n : ℕ) : ℝ := √(Real.log n / (n : ℝ))

private theorem base_le (P n : ℕ) : base P n ≤ n := Nat.div_mul_le_self ..

private theorem base_half_le {P n : ℕ} (hP : 0 < P) (hnP : 2*P ≤ n) :
    (n:ℝ)/2 ≤ (base P n:ℝ) := by
  have h := Nat.mod_lt n hP
  have hz := mod_add_base P n
  have h' : n ≤ 2 * base P n := by omega
  have : (n:ℝ) ≤ 2*(base P n:ℝ) := by exact_mod_cast h'
  linarith

theorem base_tendsto_ratio {P : ℕ → ℕ} (hp : ∀ᶠ n in atTop, 0 < P n)
    (h : Tendsto (fun n ↦ (P n:ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (base (P n) n : ℝ) / n) atTop (𝓝 1) := by
  have lo : Tendsto (fun n : ℕ ↦ 1 - (P n:ℝ) / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h
  apply lo.squeeze' tendsto_const_nhds
  · filter_upwards [hp, eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hz : ((n%(P n):ℕ):ℝ) + (base (P n) n:ℝ) = n := by exact_mod_cast mod_add_base (P n) n
    have hm : ((n%(P n):ℕ):ℝ) < P n := by exact_mod_cast Nat.mod_lt n hn
    field_simp [Nat.cast_ne_zero.mpr hn0.ne']; linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (div_le_one (by exact_mod_cast hn)).mpr (by exact_mod_cast base_le (P n) n)

private theorem nat_tendsto_of_ratio {f : ℕ → ℕ}
    (h : Tendsto (fun n ↦ (f n:ℝ) / n) atTop (𝓝 1)) : Tendsto f atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.eventually_const_lt (by norm_num : (1/2:ℝ)<1), eventually_gt_atTop (2*b)] with n hn hb
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hfn := (lt_div_iff₀ hn').mp hn
  have : 2*(b:ℝ) < n := by exact_mod_cast hb
  exact_mod_cast (show (b:ℝ) ≤ f n by linarith)

/-- Logarithmic shape is unchanged under an `n(1+o(1))` reindexing. -/
theorem shape_comp_ratio {f : ℕ → ℕ}
    (h : Tendsto (fun n ↦ (f n:ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun n ↦ shape (f n) / shape n) atTop (𝓝 1) := by
  have hf := nat_tendsto_of_ratio h
  have hl : Tendsto (fun n ↦ Real.log ((f n:ℝ) / n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp h
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hlogRatio : Tendsto (fun n ↦ Real.log (f n) / Real.log n) atTop (𝓝 1) := by
    have hh : Tendsto (fun n ↦ Real.log ((f n:ℝ)/n) / Real.log n + 1) atTop (𝓝 1) := by
      simpa using (hl.div_atTop hLog).add (tendsto_const_nhds (x:= (1:ℝ)))
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ), hf.eventually_gt_atTop 0] with n hn hfn
    have hn1 : (1:ℝ) < n := by exact_mod_cast hn
    have h0 : (0:ℝ) < f n := by exact_mod_cast hfn
    rw [Real.log_div h0.ne' (by positivity)]
    field_simp [ne_of_gt (Real.log_pos hn1)]
    ring
  have hr := (Real.continuous_sqrt.tendsto _).comp (hlogRatio.div h (by norm_num))
  apply Filter.Tendsto.congr' _ (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa using hr)
  filter_upwards [eventually_gt_atTop (1:ℕ), hf.eventually_gt_atTop 1] with n hn hfn
  have hn1 : 1 < (n:ℝ) := by exact_mod_cast hn
  have hf1 : 1 < (f n:ℝ) := by exact_mod_cast hfn
  change √((Real.log (f n)/Real.log n)/((f n:ℝ)/n)) = shape (f n)/shape n
  rw [show (Real.log (f n)/Real.log n)/((f n:ℝ)/n) = (Real.log (f n)/(f n:ℝ)) / (Real.log n/(n:ℝ)) by ring, Real.sqrt_div (div_nonneg (Real.log_pos hf1).le (by positivity))]
  rfl

/-- The cell-frozen profile, divided by the original one, converges to one. -/
theorem frozen_ratio {P : ℕ → ℕ} (hP : ∀ᶠ n in atTop, 0 < P n)
    (hPn : Tendsto (fun n ↦ (P n:ℝ)/n) atTop (𝓝 0))
    {ρ : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hρ : Tendsto (fun n ↦ ρ n / shape n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ ρ (base (P n) n) / ρ n) atTop (𝓝 1) := by
  let b := fun n ↦ base (P n) n
  have hb : Tendsto (fun n ↦ (b n:ℝ)/n) atTop (𝓝 1) := base_tendsto_ratio hP hPn
  have hbt := nat_tendsto_of_ratio hb
  have h' := ((hρ.comp hbt).mul (shape_comp_ratio hb)).div hρ hc
  apply Filter.Tendsto.congr' _ (show Tendsto _ _ (𝓝 (1:ℝ)) by simpa [hc] using h')
  filter_upwards [eventually_gt_atTop (1:ℕ), hbt.eventually_gt_atTop 1] with n hn hbn
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hbn' : 1 < (b n:ℝ) := by exact_mod_cast hbn
  have hs (m:ℕ) (hm : 1 < (m:ℝ)) : 0 < shape m := by
    apply Real.sqrt_pos.2; exact div_pos (Real.log_pos hm) (by positivity)
  change (ρ (b n)/shape (b n)*(shape (b n)/shape n))/(ρ n/shape n)=ρ (b n)/ρ n
  field_simp [(hs n hn').ne',(hs _ hbn').ne']

/-- The macro-cell activity before truncation at `1`; reserve bounds below usually give
`intensity < 1`, so truncation has no effect. -/
noncomputable def intensity (ρ : ℕ → ℝ) (P : ℕ) (A : ℝ) (n : ℕ) : ℝ := ρ (base P n) * A

theorem intensity_eq_of_div_eq (ρ : ℕ → ℝ) (P : ℕ) (A : ℝ) {n m : ℕ} (h : n / P = m / P) :
    intensity ρ P A n = intensity ρ P A m := by simp only [intensity,base,h]

theorem intensity_density (ρ : ℕ → ℝ) (P : ℕ) (A : ℝ) (n : ℕ) (hA : A ≠ 0) :
    intensity ρ P A n / A = ρ (base P n) := by simp [intensity,hA]

theorem intensity_nonneg {ρ : ℕ → ℝ} {P : ℕ} {A : ℝ} {n : ℕ}
    (h : 0 ≤ ρ (base P n)) (hA : 0 ≤ A) : 0 ≤ intensity ρ P A n := mul_nonneg h hA

/-- In a high macro-cell whose period fits at least twice below `n`, the inverse density
multiplier `A` is the only change to `O(√(log n/n))` in the activity upper bound. -/
theorem intensity_le_shape {ρ : ℕ → ℝ} {P n : ℕ} {A B : ℝ}
    (hP : 0 < P) (hnP : 2 * P ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ρ (base P n) ≤ B * shape (base P n)) :
    intensity ρ P A n ≤ (2*B)*shape n*A := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hhalf := base_half_le hP hnP
  have hbn : 0 < (base P n:ℝ) := lt_of_lt_of_le (half_pos hn) hhalf
  have hbl : Real.log (base P n) ≤ Real.log n := Real.log_le_log hbn (by exact_mod_cast base_le P n)
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hw : Real.log (base P n)/(base P n:ℝ) ≤ 2 * (Real.log n/n) := calc
    _ ≤ Real.log n/(base P n:ℝ) := by gcongr
    _ ≤ Real.log n/((n:ℝ)/2) := div_le_div_of_nonneg_left hlog (half_pos hn) hhalf
    _ = 2*(Real.log n/n) := by ring
  have hrs : shape (base P n) ≤ 2*shape n := by
    change √_ ≤ 2*√_
    calc _ ≤ √(2*(Real.log n/(n:ℝ))) := Real.sqrt_le_sqrt hw
         _ = √(2:ℝ) * √(Real.log n/(n:ℝ)) := Real.sqrt_mul (by norm_num) _
         _ ≤ _ := by gcongr; norm_num
  change ρ (base P n)*A ≤ _
  refine mul_le_mul_of_nonneg_right (hb.trans ?_) hA
  grw [hrs]; ring_nf; exact le_rfl

/-- Product of the raw prime-size penalties is at most the square root of the full
period, since a payload paired slot has alphabet size at least `p_i²`. -/
theorem prod_le_sqrt_period {ι : Type*} (I : Finset ι) (p m : ι → ℕ) (P : ℕ)
    (hm : ∀ i ∈ I, p i ^ 2 ≤ m i) (hP : ∏ i ∈ I, m i ≤ P) :
    (∏ i ∈ I, (p i:ℝ)) ≤ √(P : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [← Finset.prod_pow]
  exact_mod_cast (Finset.prod_le_prod' hm).trans hP

/-- Reserve `R` log-units of free high coordinates. If (i) the auxiliary tag penalty is
`≤ exp (R/8)` and (ii) the base profile overhead `2 B √(log n)` is `≤ exp (R/8)`, the
resulting activity is `≤ exp (-R/4)` uniformly over all cells at this scale. -/
theorem intensity_le_reserve {ρ : ℕ → ℝ} {P n : ℕ} {A B R : ℝ}
    (hP : 0 < P) (hnP : 2*P ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ρ (base P n) ≤ B*shape (base P n))
    (hr : (P:ℝ) ≤ (n:ℝ) * Real.exp (-R))
    (htags : A ≤ √(P:ℝ) * Real.exp (R/8))
    (hov : 2*B*√(Real.log n) ≤ Real.exp (R/8)) :
    intensity ρ P A n ≤ Real.exp (-R/4) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hps : √(P:ℝ) ≤ √(n:ℝ) * Real.exp (-R/2) := by
    rw [Real.exp_half, ← Real.sqrt_mul hn.le]; exact Real.sqrt_le_sqrt hr
  calc intensity ρ P A n ≤ 2*B*shape n*A := intensity_le_shape hP hnP hA hB hb
       _ ≤ 2*B*shape n*(√(n:ℝ)*Real.exp (-R/2)*Real.exp (R/8)) := by
           have : 0 ≤ shape n := Real.sqrt_nonneg _
           gcongr
           exact htags.trans (mul_le_mul_of_nonneg_right hps (Real.exp_pos _).le)
       _ = (2*B*√(Real.log n)) * (Real.exp (-R/2) * Real.exp (R/8)) := by
           rw [shape, Real.sqrt_div (Real.log_natCast_nonneg n)]; field_simp [(Real.sqrt_pos_of_pos hn).ne']
       _ ≤ Real.exp (R/8) * (Real.exp (-R/2) * Real.exp (R/8)) := by gcongr
       _ = Real.exp (-R/4) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/-- Typical usage after bounding a coarse degree or a palette multiplier by
`exp(R/8)`: multiplying by the activity still leaves exponential decay. -/
theorem le_exp_neg_of_activity {A p R : ℝ} (h : A ≤ Real.exp (R/8)) (hq : 0 ≤ p)
    (hq' : p ≤ Real.exp (-R/4)) :
    A*p ≤ Real.exp (-R/8) := by
  calc A*p ≤ Real.exp (R/8) * Real.exp (-R/4) := mul_le_mul h hq' hq (Real.exp_pos _).le
       _ = _ := by rw [← Real.exp_add]; ring_nf

end Erdos66.MacroActivity
