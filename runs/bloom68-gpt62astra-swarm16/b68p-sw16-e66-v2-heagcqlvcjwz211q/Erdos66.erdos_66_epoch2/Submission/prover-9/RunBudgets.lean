import Submission.DesignSchedule

/-! # Explicit budgets for a scheduled run

A field is always charged at *its own* precision. Two levels of lookahead in `eps`
let the ambient era pay for an entire window even across a stage boundary. The
factor in the exponential is unbounded: any **fixed** multiple of the edge cap
can be used eventually, without choosing a different run.
-/

namespace Erdos66.RunBudgets

open Filter Finset DesignSchedule

noncomputable section

/-- A bound on the number of sites, not the radix product. -/
def width (m : ℕ) : ℕ := 130 * (m+1)^2

/-- Uniform binary edge cap for a window of at most `width m` active fields. -/
def cap (m : ℕ) : ℕ := 2 ^ width m

lemma width_pos (m : ℕ) : 0 < width m := by unfold width; positivity
lemma cap_pos (m : ℕ) : 0 < cap m := by unfold cap; positivity

lemma width_mono : Monotone width := by
  intro i j hij; unfold width; gcongr

lemma cap_mono : Monotone cap := by
  intro i j hij; exact Nat.pow_le_pow_right (by decide) (width_mono hij)

-- Keep arithmetic tactics from unfolding enormous powers of two.
attribute [local irreducible] width cap

/-- `m+3` covers the scale denominator even two stages later; the fixed factor
pays, in particular, for the 64 in profile charges and the 32 in tag averaging. -/
def eps (m : ℕ) : ℝ := 1 / (4096 * ((m:ℝ)+3) * ((width (m+2):ℝ)+1) *
  Real.exp (((m:ℝ)+4) * cap (m+2)))

lemma eps_pos (m : ℕ) : 0 < eps m := by unfold eps; positivity

lemma eps_antitone : Antitone eps := by
  intro i j hij
  have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hw : (width (i+2):ℝ) ≤ width (j+2) := by exact_mod_cast width_mono (Nat.add_le_add_right hij 2)
  have hc : (cap (i+2):ℝ) ≤ cap (j+2) := by exact_mod_cast cap_mono (Nat.add_le_add_right hij 2)
  unfold eps
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

/-- Main pointwise arithmetic estimate. `m` is the field stage and `n` the
ambient stage. It controls even `n = m+2`; there is no bound on `m` from above. -/
theorem lookahead {m n : ℕ} (hm : n ≤ m+2) {a c w : ℝ}
    (ha : a ≤ (m:ℝ)+4) (hc : c ≤ 4096)
    (hw : 0 ≤ w) (hw' : w ≤ (width n:ℝ)+1) :
    Real.exp (a * cap n) * w * (c * eps m) ≤ 1 / ((n:ℝ)+1) := by
  have hn : (n:ℝ)+1 ≤ (m:ℝ)+3 := by
    have h : (n:ℝ) ≤ m+2 := by exact_mod_cast hm
    linarith
  have hwidth : w ≤ (width (m+2):ℝ)+1 := hw'.trans (by gcongr; exact width_mono hm)
  have hcap : (cap n:ℝ) ≤ cap (m+2) := by exact_mod_cast cap_mono hm
  have he := Real.exp_le_exp.mpr (mul_le_mul ha hcap (Nat.cast_nonneg _) (by positivity))
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
  calc
    _ = (c * ((n:ℝ)+1) * w * Real.exp (a * cap n)) /
          (4096 * ((m:ℝ)+3) * ((width (m+2):ℝ)+1) * Real.exp (((m:ℝ)+4)*cap (m+2))) := by
            unfold eps; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (by gcongr)

theorem eps_normalized {m n : ℕ} (hm : n ≤ m+2) : 64 * eps m ≤ 1 / ((n:ℝ)+1) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    lookahead hm (a := 0) (c := 64) (w := 1) (by positivity) (by norm_num)
      (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (width n)])

lemma eps_le_one (m : ℕ) : eps m ≤ 1 := by
  have h := eps_normalized (Nat.le_add_right m 2)
  have h' : 1 / ((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) m])
  linarith [eps_pos m]

/-- The requested exponential-width loss at possibly *different* stages. -/
theorem exp_width_eps_le {m n : ℕ} (hm : n ≤ m+2) :
    Real.exp (cap n) * width n * eps m ≤ 1 / ((n:ℝ)+1) := by
  simpa only [one_mul] using lookahead hm (a := 1) (c := 1) (w := width n)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by norm_num) (by positivity) (by linarith)

lemma stage_le {C : ℝ} (G : Schedule.Geometry C) {J k : ℕ} (hk : J/2 ≤ k) : G.e J ≤ G.e k + 1 :=
  (G.half_e J).trans (Nat.succ_le_succ (G.mono_e hk))

theorem mixed_eps {C : ℝ} (G : Schedule.Geometry C) {J k : ℕ} (hk : J/2 ≤ k) :
    Real.exp (cap (G.e J)) * width (G.e J) * eps (G.e k) ≤ 1 / ((G.e J:ℝ)+1) :=
  exp_width_eps_le (by have := stage_le G hk; omega)

/-- Pull any eventual slot property uniformly over the entire upper half of the sites. -/
lemma eventually_half {P : ℕ → Prop} (h : ∀ᶠ k : ℕ in atTop, P k) :
    ∀ᶠ J : ℕ in atTop, ∀ k, J/2 ≤ k → P k := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (2*K)] with J hJ k hk
  exact hK k (by omega)

/-- Arbitrary fixed exponential multiplier, not just the pointwise choice `a = 1`. -/
theorem mixed_eps_scaled {C : ℝ} (G : Schedule.Geometry C) (a : ℝ) :
    ∀ᶠ J : ℕ in atTop, ∀ k, J/2 ≤ k →
      Real.exp (a * cap (G.e J)) * width (G.e J) * (64 * eps (G.e k)) ≤ 1 / ((G.e J:ℝ)+1) := by
  have hg : Tendsto (fun k ↦ (G.e k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp G.grow_e
  filter_upwards [eventually_half (hg.eventually_ge_atTop a)] with J hJ k hk
  exact lookahead (by have := stage_le G hk; omega) (by linarith [hJ k hk]) (by norm_num)
    (by positivity) (by linarith)

/-- A decay statement allowing the selected slot to change arbitrarily with the
slab. No convergence or fixed offset is required of that choice. -/
theorem mixed_eps_tendsto {C : ℝ} (G : Schedule.Geometry C) (a : ℝ) {J k : ℕ → ℕ}
    (hJ : Tendsto J atTop atTop) (hk : ∀ᶠ b : ℕ in atTop, J b/2 ≤ k b) :
    Tendsto (fun b ↦ Real.exp (a * cap (G.e (J b))) * width (G.e (J b)) * eps (G.e (k b)))
      atTop (nhds 0) := by
  apply squeeze_zero' (.of_forall fun b ↦ by have := eps_pos (G.e (k b)); positivity) _
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (G.grow_e.comp hJ))
  filter_upwards [hJ.eventually (mixed_eps_scaled G a), hk] with b h hb
  exact (mul_le_mul_of_nonneg_left (by linarith [eps_pos (G.e (k b))]) (by positivity)).trans (h _ hb)

/-- A reusable sparse-sum estimate. Only the included sites need to be paid;
there is no restriction on the *locations* beyond their lower stage bound here. -/
theorem mixed_sum_of_le {C : ℝ} (G : Schedule.Geometry C) (a : ℝ) {f : ℕ → ℝ}
    (hf : ∀ᶠ k : ℕ in atTop, f k ≤ 64 * eps (G.e k)) : ∀ᶠ J : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ k ∈ S, J/2 ≤ k) → S.card ≤ width (G.e J) →
    Real.exp (a * cap (G.e J)) * (∑ k ∈ S, f k) ≤ 1 / ((G.e J:ℝ)+1) := by
  filter_upwards [eventually_half hf, mixed_eps_scaled G a] with J hJ he S hS hcard
  have hslot (k : ℕ) (hk : k ∈ S) : f k ≤ 64 * eps (G.e (J/2)) :=
    (hJ k (hS k hk)).trans (mul_le_mul_of_nonneg_left (eps_antitone (G.mono_e (hS k hk))) (by norm_num))
  have hs := Finset.sum_le_sum hslot
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  have h := he (J/2) le_rfl
  rw [mul_assoc] at h
  refine (mul_le_mul_of_nonneg_left (hs.trans ?_) (Real.exp_nonneg _)).trans h
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (by norm_num) (eps_pos _).le)

section Local

variable {O : ℕ → ℕ} (R : Run 32 eps O)

/-- All slots of an upper half-window satisfy the good-layer specification at their own stage. -/
theorem mixed_good : ∀ᶠ J : ℕ in atTop, ∀ k, J/2 ≤ k →
    (R.D k).Good (eps (R.G.e k)) (eps (R.G.e k)) := eventually_half R.local_good

/-- The exact numerical costs *before* paying with lookahead. The occupancy factor
is `2 * (6*t)`: union over all tags followed by one mixed-radix stack. -/
theorem slot_charges : ∀ᶠ k : ℕ in atTop,
    let D := R.D k
    let B := eps (R.G.e k) * Real.log (R.G.p k)
    64 * D.t * (1 + Real.log D.K) ≤ 64 * B ∧
    Real.log D.K ≤ B ∧ Real.log (2*D.t:ℝ) ≤ B ∧
    Real.log (12*D.t:ℝ) ≤ 6*B ∧ Real.log D.K + Real.log (2*D.t+2:ℝ) ≤ 7*B := by
  filter_upwards [R.profile_charge, R.log_tag_charge] with k hp ht
  dsimp only
  have ht₁ : (1:ℝ) ≤ (R.D k).t := by exact_mod_cast (R.D k).ht
  have hK₁ : (1:ℝ) ≤ (R.D k).K := by exact_mod_cast (R.D k).hK
  have hlog := Real.log_nonneg hK₁
  have h1 : 1 + Real.log (R.D k).K ≤ eps (R.G.e k) * Real.log (R.G.p k) :=
    (le_mul_of_one_le_left (by linarith) ht₁).trans hp
  have h12 : Real.log (12*(R.D k).t:ℝ) ≤ 6*(eps (R.G.e k)*Real.log (R.G.p k)) := by
    rw [show (12*(R.D k).t:ℝ) = 6*(2*(R.D k).t) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have h4 : Real.log (2*(R.D k).t+2:ℝ) ≤ Real.log (12*(R.D k).t:ℝ) :=
    Real.log_le_log (by positivity) (by linarith)
  exact ⟨by linarith, by linarith, ht, h12, by linarith⟩

/-- Uniform reciprocal-stage bounds for profile entropy, palette entropy and occupancy.
A common denominator is used, but each numerator was paid with the *same slot's* tag and palette. -/
theorem mixed_charges : ∀ᶠ J : ℕ in atTop, ∀ k, J/2 ≤ k →
    let D := R.D k
    let B := Real.log (R.G.p k) / ((R.G.e J:ℝ)+1)
    64 * D.t * (1 + Real.log D.K) ≤ B ∧ Real.log D.K ≤ B ∧
    Real.log (12*D.t:ℝ) ≤ B ∧ Real.log D.K + Real.log (2*D.t+2:ℝ) ≤ B := by
  filter_upwards [eventually_half (slot_charges R)] with J hJ k hk
  obtain ⟨hp, hK, _, ht, hsum⟩ := hJ k hk
  have hl := Real.log_nonneg (show (1:ℝ) ≤ R.G.p k by exact_mod_cast (R.G.prime k).one_le)
  have h := mul_le_mul_of_nonneg_right (eps_normalized (by have := stage_le R.G hk; omega :
    R.G.e J ≤ R.G.e k+2)) hl
  have h' : 64 * (eps (R.G.e k) * Real.log (R.G.p k)) ≤ Real.log (R.G.p k) / ((R.G.e J:ℝ)+1) := by
    simpa only [mul_assoc, one_div, div_eq_mul_inv, one_mul, mul_comm ((R.G.e J:ℝ)+1)⁻¹] using h
  have hB := mul_nonneg (eps_pos (R.G.e k)).le hl
  exact ⟨hp.trans h', by linarith, by linarith, by linarith⟩

/-- Exponential-width scaled version of the three per-slot entropy charges. -/
theorem mixed_charges_scaled (a : ℝ) : ∀ᶠ J : ℕ in atTop, ∀ k, J/2 ≤ k →
    let D := R.D k
    let M := Real.exp (a * cap (R.G.e J)) * width (R.G.e J)
    let B := Real.log (R.G.p k) / ((R.G.e J:ℝ)+1)
    M * (64 * D.t * (1 + Real.log D.K)) ≤ B ∧ M * Real.log D.K ≤ B ∧ M * Real.log (12*D.t:ℝ) ≤ B := by
  filter_upwards [eventually_half (slot_charges R), mixed_eps_scaled R.G a] with J hJ he k hk
  obtain ⟨hp, hK, _, ht, _⟩ := hJ k hk
  have hl := Real.log_nonneg (show (1:ℝ) ≤ R.G.p k by exact_mod_cast (R.G.prime k).one_le)
  have hh := mul_le_mul_of_nonneg_right (he k hk) hl
  have hm : 0 ≤ Real.exp (a * cap (R.G.e J)) * width (R.G.e J) := by positivity
  have hB := mul_nonneg (eps_pos (R.G.e k)).le hl
  have h (z : ℝ) (hz : z ≤ 64*(eps (R.G.e k)*Real.log (R.G.p k))) :
      (Real.exp (a * cap (R.G.e J)) * width (R.G.e J)) * z ≤ Real.log (R.G.p k) / ((R.G.e J:ℝ)+1) := by
    refine (mul_le_mul_of_nonneg_left hz hm).trans ?_
    simpa only [mul_assoc, one_div, div_eq_mul_inv, one_mul, mul_comm ((R.G.e J:ℝ)+1)⁻¹] using hh
  exact ⟨h _ hp, h _ (by linarith), h _ (by linarith)⟩

/-- For entropy sums the comparison has **no cardinality factor**: it is a sum of
slotwise charges, never `(max t) * (sum log K)`. -/
theorem mixed_charge_sums : ∀ᶠ J : ℕ in atTop, ∀ S : Finset ℕ, (∀ k ∈ S, J/2 ≤ k) →
    let B := (∑ k ∈ S, Real.log (R.G.p k)) / ((R.G.e J:ℝ)+1)
    (∑ k ∈ S, 64 * (R.D k).t * (1 + Real.log (R.D k).K)) ≤ B ∧
    (∑ k ∈ S, Real.log (R.D k).K) ≤ B ∧
    (∑ k ∈ S, Real.log (12*(R.D k).t:ℝ)) ≤ B := by
  filter_upwards [mixed_charges R] with J hJ S hS
  dsimp only
  rw [Finset.sum_div]
  exact ⟨sum_le_sum fun k h ↦ (hJ k (hS k h)).1,
    sum_le_sum fun k h ↦ (hJ k (hS k h)).2.1, sum_le_sum fun k h ↦ (hJ k (hS k h)).2.2.1⟩

/-- Ancient-tag cost as it appears in the certified carry comparison. -/
theorem ancient32 : ∀ᶠ k : ℕ in atTop,
    32 * (R.D k).t / R.G.p (k/2) ≤ 32 * eps (R.G.e k) := by
  filter_upwards [R.ancient_ratio] with k hk
  rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hk (by norm_num)

/-- The actual mixed-slot error, including `32*t/p_anc`, fits even after both losses. -/
theorem mixed_error_slot (a : ℝ) : ∀ᶠ J : ℕ in atTop, ∀ k, J/2 ≤ k →
    Real.exp (a * cap (R.G.e J)) * width (R.G.e J) *
      (eps (R.G.e k) + 32 * (R.D k).t / R.G.p (k/2)) ≤ 1 / ((R.G.e J:ℝ)+1) := by
  filter_upwards [eventually_half (ancient32 R), mixed_eps_scaled R.G a] with J hr he k hk
  exact (mul_le_mul_of_nonneg_left (by linarith [hr k hk, eps_pos (R.G.e k)])
    (by positivity)).trans (he k hk)

/-- Charge only the fields in `S` (e.g. shared active fields); do not pay a
per-field error for inert prefix digits. The result includes the exponential multiplier. -/
theorem mixed_error_sum (a : ℝ) : ∀ᶠ J : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ k ∈ S, J/2 ≤ k) → S.card ≤ width (R.G.e J) →
    Real.exp (a * cap (R.G.e J)) *
        (∑ k ∈ S, (eps (R.G.e k) + 32 * (R.D k).t / R.G.p (k/2))) ≤ 1 / ((R.G.e J:ℝ)+1) := by
  apply mixed_sum_of_le R.G a
  filter_upwards [ancient32 R] with k hk
  linarith [eps_pos (R.G.e k)]

/-- In the marked-period bound the extra factor is `exp (sum δ)` and the
slot cost is `2*eps*(1+t/p_anc)`. Both fit the same exponential-width budget. -/
theorem mixed_marked_sum (a : ℝ) : ∀ᶠ J : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ k ∈ S, J/2 ≤ k) → S.card ≤ width (R.G.e J) →
    let q := fun k : ℕ ↦ ((R.D k).t:ℝ) / R.G.p (k/2)
    let δ := ∑ k ∈ S, (eps (R.G.e k) + 32*q k)
    Real.exp (a * cap (R.G.e J)) * (Real.exp δ * (∑ k ∈ S, 2*eps (R.G.e k)*(1+q k))) ≤
      1 / ((R.G.e J:ℝ)+1) := by
  let f (k : ℕ) : ℝ := 2 * eps (R.G.e k) * (1 + ((R.D k).t:ℝ) / R.G.p (k/2))
  have hf : ∀ᶠ k : ℕ in atTop, 3*f k ≤ 64*eps (R.G.e k) := by
    filter_upwards [R.ancient_ratio] with k hk
    have h := mul_le_mul_of_nonneg_left (hk.trans (eps_le_one _)) (eps_pos (R.G.e k)).le
    dsimp [f]; linarith [eps_pos (R.G.e k)]
  filter_upwards [mixed_error_sum R 0, mixed_sum_of_le R.G a hf] with J herr hsum S hS hc
  dsimp only
  have hd := herr S hS hc
  simp only [zero_mul, Real.exp_zero, one_mul, mul_div_assoc] at hd
  have hd1 := hd.trans ((div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) (R.G.e J)]))
  have he := (Real.exp_le_exp.mpr hd1).trans Real.exp_one_lt_three.le
  have h := hsum S hS hc
  rw [← Finset.mul_sum] at h
  have hf0 : 0 ≤ ∑ k ∈ S, f k := sum_nonneg fun k _ ↦ by
    dsimp [f]; have := eps_pos (R.G.e k); positivity
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hf0) (Real.exp_nonneg _)).trans h

end Local

section Geometry

variable {tol : ℕ → ℝ} {O : ℕ → ℕ} (R : Run 32 tol O)

private lemma inner_width : ∀ᶠ i : ℕ in atTop, i - R.G.lo i ≤ 129 * (R.G.e i+1)^2 := by
  filter_upwards [R.G.window_width (by norm_num) R.geometry_budget] with i hi
  norm_num only at hi
  exact_mod_cast hi

/-- Uniform edge lengths for **all** earlier eras, including the finite preliminary ones. -/
theorem all_widths : ∀ᶠ J : ℕ in atTop, ∀ i, i ≤ J → i - R.G.lo i ≤ width (R.G.e J) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (inner_width R)
  filter_upwards [R.G.grow_e.eventually_ge_atTop K] with J hJ i hi
  by_cases h : K ≤ i
  · refine (hK i h).trans ((le_trans ?_ (width_mono (R.G.mono_e hi))))
    unfold width; gcongr; norm_num
  · have hm : R.G.e J ≤ width (R.G.e J) := by
      unfold width; nlinarith [Nat.zero_le (R.G.e J)]
    omega

theorem all_caps : ∀ᶠ J : ℕ in atTop, ∀ i, i ≤ J → 2^(R.G.hi i - R.G.lo i) ≤ cap (R.G.e J) := by
  filter_upwards [all_widths R] with J hJ i hi
  unfold cap
  exact Nat.pow_le_pow_right (by decide) ((Nat.sub_le_sub_right (R.G.hi_le i) _).trans (hJ i hi))

/-- For an era meeting the schedule's `nearby` log test, even the span from its
low cut all the way up to `J` fits the same `width`. The constants are
`129*(e_J+1)^2` for `i-lo i` and `(e_J+1)^2` for `J-i`. -/
theorem near_span : ∀ᶠ J : ℕ in atTop, ∀ i, i ≤ J → R.G.L J ≤ ((R.G.e J:ℝ)+1)*R.G.L i →
    J/2 < R.G.lo i ∧ J - R.G.lo i ≤ width (R.G.e J) := by
  filter_upwards [R.G.nearby (by norm_num) R.geometry_budget, eventually_half (inner_width R),
    eventually_half R.G.lower_step, eventually_ge_atTop 1] with J hn hw hs hJ i hi hL
  have hlo := (hn i hi hL).1
  have hli := (R.G.lo_le_hi i).trans (R.G.hi_le i)
  have hhalf : J/2 ≤ i := hlo.le.trans hli
  have hm : 0 < (R.G.e J:ℝ)+1 := by positivity
  have hfloor : 1/((R.G.e J:ℝ)+1) * R.G.L J ≤ R.G.L i := by
    rw [one_div, inv_mul_le_iff₀ hm]; exact hL
  have h := Schedule.width_of_cut R.G.mono_e R.G.strictMono_L.monotone hi (one_div_pos.mpr hm)
    (R.G.L_pos hJ) hfloor (fun k hk ↦ hs k (hhalf.trans (mem_Ico.mp hk).1))
  have hdist : J-i ≤ (R.G.e J+1)^2 := by
    rw [one_div, ← div_eq_mul_inv] at h
    have h' := (div_le_iff₀ hm).mp h
    rw [← sq] at h'
    exact_mod_cast h'
  have hw' : i - R.G.lo i ≤ 129 * (R.G.e J + 1)^2 := (hw i hhalf).trans (by gcongr; exact R.G.mono_e hi)
  refine ⟨hlo, ?_⟩
  unfold width; omega

end Geometry

/-- The caller's costs need not be monotone. A site can pay a cost from either
of the next two stages as well as from any earlier stage. -/
def reserve (extra : ℕ → ℕ) (m : ℕ) : ℕ := (range (m+3)).sup extra

lemma extra_le_reserve (extra : ℕ → ℕ) {m n : ℕ} (hn : n ≤ m+2) : extra n ≤ reserve extra m :=
  Finset.le_sup (f := extra) (mem_range.mpr (by omega : n < m+3))

/-- One summand pays external costs even in the log of an ancient prime, the
other pays far-graph ranks. Neither depends on the primes or the selected run. -/
def H (extra : ℕ → ℕ) (m : ℕ) : ℕ :=
  4 * (m+1) * ((m+1) * reserve extra m) + (m+1)^8 * (cap m+1)^2

abbrev Scheduled (extra : ℕ → ℕ) := Run 32 eps (H extra)

theorem exists_scheduled (supply : GapSupply 32) (extra : ℕ → ℕ) : Nonempty (Scheduled extra) :=
  exists_run_of_gap supply eps eps_pos (H extra)

private lemma reserve_le_H (extra : ℕ → ℕ) (m : ℕ) :
    4 * (m+1) * ((m+1)*reserve extra m) ≤ H extra m := Nat.le_add_right ..

private lemma growth_le_H (extra : ℕ → ℕ) (m : ℕ) :
    (m+1)^8 * (cap m+1)^2 ≤ H extra m := Nat.le_add_left ..

section External

variable {extra : ℕ → ℕ} (R : Scheduled extra)

/-- Pay both costs simultaneously at the site, and pay the external cost (with
an unbounded factor of slack) in the logs of both relevant primes. -/
theorem external_costs : ∀ᶠ k : ℕ in atTop, ∀ m, m ≤ R.G.e k+2 →
    let s := R.G.e k+1
    extra m + s^8 * (cap (R.G.e k)+1)^2 ≤ k ∧
    (s:ℝ)*extra m ≤ Real.log (R.G.p (k/2)) ∧ (s:ℝ)*extra m ≤ Real.log (R.G.p k) := by
  have h := R.overhead.mono fun k hk ↦ (reserve_le_H extra (R.G.e k)).trans hk
  filter_upwards [R.overhead, h, R.G.ancient_prime_large (D := fun n ↦ (n+1)*reserve extra n) h,
    R.G.step] with k hH hres ha hs m hm
  let s := R.G.e k+1
  have hs0 : 0 < s := Nat.succ_pos _
  have hcost := extra_le_reserve extra hm
  have hdata : extra m ≤ 4*s*(s*reserve extra (R.G.e k)) :=
    (hcost.trans (Nat.le_mul_of_pos_left _ hs0)).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hcharge : s*extra m ≤ s*reserve extra (R.G.e k) := Nat.mul_le_mul_left _ hcost
  have hbig : s*extra m*s ≤ k := by
    calc s*extra m*s ≤ s*(s*reserve extra (R.G.e k)) := by rw [mul_comm (s*extra m) s]; gcongr
         _ ≤ 4*s*(s*reserve extra (R.G.e k)) := by gcongr; omega
         _ ≤ k := hres
  refine ⟨(Nat.add_le_add_right hdata _).trans hH, ?_, ?_⟩
  · exact (by exact_mod_cast hcharge : (s:ℝ)*extra m ≤ ((s*reserve extra (R.G.e k):ℕ):ℝ)).trans ha
  · apply le_trans _ hs.1
    rw [le_div_iff₀ (by positivity : 0 < (R.G.e k:ℝ)+1)]
    exact (by exact_mod_cast hbig : (s:ℝ)*extra m*((R.G.e k:ℝ)+1) ≤ (k:ℝ)).trans (R.G.le_L _)

/-- Any fixed real multiplier of the external stage cost is affordable in the
actual log primes of **every** field in the half-window. -/
theorem mixed_external_costs (d : ℝ) : ∀ᶠ J : ℕ in atTop, ∀ k, J/2 ≤ k → ∀ m, m ≤ R.G.e J+1 →
    d * extra m ≤ Real.log (R.G.p (k/2)) ∧ d * extra m ≤ Real.log (R.G.p k) := by
  have hg : Tendsto (fun k ↦ (R.G.e k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp R.G.grow_e
  filter_upwards [eventually_half (external_costs R), eventually_half (hg.eventually_ge_atTop d)] with
    J he hd k hk m hm
  have h := (he k hk m (by have := stage_le R.G hk; omega)).2
  have hd' : d ≤ ((R.G.e k+1 : ℕ):ℝ) := by push_cast; linarith [hd k hk]
  have hmul := mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) (extra m))
  exact ⟨hmul.trans h.1, hmul.trans h.2⟩

/-- Even the *low prefix* (hence also the upper period) pays the external cost. -/
theorem external_cost_le_prefix_log : ∀ᶠ J : ℕ in atTop, ∀ m, m ≤ R.G.e J+2 →
    (extra m:ℝ) ≤ R.G.L (R.G.lo J) ∧ (extra m:ℝ) ≤ R.G.L (R.G.hi J) := by
  filter_upwards [R.overhead, R.G.both_brackets (by norm_num) R.geometry_budget] with J hH hb m hm
  have h₁ := extra_le_reserve extra hm
  have h₂ := (reserve_le_H extra (R.G.e J)).trans hH
  have h₃ : 4*extra m ≤ 4*(R.G.e J+1)*((R.G.e J+1)*reserve extra (R.G.e J)) := by
    gcongr
    · omega
    · exact h₁.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have h := h₃.trans h₂
  have h₄ : extra m ≤ R.G.lo J := by have := hb.1; omega
  have hL := (by exact_mod_cast h₄ : (extra m:ℝ) ≤ R.G.lo J).trans (R.G.le_L _)
  exact ⟨hL, hL.trans (R.G.strictMono_L.monotone (R.G.lo_le_hi _))⟩

end External

/-- Last site starting by the upper endpoint of the dyadic slab `b`. -/
abbrev dyadicSite {C : ℝ} (G : Schedule.Geometry C) (b : ℕ) : ℕ := G.site (2^(b+1))

lemma dyadicSite_tendsto {C : ℝ} (G : Schedule.Geometry C) : Tendsto (dyadicSite G) atTop atTop :=
  G.site_tendsto.comp ((tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))).comp (tendsto_add_atTop_nat 1))

lemma dyadicSite_le_log {C : ℝ} (G : Schedule.Geometry C) (b : ℕ) :
    (dyadicSite G b:ℝ) ≤ ((b:ℝ)+1)*Real.log 2 := by
  have hp : 0 < (Schedule.period G.p (dyadicSite G b):ℝ) := by
    exact_mod_cast Schedule.period_pos (fun i ↦ (G.prime i).two_le) _
  have hle := G.site_spec (n := 2^(b+1)) (Nat.one_le_pow _ _ (by decide))
  refine (G.le_L _).trans ((Real.log_le_log hp (by exact_mod_cast hle :
    (Schedule.period G.p (dyadicSite G b):ℝ) ≤ ((2^(b+1):ℕ):ℝ))).trans_eq ?_)
  push_cast; rw [Real.log_pow]; push_cast; rfl

/-- In fact `J ≤ b` even without a large-slab assumption, since `log 2 < 1`. -/
lemma dyadicSite_le {C : ℝ} (G : Schedule.Geometry C) (b : ℕ) : dyadicSite G b ≤ b := by
  have h := (dyadicSite_le_log G b).trans_lt (mul_lt_mul_of_pos_left
    (show Real.log 2 < 1 by linarith [Real.log_two_lt_d9]) (by positivity))
  rw [mul_one] at h
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

/-- The whole overhead fits the dyadic index, not only the site index. -/
lemma dyadic_overhead {extra : ℕ → ℕ} (R : Scheduled extra) : ∀ᶠ b : ℕ in atTop,
    H extra (R.G.e (dyadicSite R.G b)) ≤ b := by
  filter_upwards [(dyadicSite_tendsto R.G).eventually R.overhead] with b hb
  exact hb.trans (dyadicSite_le R.G b)

/-- A quantitative lower bound underlying the far limit. -/
theorem far_lower {C : ℝ} (G : Schedule.Geometry C) {J x : ℕ}
    (hx : (G.e J+1)^8 * (cap (G.e J)+1)^2 ≤ x) :
    (G.e J:ℝ)+1 ≤ G.κ J * Real.sqrt ((x:ℝ) / cap (G.e J)) := by
  have hm : 0 < (G.e J:ℝ)+1 := by positivity
  have hc : (0:ℝ) < cap (G.e J) := by exact_mod_cast cap_pos _
  have hκ : 1/((G.e J:ℝ)+1) ≤ G.κ J := (G.e_rate_one J).symm.le.trans
    (G.rate_antitone_exp (by norm_num : (3/4:ℝ) ≤ 1) J)
  have hpow : (G.e J+1)^4 * cap (G.e J) ≤ x := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 4 ≤ 8)) ?_).trans hx
    nlinarith [Nat.zero_le (cap (G.e J))]
  have hsqrt : ((G.e J:ℝ)+1)^2 ≤ Real.sqrt ((x:ℝ) / cap (G.e J)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hc, ← pow_mul]
    exact_mod_cast hpow
  calc (G.e J:ℝ)+1 = 1/((G.e J:ℝ)+1)*((G.e J:ℝ)+1)^2 := by field_simp
       _ ≤ _ := mul_le_mul hκ hsqrt (sq_nonneg _) (G.rate_pos _ _).le

/-- Site-index form, for consumers not using dyadic slabs. -/
theorem far_growth {extra : ℕ → ℕ} (R : Scheduled extra) :
    Tendsto (fun J : ℕ ↦ R.G.κ J * Real.sqrt ((J:ℝ) / cap (R.G.e J))) atTop atTop := by
  have hg : Tendsto (fun J ↦ (R.G.e J:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp R.G.grow_e
  exact tendsto_atTop_mono' atTop (R.overhead.mono fun J h ↦ far_lower R.G ((growth_le_H extra _).trans h))
    (hg.atTop_add (tendsto_const_nhds (x := 1)))

/-- The square-root growth premise of the far-slab theorem for `W b = cap (e J)`.
Both the rate and edge cap use `J = site (2^(b+1))`, while the numerator is `b`. -/
theorem far_growth_dyadic {extra : ℕ → ℕ} (R : Scheduled extra) :
    Tendsto (fun b : ℕ ↦ let J := R.G.site (2^(b+1))
      R.G.κ J * Real.sqrt ((b:ℝ) / cap (R.G.e J))) atTop atTop := by
  have hg := (far_growth R).comp (dyadicSite_tendsto R.G)
  apply tendsto_atTop_mono _ hg
  intro b
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (by exact_mod_cast dyadicSite_le R.G b) (Nat.cast_nonneg _))) (R.G.rate_pos _ _).le

/-- The other rate premise of the far-slab theorem, also for arbitrary rescaling. -/
lemma dyadic_rate_unit {C : ℝ} (G : Schedule.Geometry C) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᶠ b : ℕ in atTop, 0 ≤ d * G.κ (dyadicSite G b) ∧ d * G.κ (dyadicSite G b) ≤ 1 := by
  have h : Tendsto (fun b ↦ d * G.κ (dyadicSite G b)) atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_apply, Schedule.Geometry.κ] using (((G.rate_tendsto (s := 3/4) (by norm_num)).comp (dyadicSite_tendsto G)).const_mul d)
  exact (h.eventually_le_const zero_lt_one).mono fun b hb ↦ ⟨mul_nonneg hd (G.rate_pos _ _).le, hb⟩

/-- For a smaller positive realized cap and an arbitrary fixed positive scaling
of the exponent, with no new run and no extra rank rounding argument. -/
theorem far_growth_dyadic_of_le {extra : ℕ → ℕ} (R : Scheduled extra) {W : ℕ → ℕ} {d : ℝ}
    (hd : 0 < d) (hW : ∀ᶠ b : ℕ in atTop, 0 < W b ∧ W b ≤ cap (R.G.e (dyadicSite R.G b))) :
    Tendsto (fun b : ℕ ↦ (d * R.G.κ (dyadicSite R.G b)) * Real.sqrt ((b:ℝ)/W b)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ ((far_growth_dyadic R).const_mul_atTop hd)
  filter_upwards [hW] with b hb
  change d * (R.G.κ (dyadicSite R.G b) * _) ≤ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Nat.cast_nonneg b)
    (by exact_mod_cast hb.1) (by exact_mod_cast hb.2))) (mul_nonneg hd.le (R.G.rate_pos _ _).le)

end
end Erdos66.RunBudgets
