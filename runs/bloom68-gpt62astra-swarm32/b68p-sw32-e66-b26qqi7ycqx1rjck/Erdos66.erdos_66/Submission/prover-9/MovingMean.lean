import Submission.ProfileReserve
import Submission.StageRates

/-! # The two moving mean limits for one physical chart

The stage level `r k` and slot level `l i` need not coincide. The funding input
`Geometry` is only eventual and only concerns intersections of the two near active
sets. The same clipped Bernoulli parameters, physical density, and stage width
are used for the total mean and for every fixed tilt of the marked mean.
-/

namespace Erdos66.MovingMean
open Filter Roll ChartMean WindowProduct
open scoped Topology

/-- The only width/age conditions, imposed at stage `k`. -/
def Geometry (c : Chart) (l r : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ u v : Bool, let I := common c (side k u) (side k v)
    I.card ≤ maxWidth (r k) ∧ ∀ i ∈ I, r k ≤ l i + 1

/-- Both periodic certificates for the actual inverse stage density. Taking equal
sides in `Geometry` supplies the active-set inputs of `periods_of_geometry`. -/
theorem periods (c : Chart) (raw : ℕ → ℕ → ℕ) (l r : ℕ → ℕ)
    (H : Laws c raw (fun i => eta (l i)) (fun i => gamma (l i)))
    (hg : ∀ᶠ k in atTop, Geometry c l r k) :
    ∀ᶠ n in atTop,
      Frozen.Periods n (Frozen.lower c n) (Frozen.pivot c n) (Frozen.periodBound c n)
        (Frozen.row c (Activity.density c) (fun _ _ => 1) n) 1 (mainErr (r (c.stage n))) ∧
      Frozen.Periods n (Frozen.lower c n) (Frozen.pivot c n) (Frozen.periodBound c n)
        (Frozen.row c (Activity.density c) (heavyFlag c raw) n) 0
          (markErr (r (c.stage n)) (maxWidth (r (c.stage n)))) := by
  filter_upwards [c.tendsto_stage.eventually hg] with n hn
  have h (b : Bool) : (c.active (side (c.stage n) b)).card ≤ maxWidth (r (c.stage n)) ∧
      ∀ i ∈ c.active (side (c.stage n) b), r (c.stage n) ≤ l i + 1 := by
    simpa only [common, Finset.inter_self] using hn b b
  exact periods_of_geometry c raw l H (ProfileReserve.inv_density_eq_normAt c)
    (fun i => ⟨(eta_pos (l i)).le, le_rfl⟩) (fun i => ⟨(gamma_pos (l i)).le, le_rfl⟩)
    n (r (c.stage n)) _ le_rfl (fun b => (h b).1) (fun b => (h b).2)

/-- Converting separation ratios to the integer cutoffs of the marked estimate
requires no further schedule assumptions. -/
private theorem sizes (c : Chart)
    (hm : Tendsto (fun n => (Frozen.lower c n : ℝ) / n) atTop (𝓝 0))
    (hQ : Tendsto (fun n => (Frozen.periodBound c n : ℝ) / Frozen.lower c n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 2 * Frozen.lower c n ≤ n+1 ∧ 2 * Frozen.periodBound c n ≤ Frozen.lower c n := by
  filter_upwards [hm.eventually_le_const (by norm_num : (0 : ℝ) < 1/2),
    hQ.eventually_le_const (by norm_num : (0 : ℝ) < 1/2), eventually_ge_atTop 1] with n hm hQ hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hm' : 0 < (Frozen.lower c n : ℝ) := by exact_mod_cast c.place_pos _
  have hl := (div_le_iff₀ hn').mp hm
  have hp := (div_le_iff₀ hm').mp hQ
  have h₁ : 2 * Frozen.lower c n ≤ n := by
    exact_mod_cast (show (2 : ℝ) * (Frozen.lower c n) ≤ n by linarith only [hl])
  refine ⟨h₁.trans (Nat.le_succ n), ?_⟩
  exact_mod_cast (show (2 : ℝ) * (Frozen.periodBound c n) ≤ Frozen.lower c n by linarith only [hp])

/-- Physical near means, normalized by `log n`. `hsep` is exactly the conclusion
of `Frozen.separation`. The tilt is by the full stage width, not the number of
common slots on a particular piece. It works for every fixed real `A`. -/
theorem limits (c : Chart) (raw : ℕ → ℕ → ℕ) (l r : ℕ → ℕ) {R : ℕ → ℝ}
    (H : Laws c raw (fun i => eta (l i)) (fun i => gamma (l i)))
    (hr : Tendsto r atTop atTop) (hg : ∀ᶠ k in atTop, Geometry c l r k)
    (hR : Activity.StageReserve c R 1)
    (hsep : Tendsto (fun n => (Frozen.lower c n : ℝ) / n) atTop (𝓝 0) ∧
      Tendsto (fun n => (Frozen.periodBound c n : ℝ) / Frozen.lower c n) atTop (𝓝 0)) :
    Tendsto (fun n => Frozen.fakeMean c (Activity.prob c Kernel.model) (fun _ _ => 1) n /
      Real.log n) atTop (𝓝 (1/4 : ℝ)) ∧
    ∀ A : ℝ, Tendsto (fun n => Real.exp (A * (2 : ℝ) ^ maxWidth (r (c.stage n))) *
      Frozen.fakeMean c (Activity.prob c Kernel.model) (heavyFlag c raw) n /
        Real.log n) atTop (𝓝 0) := by
  have hlevel : Tendsto (fun n => r (c.stage n)) atTop atTop := hr.comp c.tendsto_stage
  have hrows := periods c raw l r H hg
  have hq := hR.eventually_model_unclipped le_rfl
  constructor
  · exact Frozen.fake_limit_periodic c (Activity.density c) _ (fun _ _ => 1) 1 _
      (Activity.density_nonneg c) (fun _ _ => zero_le_one) hq hsep.1 hsep.2
      (tendsto_mainErr hlevel) (hrows.mono fun _ hh => ⟨mainErr_nonneg _, hh.1⟩)
  · intro A
    have hs := sizes c hsep.1 hsep.2
    exact Frozen.fake_marked_limit c (Activity.density c) _ (heavyFlag c raw) _ _
      (Activity.density_nonneg c) (heavyFlag_nonneg c raw) hq
      (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)
      (.of_forall fun _ => (Real.exp_pos _).le)
      (tendsto_tilt_markErr hlevel (fun n => maxWidth (r (c.stage n))) A)
      (hrows.mono fun _ hh => ⟨(markErr_pos _ _).le, hh.2⟩)

end Erdos66.MovingMean
