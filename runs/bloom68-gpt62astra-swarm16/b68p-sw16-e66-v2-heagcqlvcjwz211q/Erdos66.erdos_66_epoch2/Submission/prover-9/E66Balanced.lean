import Submission.RunNearSlice
import Submission.RunActiveGrid
import Submission.WorldNearMass

/-! # The balanced summands of the representation function

Estimate the two independent-copy palette sums on every late dyadic band,
then apply the near-context concentration theorem on the same scheduled run.
-/
noncomputable section
namespace Erdos66.Balanced
open Filter Real Finset MeasureTheory WorldNearMass NearTailGate RunNearSlice
open scoped Topology Erdos66.Sampler
variable {extra : ℕ → ℕ} (R : RunBudgets.Scheduled extra)

/-- On an admissible slab, each passing point has the desired marginal, including
when estimating the independent-copy correction to diagonal frame pairs. -/
private theorem point_sums {b n : ℕ} (hn : n ≤ 2*2^b)
    (s : WorldNearBox.Slab R.G R.world (2^b) (cut R b)) :
    WorldNear.fake R.world (pool R b) n WorldNear.all =
      ∑ x ∈ NearBands.set R.world.layout n (cut R b), qmass R.world x (n-x) ∧
    WorldNear.fake R.world (pool R b) n WorldNear.hvy =
      ∑ x ∈ NearBands.set R.world.layout n (cut R b), heavyMass R.world n x (n-x) := by
  classical
  have hctx {x : ℕ} (hx : x ≤ 2*2^b) (h : NearBands.near R.world.layout (cut R b) x) :
      R.world.marginal (R.world.ctx x) = R.world.wanted (R.world.ctx x) :=
    s.marginal ((R.world.layout.ctx_mem_nearContexts_iff hx).mpr h)
  change WorldNear.fake R.world (R.world.layout.nearContexts (2^b) (cut R b)) n _ = _ ∧
    WorldNear.fake R.world (R.world.layout.nearContexts (2^b) (cut R b)) n _ = _
  rw [NearArticle.fake_eq_sum R.world _ WorldNear.all hn,
      NearArticle.fake_eq_sum R.world _ WorldNear.hvy hn]
  constructor <;> refine sum_congr rfl fun x hx ↦ ?_ <;>
    obtain ⟨hxn,ha,hb⟩ := NearBands.mem_set.mp hx <;>
    dsimp only <;> rw [hctx (hxn.trans hn) ha, hctx ((Nat.sub_le ..).trans hn) hb]
  · simp [WorldNear.all, qmass, World.wanted, World.tileBase]
  · by_cases hm : 1 < R.world.frameWeight n (R.world.ctx x) (R.world.ctx (n-x))
          (R.world.observed (R.world.ctx x) x) (R.world.observed (R.world.ctx (n-x)) (n-x)) <;>
      simp [WorldNear.hvy, heavyMass, qmass, World.wanted, World.tileBase, hm]

private lemma band_log_pos {b n : ℕ} (hb : 0 < b) (hn : band b n) : 0 < log n := by
  apply log_pos; exact_mod_cast (show 1 < n from (Nat.le_self_pow hb.ne' 2).trans hn.1)

private lemma abs_transfer {x l b d : ℝ} (hl : 0 < l) (hb : l ≤ 2*b) (hd : 0 ≤ d)
    (hh : |x/l-1| ≤ d/2) : |x-l| ≤ d*b := by
  rw [show x-l=(x/l-1)*l by field_simp, abs_mul, abs_of_pos hl]
  calc
    _ ≤ d/2*l := mul_le_mul_of_nonneg_right hh hl.le
    _ ≤ d/2*(2*b) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = d*b := by ring

/-- Relative deterministic interval bounds imply the required flat main term in
additive slab normalization. -/
private theorem flat : SmallBand (fun b n ↦
    WorldNear.fake R.world (pool R b) n WorldNear.all - log n) := by
  intro ε hε
  have hp : 0 < min (1/2 : ℝ) (ε/8) := lt_min (by norm_num) (by positivity)
  filter_upwards [(dyadic R).slabs, RunActiveGrid.dyadic_bounds R,
      NearScale.dyadic R.G R.world.layout ⟨R.world_P,R.world_hi⟩ R.geometry_budget
        (show 0 < ε/4 by positivity), (RunCaps.α_tendsto R).eventually_le_const hp,
      eventually_gt_atTop 0] with b s hg hscale hα hb n hn
  have hhi : n < 2*2^b := by simpa only [pow_succ'] using hn.2
  obtain ⟨hp,ht⟩ := hg n hn.1 hhi
  obtain ⟨par,he⟩ := hscale n hn.1 hhi.le
  have ha := RunCaps.α_pos R b
  have ha1 := hα.trans (min_le_left ..)
  have ha2 := hα.trans (min_le_right ..)
  have hclose := near_untrimmed R.world par hp (show 0 ≤ 2*RunCaps.α R b by positivity)
    (by linarith : 2*RunCaps.α R b ≤ 1) (fun i j hij ↦ (ht i j hij).1)
  have hids := point_sums R hhi.le s
  apply abs_transfer (band_log_pos hb hn) (WorldNear.log_lt_twice_index hb hn) hε.le
  rw [hids.1]
  dsimp only [cut]
  linarith only [he, hclose, ha2]

private lemma heavy_transfer {E α t l m b d : ℝ} (hE : 0 < E) (hα : 0 ≤ α)
    (ht : t ≤ 3) (hl : 0 ≤ l) (hlb : l ≤ 2*b) (hb : 0 ≤ b) (hd : α ≤ d/6)
    (hm : m ≤ α/E*t*l) : E*m ≤ d*b := by
  calc
    E*m ≤ E*(α/E*t*l) := mul_le_mul_of_nonneg_left hm hE.le
    _ = α*t*l := by field_simp
    _ ≤ α*3*l := by gcongr
    _ ≤ α*3*(2*b) := mul_le_mul_of_nonneg_left hlb (by positivity)
    _ = (6*α)*b := by ring
    _ ≤ d*b := mul_le_mul_of_nonneg_right (by linarith) hb

/-- The deterministic heavy *mass* is negligible even after the exponential cost
of its largest possible weight. -/
private theorem rare : ∀ ε : ℝ, 0 < ε → ∀ᶠ b in atTop, ∀ n, band b n →
    exp (RunNearCap.ncap R b) * WorldNear.fake R.world (pool R b) n WorldNear.hvy ≤ ε*b := by
  intro ε hε
  filter_upwards [(dyadic R).slabs, RunActiveGrid.dyadic_bounds R,
    NearScale.dyadic R.G R.world.layout ⟨R.world_P,R.world_hi⟩ R.geometry_budget zero_lt_one,
    (RunCaps.α_tendsto R).eventually_le_const (show 0 < ε/6 by positivity),
    eventually_gt_atTop 0] with b s hg hscale hα hb n hn
  have hhi : n < 2*2^b := by simpa only [pow_succ'] using hn.2
  obtain ⟨hp,ht⟩ := hg n hn.1 hhi
  obtain ⟨par,he⟩ := hscale n hn.1 hhi.le
  let E := exp (RunCaps.W R b)
  have hE : 0 < E := exp_pos _
  have ha := RunCaps.α_pos R b
  have hsmall := near_heavy R.world par hp (div_pos ha hE) (fun i j hij ↦ (ht i j hij).2)
  have hids := point_sums R hhi.le s
  rw [hids.2]
  apply heavy_transfer hE ha.le _ (band_log_pos hb hn).le (WorldNear.log_lt_twice_index hb hn)
    (Nat.cast_nonneg _) hα hsmall
  have ht₁ := abs_nonneg (Density.conv n / log n - 1)
  have ht₂ : 0 ≤ 8 / Real.sqrt (NearScale.k R.G (2^b)) := by positivity
  linarith only [he, ht₁, ht₂]

/-- Actual, almost-sure uniform logarithmic representation count for the near pairs. -/
theorem ae_estimate : ∀ᵐ ω ∂ R.world.μ, SmallBand (fun b n ↦
    (WorldNear.core R.world (pool R b) n ω : ℝ) - log n) :=
  ae_core_of_flat_rare R (flat R) (rare R)

end Erdos66.Balanced
