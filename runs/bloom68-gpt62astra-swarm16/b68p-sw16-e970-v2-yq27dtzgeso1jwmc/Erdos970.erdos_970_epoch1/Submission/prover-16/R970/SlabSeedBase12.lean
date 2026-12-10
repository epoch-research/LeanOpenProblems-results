import Submission.R970.SlabDefs12

/-! # The physical first pair

Write `k = log Q`. The first pair is chosen *before* the regular lower flow,
from two disjoint ordinary prime-log bands. All Mertens and tilt thresholds
in this file are absolute.
-/
namespace Slab12.Seeding
open Finset Real Filter MarkedBox12 Forced12 Flow6 LowerFlow12
open scoped Classical
noncomputable section

def firstBand (k : ℝ) := band ((811/1000)*k) ((818/1000)*k)
def secondBand (k : ℝ) := band ((824/1000)*k) ((831/1000)*k)
def seeds (k : ℝ) := firstBand k ×ˢ secondBand k

structure ReadySeed (k : ℝ) : Prop where
  pos : 0 < k
  width : 4*actualC ≤ (7/1000)*k
  threshold_le : threshold actualC ≤ (824/1000)*k
  room : log 2 ≤ k/10

lemma eventually_readySeed : ∀ᶠ k : ℝ in atTop, ReadySeed k := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (1000*actualC),
    eventually_ge_atTop (2*threshold actualC), eventually_ge_atTop (10*log 2)] with k hk hC ht h2
  exact ⟨hk, by linarith only [hk,hC], by linarith only [hk,ht], by linarith only [h2]⟩

/-- First Mertens pays an absolute reciprocal mass in *each* seed band. -/
lemma seed_masses {k : ℝ} (h : ReadySeed k) :
    1/250 ≤ harmonic (firstBand k) ∧ 1/250 ≤ harmonic (secondBand k) := by
  have m₁ := broad_band_mass_lower (a:=811/1000) (b:=818/1000) actualC_error
    (by norm_num) (by norm_num) h.pos (by linarith only [h.width])
  have m₂ := broad_band_mass_lower (a:=824/1000) (b:=831/1000) actualC_error
    (by norm_num) (by norm_num) h.pos (by linarith only [h.width])
  change _ ≤ ∑ p ∈ firstBand k, 1/(p:ℝ) ∧ _ ≤ ∑ p ∈ secondBand k, 1/(p:ℝ)
  simp only [one_div] at *
  exact ⟨le_trans (by norm_num : (250:ℝ)⁻¹ ≤ ((818/1000)-(811/1000))/(2*(818/1000))) m₁,
    le_trans (by norm_num : (250:ℝ)⁻¹ ≤ ((831/1000)-(824/1000))/(2*(831/1000))) m₂⟩

/-- The state after this *particular* physical first step. -/
structure Entry (B : Config) (k : ℝ) (e : Forced12.Pair) where
  state : Reg actualC
  step : e ∈ choices B.Y₀ ((4/5)*k)
  height : state.Y = B.Y₀ + ell e.1 + ell e.2
  lastLog : state.t = ell e.2
  height_le : state.Y ≤ 3*k
  credit : k ≤ actualFlow.phi state

/-- No regularity is imposed at `(B.Y₀, (4/5)*k)`. It is the child that is regular. -/
def entry {B : Config} {k : ℝ} (h : ReadySeed k) (h₀ : B.Y₀ = k-log 2)
    {e : Forced12.Pair} (he : e ∈ seeds k) : Entry B k e := by
  obtain ⟨hp,hq⟩ := mem_product.mp he
  obtain ⟨pp,pl,pu⟩ := mem_band.mp hp
  obtain ⟨qp,ql,qu⟩ := mem_band.mp hq
  have h₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have had : e ∈ choices B.Y₀ ((4/5)*k) := mem_choices.mpr
    ⟨mem_band.mpr ⟨pp, by linarith only [pl,h.pos], by linarith only [pu,h₀,h.room,h.pos]⟩,
     mem_band.mpr ⟨qp, by linarith only [pu,ql,h.pos], by linarith only [qu,pl,h₀,h.room,h.pos]⟩⟩
  let x : Reg actualC := ⟨B.Y₀ + ell e.1 + ell e.2, ell e.2, h.threshold_le.trans ql.le,
    by linarith only [qu,pl,h₀,h.room,h.pos]⟩
  refine ⟨x, had, rfl, rfl, ?_, ?_⟩
  · change B.Y₀ + ell e.1 + ell e.2 ≤ 3*k
    linarith only [h₀,pu,qu,h₂,h.pos]
  · have ht : x.Y/2 ≤ actualFlow.phi x :=
      endpoint_tilt actualC_nn actualC_error x (w:=[]) trivial
    apply le_trans _ ht
    change k ≤ (B.Y₀ + ell e.1 + ell e.2)/2
    linarith only [h₀,h.room,pl,ql,h.pos]

lemma initial_height {B : Config} {s H : ℕ} {Cg Q : ℝ} (h : Dims B s H Cg Q) (hQ : 0 < Q) :
    B.Y₀ = log Q-log 2 := by
  have hH : 0 < (H:ℝ) := Nat.cast_pos.mpr (h.level ▸ B.hD)
  rw [Config.Y₀, h.level, h.axis, show (H:ℝ)/(4*((H:ℝ)/(2*Q))) = Q/2 by field_simp; norm_num,
    log_div hQ.ne' (by norm_num)]

lemma logH_tendsto : Tendsto (fun H : ℕ => log (H:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The threshold is uniform over the full allowed real `Q`-range. -/
lemma eventually_slab {A : ℝ} (hA : 1 ≤ A) : ∀ᶠ H : ℕ in atTop,
    0 < log (H:ℝ) ∧ ∀ Q : ℝ, (log (H:ℝ))^A ≤ Q → Q ≤ (log (H:ℝ))^(2*A) →
      0 < Q ∧ ReadySeed (log Q) ∧ log Q ≤ (2*A)*log (log (H:ℝ)) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp eventually_readySeed
  filter_upwards [logH_tendsto.eventually (eventually_gt_atTop (1:ℝ)),
    (tendsto_log_atTop.comp logH_tendsto).eventually (eventually_ge_atTop K)] with H hL hk
  change 1 < log (H:ℝ) at hL
  change K ≤ log (log (H:ℝ)) at hk
  have hp := zero_lt_one.trans hL
  refine ⟨hp,?_⟩
  intro Q hlo hhi
  have hpQ := (rpow_pos_of_pos hp A).trans_le hlo
  have hl := log_le_log (rpow_pos_of_pos hp A) hlo
  have hu := log_le_log hpQ hhi
  rw [log_rpow hp] at hl hu
  exact ⟨hpQ, hK _ (hk.trans ((le_mul_of_one_le_left (log_nonneg hL.le) hA).trans hl)), hu⟩

end
end Slab12.Seeding
