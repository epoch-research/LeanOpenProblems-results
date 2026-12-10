import Submission.Proof66.Work66.NearInputs
import Submission.Proof66.Work66.StageBaseline
import Submission.Proof66.Work66.EndpointEnvelope
import Submission.Proof66.Work66.BenchmarkUpper

/-! Deterministic annealed contribution of near stage pairs. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Filter Finset Erdos66Profile
open scoped Topology
namespace E66.Layout
variable (L : Layout)

lemma profileUpper : Nominal.Upper w 3 := Nominal.upper_of_binom_harmonic b h b_sq h_nonneg h_le_harmonic

lemma refMass_eq_base (i j n : ℕ) : refMass n (L.nearDomain i j n) = L.baseMass w i j n :=
  (L.sum_basePairs (fun x y=>w x*w y)).symm

lemma base_profile_limit (sc : L.ScaleControl) : Tendsto (fun n=>L.nearby (L.baseMass w) n/Real.log n) atTop (𝓝 (1/2:ℝ)) :=
  Baseline.tendsto_nearby_baseMass w_nonneg (by norm_num : (0:ℝ)≤3)
    (fun k => Nominal.upper_sqrt w profileUpper (by norm_num) (le_refl k)) sc.bigPeriod profile_limit

lemma base_profile_cap {i j n : ℕ} (hn : n∈L.targets j) (hi : i∈nearIdx j) : L.baseMass w i j n ≤ Real.log ((n:ℝ)+2)+3 := by
  have hp : 0<n := (L.M_pos (j+4)).trans_le (mem_Ico.mp hn).1
  apply (L.baseMass_le_sumConv n (mem_near_le hi) w_nonneg).trans
  apply ((profile_error n hp).2).trans
  exact add_le_add_left (Real.log_le_log (by exact_mod_cast hp : 0<(n:ℝ)) (by linarith : (n:ℝ)≤n+2)) _

def pointBound (j : ℕ) : ℝ := Nominal.pointCap 3 (L.t j) (L.M j) (L.N j)

lemma pointBound_nonneg (j : ℕ) : 0 ≤ L.pointBound j :=
  Nominal.pointCap_nonneg _ (Real.log_nonneg (by exact_mod_cast L.M_pos j)) _ _

lemma pointBound_on {i j n a : ℕ} (hij : i≤j) (hn : n∈L.targets j) (ha : a∈L.nearDomain i j n) (ht : Real.log ((n:ℝ)+2)≤2*L.t j) :
    w a*w (n-a) ≤ L.pointBound j :=
   Nominal.near_pair_envelope _ _ profileUpper profileUpper (by norm_num) w_nonneg
    (L.M_pos j) (L.M_pos (j+4)) (mem_Ico.mp hn).1 (L.nearDomain_heights hij ha).2.1 (L.nearDomain_ordered hij ha).le ht

lemma shortMass_le (i j n : ℕ) (hn : n∈L.targets j) (ht : Real.log ((n:ℝ)+2)≤2*L.t j) :
    refMass n (L.nearSmall i j n (L.cut j)) ≤ (72*Real.sqrt ((L.cut j:ℝ)/L.N j))*L.t j := by
  have hh : 2*L.cut j ≤ L.N j := (L.double_M_le (j+2)).trans (L.M_strictMono.monotone (by omega : j+2+1≤j+4))
  have h' := Nominal.nearSmall_subsum _ _ profileUpper profileUpper (by norm_num) w_nonneg (L.M_pos (j+4)) (mem_Ico.mp hn).1
      (hh.trans (mem_Ico.mp hn).1) (L.nearSmall i j n (L.cut j))
      (fun a ha=>(mem_Ico.mp ha).2.trans_le (min_le_right ..)) ht
  change _ ≤ (72*Real.sqrt ((L.cut j:ℝ)/L.M (j+4)))*L.t j
  unfold refMass; linarith only [h']

lemma eventual_pointBound (sc : L.ScaleControl) {ε : ℝ} (hε : 0<ε) : ∀ᶠ j in atTop, (L.M j:ℝ)*L.pointBound j ≤ ε*L.t j := by
  have hx : Tendsto (fun j=>36*Real.sqrt ((L.M j:ℝ)/L.N j)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp sc.bigPeriod).const_mul 36
  filter_upwards [hx.eventually_lt_const hε,L.tendsto_t.eventually_ge_atTop 0] with j hj ht
  rw [pointBound,Nominal.period_mul_pointCap (N:=L.N j) _ _ (L.M_pos j) (L.M_pos (j+4))]
  have := mul_le_mul_of_nonneg_right hj.le ht
  linarith

lemma eventual_short (sc : L.ScaleControl) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ j in atTop, ∀n∈L.targets j, ∀i∈nearIdx j, refMass n (L.nearSmall i j n (L.cut j)) ≤ ε*L.t j := by
  have hx : Tendsto (fun j=>72*Real.sqrt ((L.cut j:ℝ)/L.N j)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp sc.upper).const_mul 72
  filter_upwards [hx.eventually_lt_const hε,L.tendsto_t.eventually_ge_atTop 0,L.target_log_ratio sc (by norm_num : (0:ℝ)<1)] with j hj ht hlog n hn i hi
  have hl : Real.log ((n:ℝ)+2)≤2*L.t j := by linarith [hlog n hn]
  exact (L.shortMass_le i j n hn hl).trans (mul_le_mul_of_nonneg_right hj.le ht)

lemma refMass_three {i j n : ℕ} (hn : n∈L.targets j) (hi : i∈nearIdx j) (ht : 3≤L.t j) (hl : Real.log ((n:ℝ)+2)≤2*L.t j) :
    refMass n (L.nearDomain i j n) ≤ 3*L.t j := by
  rw [L.refMass_eq_base]; linarith only [L.base_profile_cap hn hi, ht, hl]

theorem rare_mass_eventually (sc : L.ScaleControl) (ch : L.ChartControl) :
    ∀ᶠ j in atTop, ∀ n∈L.targets j, ∀ i∈nearIdx j, L.badMass w i j n ≤ L.rareRate j * L.t j := by
  filter_upwards [ch.tags,ch.rare,L.tendsto_t.eventually_ge_atTop 3,L.target_log_ratio sc (by norm_num : (0:ℝ)<1),L.eventual_pointBound sc (by norm_num : (0:ℝ)<1)] with j ht hv h3 hlog hp n hn i hi
  have hl : Real.log ((n:ℝ)+2)≤2*L.t j := by linarith [hlog n hn]
  have hz := (L.rareRate_pos j).le
  have h := L.badMass_period (mem_near_le hi) (ht i hi).1 (ht i hi).2 (by positivity) (hv i hi n hn)
      (L.pointBound_nonneg j) (fun _ ha=>L.pointBound_on (mem_near_le hi) hn ha hl)
  have hc : refMass n (L.nearDomain i j n) + L.M j*L.pointBound j ≤ 4*L.t j := by linarith [L.refMass_three hn hi h3 hl]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hc (show 0≤36*(L.rareRate j/1000) by positivity)).trans
  nlinarith [mul_nonneg hz (show 0≤L.t j by linarith)]

theorem good_mass_close (sc : L.ScaleControl) (ch : L.ChartControl) (wide : Tendsto L.width atTop atTop) :
    ∀ ε>(0:ℝ), ∀ᶠ j in atTop, ∀n∈L.targets j, ∀i∈nearIdx j, |L.goodMass w i j n-L.baseMass w i j n| ≤ ε * L.t j := by
  intro ε hε
  let d := min (ε/1000) 1
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  filter_upwards [ch.tags,ch.full d hd,L.tendsto_t.eventually_ge_atTop 3,L.target_log_ratio sc (by norm_num : (0:ℝ)<1),
      L.eventual_pointBound sc hd,L.eventual_short sc hd,sc.lower.eventually_lt_const hd,
      (L.rareRate_tendsto wide).eventually_lt_const hd,L.rare_mass_eventually sc ch] with j ht hf h3 hlog hp hshort hlo hrare hbad n hn i hi
  have hl : Real.log ((n:ℝ)+2)≤2*L.t j := by linarith [hlog n hn]
  have ht0 : 0≤L.t j := by linarith
  have he := L.nearMass_error (mem_near_le hi) (ht i hi).1 (ht i hi).2 hd.le (min_le_right ..) (hf i hi n hn)
      (L.pointBound_nonneg j) (fun _ ha=>L.pointBound_on (mem_near_le hi) hn ha hl)
  have hp' := mul_le_mul (show 70*((L.M j:ℝ)/L.cut j)+d ≤ 71*d by linarith)
      (L.refMass_three hn hi h3 hl) (refMass_nonneg n _) (by positivity)
  have hb := L.abs_good_sub_le w_nonneg i j n (refMass n (L.nearDomain i j n))
  have hr := (hbad n hn i hi).trans (mul_le_mul_of_nonneg_right hrare.le ht0)
  rw [←L.refMass_eq_base]
  have c := mul_le_mul_of_nonneg_right (show d ≤ ε/1000 from min_le_left ..) ht0
  nlinarith only [he,hp',hb,hr,hshort n hn i hi,hp,c,mul_nonneg hd.le ht0]

/-- Deterministic near-stage requirements for the categorical sampling theorem. -/
theorem near_nominal_asymptotics {K : ℕ→ℕ} {X : ℕ→ℕ→ℝ} {R : ℕ→ℕ}
    (sc : L.ScaleControl) (N : L.NearInputs K X R) (wide : Tendsto L.width atTop atTop) :
    Tendsto (fun n=>L.nearby (L.goodMass w) n / Real.log n) atTop (𝓝 (1/2:ℝ)) ∧
    (∀ᶠ j in atTop, ∀n∈L.targets j, ∀i∈nearIdx j,L.goodMass w i j n ≤ 2*L.t j) ∧
    (∀ᶠ j in atTop, ∀n∈L.targets j, ∀i∈nearIdx j,L.badMass w i j n ≤ Real.exp (-2*(8:ℝ)^(j-L.bot j+1))*L.t j) := by
  have h := L.good_mass_close sc N.chartControl wide
  exact ⟨L.nearby_congr_limit h (L.base_profile_limit sc),L.uniform_two_of_congr sc h (fun _ _ hn _ hi=> L.base_profile_cap hn hi),L.rare_mass_eventually sc N.chartControl⟩
end E66.Layout
