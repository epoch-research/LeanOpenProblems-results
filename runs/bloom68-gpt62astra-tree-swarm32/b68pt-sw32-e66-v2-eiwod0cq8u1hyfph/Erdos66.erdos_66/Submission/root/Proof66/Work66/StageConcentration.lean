import Submission.Proof66.Work66.ObservableTail
import Submission.Proof66.Work66.TailParam

/-! The categorical cell law satisfies all four stage-probability estimates once the
listed deterministic combinatorial and scale hypotheses hold. No independence between
targets or between the resulting exceptional events is required. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Layout
open MeasureTheory Filter Finset Real Asymptotics
open scoped E66 Topology
variable (L : Layout) (w : ℕ → ℝ)

/-- Uniformity over the near and intermediate stage-pair tests, respectively. -/
abbrev TailNear (F : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ j in atTop, ∀ i ∈ nearIdx j, ∀ n ∈ L.targets j, F i j n
abbrev TailFar (F : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ᶠ j in atTop, ∀ i ∈ L.farIdx j, ∀ n ∈ L.targets j, F i j n

abbrev ktail (j : ℕ) : ℕ := 2^(j - L.bot j)
abbrev ltail (j : ℕ) : ℝ := (8:ℝ)^(j - L.bot j + 1)
abbrev ctail (j : ℕ) : ℝ := exp (-((L.t j)^(3/5 : ℝ)))
abbrev qtail (j : ℕ) : ℝ := (j - L.bot j + 5 : ℕ)

lemma colCap_mono {i j : ℕ} {T : Finset (ℕ × ℕ)} {a b : ℝ} (h : L.ColCap w i j T a)
    (hle : a ≤ b) : L.ColCap w i j T b := fun g v ↦ (h g v).trans hle

lemma colCap_subset {i j : ℕ} {T T' : Finset (ℕ × ℕ)} {b : ℝ} (hw : ∀ a, 0 ≤ w a)
    (hs : T ⊆ T') (h : L.ColCap w i j T' b) : L.ColCap w i j T b := by
  classical
  intro g v
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hs) ?_).trans (h g v)
  exact fun q _ _ ↦ mul_nonneg (hw _) (Nat.cast_nonneg _)

lemma pairKernel_mono {i j h g : ℕ} {T T' : Finset (ℕ × ℕ)} (hs : T ⊆ T') (u : L.State i) (v : L.State j) :
    L.pairKernel i j T h g u v ≤ L.pairKernel i j T' h g u v :=
  Finset.card_le_card (Finset.filter_subset_filter _ hs)

private lemma all_near_of_evt {P : ℕ → Prop} (h : ∀ᶠ j in atTop, P j) :
    ∀ᶠ j in atTop, ∀ i ∈ nearIdx j, P i := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (N+4)] with j hj i hi
  have := (mem_Ico.1 hi).1
  apply hN
  omega

private lemma time_nonneg (j : ℕ) : 0 ≤ L.t j :=
  Real.log_nonneg (by exact_mod_cast L.M_pos j)

private lemma threshold_mono (f : L.Sample → ℝ) {u v : ℝ} (h : u ≤ v) :
    (L.law (L.enable w)).real {ω | v < f ω} ≤ (L.law (L.enable w)).real {ω | u < f ω} := by
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro ω hω
  exact h.trans_lt (show v < f ω from hω)

lemma eventually_good_mean (hw : ∀ a, 0 ≤ w a) (hclip : ∀ᶠ j in atTop, L.StageNoClip w j) :
    L.TailNear (fun i j n ↦ L.goodMass w i j n = ∫ ω, L.goodObs ω i j n ∂L.law (L.enable w)) := by
  filter_upwards [all_near_of_evt hclip,hclip] with j hi hj i hmem n hn
  exact L.goodMass_eq_integral w hw (hi i hmem) hj

/-- Uniform good-profile tail with an arbitrarily fixed positive relative tolerance. -/
theorem eventually_good_tail (hw : ∀ a, 0 ≤ w a) (hclip : ∀ᶠ j in atTop, L.StageNoClip w j)
    (hmean : L.TailNear (fun i j n ↦ L.goodMass w i j n ≤ 2*L.t j))
    (hker : L.TailNear (fun i j n ↦ ∀ h g u v, L.pairKernel i j (L.goodPairs i j n) h g u v ≤ 1))
    (hcol : L.TailNear (fun i j n ↦ L.ColCap w i j (L.goodPairs i j n) 1))
    {ε : ℝ} (hε : 0 < ε) : ∃ d > (0:ℝ), L.TailNear (fun i j n ↦
    (L.law (L.enable w)).real {ω | ε*L.t j < |L.goodObs ω i j n - L.goodMass w i j n|} ≤
      exp (-d * L.t j)) := by
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  let d := η^2/256
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [all_near_of_evt hclip,hclip,hmean,hker,hcol,
    L.tendsto_t.eventually_ge_atTop (log 4 / d)] with j hi hj hm hk hc hjt i hmem n hn
  have hdj : log 4 ≤ d*L.t j := by simpa only [mul_comm] using (div_le_iff₀ hd).1 hjt
  have habsorb : 4 ≤ exp (d*L.t j) := (log_le_iff_le_exp (by norm_num)).1 hdj
  have hij : i ≤ j := by have := (mem_Ico.1 hmem).2; omega
  calc (L.law (L.enable w)).real {ω | ε*L.t j < |L.goodObs ω i j n-L.goodMass w i j n|}
          ≤ (L.law (L.enable w)).real {ω | η*L.t j < |L.goodObs ω i j n-L.goodMass w i j n|} :=
            L.threshold_mono w _ (mul_le_mul_of_nonneg_right (min_le_left ..) (L.time_nonneg _))
       _ ≤ 4*exp (-(η^2*L.t j)/128) := L.goodObs_bound w hw (hi i hmem) hj hij hη (min_le_right ..)
          (hm i hmem n hn) (hk i hmem n hn) (hc i hmem n hn)
       _ ≤ exp (d*L.t j)*exp (-(η^2*L.t j)/128) := by gcongr
       _ = _ := by rw [← exp_add]; congr 1; dsimp [d]; ring

/-- Sparse, exceptional charts, union-boundable even over every raw target. -/
theorem eventually_bad_tail (hw : ∀ a, 0 ≤ w a)
    (hl : Tendsto L.ltail atTop atTop)
    (hlittle : (fun j ↦ (2:ℝ)^(j-L.bot j)) =o[atTop] L.ltail)
    (hlT : ∀ᶠ j in atTop, L.ltail j ≤ (L.t j)^(3/5:ℝ))
    (hmean : L.TailNear (fun i j n ↦ L.badMass w i j n ≤ exp (-2 * L.ltail j) * L.t j))
    (hker : L.TailNear (fun i j n ↦ ∀ h g u v, L.pairKernel i j (L.badPairs i j n) h g u v ≤ L.ktail j))
    (hcol : L.TailNear (fun i j n ↦ L.ColCap w i j (L.badPairs i j n) (L.ctail j)))
    {ε : ℝ} (hε : 0<ε) : L.TailNear (fun i j n ↦
    (L.law (L.enable w)).real {ω | ε*L.t j < L.badObs ω i j n} ≤ exp (-4 * L.t j)) := by
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have hh := E66.TailParam.eventually_near_threeFifths L.tendsto_t hl
    (Eventually.of_forall (fun j ↦ one_le_pow₀ (by norm_num : 1≤(2:ℝ)))) hη (min_le_right ..) hlittle hlT
  filter_upwards [hh,hmean,hker,hcol] with j hj hm hk hc i hi n hn
  obtain ⟨hβ,hsm,hlog,hscale,hgain,ht⟩ := hj
  have heq : exp (-L.ltail j)^2 = exp (-2*L.ltail j) := by
    rw [sq, ← exp_add]; congr 1; ring
  have hm' := hm i hi n hn
  rw [← heq] at hm'
  have hij : i ≤ j := by have := (mem_Ico.1 hi).2; omega
  have hsc : η * L.ctail j ≤ exp (-L.ltail j)*(2*L.ktail j) := by simpa [ktail] using hscale
  have hga : 80 * L.ktail j ≤ η*log (η/(exp (-L.ltail j))^2) := by simpa [ktail] using hgain
  have H := L.badObs_bound w hw hij ht hm' hη (min_le_right ..) hβ hsm hlog (exp_pos _) (by positivity : 0<L.ktail j)
    hsc hga (hk i hi n hn) (hc i hi n hn)
  exact (L.threshold_mono w _ (mul_le_mul_of_nonneg_right (min_le_left ..) (L.time_nonneg _))).trans
    (by simpa only [neg_mul] using H)

/-- Intermediate pairs are tested with an allowance divided among all older stages. -/
theorem eventually_mid_tail (hw : ∀ a, 0 ≤ w a)
    (hlittle : (fun j ↦ (2:ℝ)^(j-L.bot j)*L.qtail j) =o[atTop] (fun j ↦ (L.t j)^(3/5:ℝ)))
    (hker : L.TailFar (fun i j n ↦ i < j → ∀ h g u v, L.pairKernel i j (L.midPairs i j n) h g u v ≤ L.ktail j))
    (hcol : L.TailFar (fun i j n ↦ i < j → L.ColCap w i j (L.midPairs i j n) (L.ctail j)))
    {ε : ℝ} (hε : 0<ε) : L.TailFar (fun i j n ↦
    (L.law (L.enable w)).real {ω | ε*L.t j/L.qtail j < L.midObs ω i j n} ≤ exp (-4 * L.t j)) := by
  have hq : ∀ᶠ j in atTop, 1 ≤ L.qtail j := Eventually.of_forall (fun j ↦ by
    change 1 ≤ ((j-L.bot j+5:ℕ):ℝ); exact_mod_cast (by omega : 1 ≤ j-L.bot j+5))
  have hh := E66.TailParam.eventually_mid_threeFifths L.tendsto_t
    (Eventually.of_forall (fun j ↦ one_le_pow₀ (by norm_num : 1≤(2:ℝ)))) hq hε hlittle
  filter_upwards [hh,hker,hcol] with j hj hk hc i hi n hn
  obtain ⟨hz,hz',hgain⟩ := hj
  classical
  by_cases hij : i<j
  · have hga : 8*(L.ktail j:ℝ)*L.t j ≤ ε*L.t j/L.qtail j*(log ((ε*L.t j/L.qtail j)/(2*L.ctail j))-1) := by
      simpa [ktail] using hgain
    simpa only [neg_mul] using L.midObs_bound w hw (exp_pos _) (by positivity : 0<L.ktail j) hz' hga
      (hk i hi n hn hij) (hc i hi n hn hij)
  · have hnot : ¬ ε*L.t j/L.qtail j<0 := by linarith
    simp only [qtail, Nat.cast_add, Nat.cast_ofNat] at hnot
    simp [midObs,midPairs,hij,chosen,hnot,(exp_pos _).le]

end E66.Layout
