import Submission.CapDistance
import Submission.CapHelpers
import Submission.CapMoments
import Submission.CapQuotientLimit

/-!
# Stability at a fixed cap

The three local estimates (`high`, `openMass`, and the prescribed-helpers estimate)
force an actual, full uniform-blowup subgraph at any sequence of near-peak orders.
All limits here refer to ordinary finite graphs; no regularity or field model of
these graphs is assumed.
-/

open SimpleGraph Filter Topology Finset
open scoped Classical

namespace Cap713.Stability
open Stats

variable {t : ℕ}

private lemma avg_le {n : ℕ} (hn : 0 < n) {f : Fin n → Fin n → ℝ} {C : ℝ}
    (h : ∀ x y, f x y ≤ C) : avg2 f ≤ C := by
  rw [avg2, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _x : Fin n, ∑ _y : Fin n, C := sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ h x y
    _ = _ := by simp; ring

private lemma exists_ultralimit {ι : Type*} (U : Ultrafilter ι) (f : ι → ℝ) (C : ℝ)
    (h : ∀ᶠ i in (U : Filter ι), f i ∈ Set.Icc 0 C) : ∃ a, Tendsto f U (𝓝 a) := by
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map f) h
  exact ⟨a,ha⟩

private lemma tendsto_zero_of_upper {ι : Type*} {F : Filter ι} {f : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (hu : ∀ r > (0 : ℝ), ∀ᶠ i in F, f i ≤ r) : Tendsto f F (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ .of_forall (fun i ↦ ha.trans_le (h₀ i)),?_⟩
  intro a ha
  obtain ⟨s,hs,ha'⟩ := exists_between ha
  exact (hu s hs).mono fun _ hi ↦ hi.trans_lt ha'

private theorem concentrated_of_limits {ι : Type*} {F : Filter ι} [F.NeBot]
    {N : ι → ℕ} (ht : 100000 ≤ t) (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (hpeak : ∀ c < Real.sqrt t, ∀ᶠ i in F, c ≤ edgeRatio (G i))
    (hbar : ∀ ε > 0, ∀ᶠ i in F, high t (G i) ≤ 16*low (G i) + ε)
    (hop : Tendsto (fun i ↦ openMass t (G i)) F (𝓝 0))
    (hh : ∀ a b : (i : ι) → Fin (N i) → Fin (N i),
      Tendsto (fun i ↦ helperMass t (G i) (a i) (b i)) F (𝓝 0))
    {u b z : ℝ} (hdef : Tendsto (fun i ↦ deficit t (G i)) F (𝓝 u))
    (hbad : Tendsto (fun i ↦ bad t (G i)) F (𝓝 b)) (hsur : Tendsto (fun i ↦ surplusOne t (G i)) F (𝓝 z)) :
    Tendsto (fun i ↦ varDeg t (G i)) F (𝓝 0) ∧ Tendsto (fun i ↦ wd (G i) (· ≠ t)) F (𝓝 0) ∧
      Tendsto (fun i ↦ distMass t (G i)) F (𝓝 0) := by
  have h := Moments.moment_bounds G hn ht hpeak hbar hdef hbad hsur
  have hDM := limsup_distMass_le_21 G (hn.eventually_gt_atTop 0) ht hdef hsur hop h.huz h.hL
  let K := (8*(u+1) + (4+4/(t:ℝ))*(z+1) + 2*(4*z+1))/(t:ℝ) + 4*1
  have hupp : ∀ᶠ i in F, distMass t (G i) ≤ K := by
    filter_upwards [hn.eventually_gt_atTop 0, h.hL (4*z+1) (by linarith),
      hdef.eventually_le_const (show u < u+1 by linarith), hsur.eventually_le_const (show z < z+1 by linarith),
      hop.eventually_le_const (show (0:ℝ) < 1 by norm_num)] with i hn' hL hu hz hO
    apply (distMass_le hn' (by omega) (G i)).trans
    dsimp only [K]
    gcongr
  have hM (r : ℝ) (hr : 21*z/t < r) : ∀ᶠ i in F, distMass t (G i) ≤ r :=
    (eventually_lt_of_limsup_lt (hDM.trans_lt hr) (isBoundedUnder_of_eventually_le hupp)).mono
      fun _ hi ↦ hi.le
  have hineq := Helpers.limit_surplusOne_le G hn ht hdef hbad hsur h.hV h.hW h.hL hM hh
  have habs := Helpers.contraction_coeff ht h.hb0 h.hb1 h.hz0 h.hz1 h.hbsq
  have hz : z = 0 := by linarith [h.hz0]
  refine ⟨tendsto_zero_of_upper (fun i ↦ by unfold varDeg; positivity) ?_,h.hwd hz,
    tendsto_zero_of_upper (fun i ↦ by unfold distMass wedge avg2 Stats.dist Stats.diam; positivity) ?_⟩
  · simpa [hz] using h.hV
  · simpa [hz] using hM

/-- No subsequence hypotheses in the contraction. Each ultrafilter limit of the bounded
codegree statistics must give zero defect, by the same numerical contraction. -/
theorem concentrated {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    (ht : 100000 ≤ t) (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (hpeak : ∀ c < Real.sqrt t, ∀ᶠ i in F, c ≤ edgeRatio (G i))
    (hbar : ∀ ε > 0, ∀ᶠ i in F, high t (G i) ≤ 16*low (G i) + ε)
    (hop : Tendsto (fun i ↦ openMass t (G i)) F (𝓝 0))
    (hh : ∀ a b : (i : ι) → Fin (N i) → Fin (N i),
      Tendsto (fun i ↦ helperMass t (G i) (a i) (b i)) F (𝓝 0)) :
    Tendsto (fun i ↦ varDeg t (G i)) F (𝓝 0) ∧ Tendsto (fun i ↦ wd (G i) (· ≠ t)) F (𝓝 0) ∧
      Tendsto (fun i ↦ distMass t (G i)) F (𝓝 0) := by
  have allU (U : Ultrafilter ι) (hU : ↑U ≤ F) :
      Tendsto (fun i ↦ varDeg t (G i)) U (𝓝 0) ∧ Tendsto (fun i ↦ wd (G i) (· ≠ t)) U (𝓝 0) ∧
        Tendsto (fun i ↦ distMass t (G i)) U (𝓝 0) := by
    have hnU := hn.mono_left hU
    have hpos := hnU.eventually_gt_atTop 0
    obtain ⟨u,hu⟩ := exists_ultralimit U (fun i ↦ deficit t (G i)) t (hpos.mono fun i hi ↦
      ⟨by unfold deficit avg2; positivity, avg_le hi (fun _ _ ↦ by exact_mod_cast Nat.sub_le _ _)⟩)
    obtain ⟨b,hb⟩ := exists_ultralimit U (fun i ↦ bad t (G i)) 1 (hpos.mono fun i hi ↦
      ⟨by unfold bad avg2; positivity, avg_le hi (fun _ _ ↦ by split <;> norm_num)⟩)
    obtain ⟨z,hz⟩ := exists_ultralimit U (fun i ↦ surplusOne t (G i)) 1 (hpos.mono fun i hi ↦
      ⟨by unfold surplusOne avg2; positivity, avg_le hi (fun _ _ ↦ by split <;> norm_num)⟩)
    exact concentrated_of_limits ht G hnU (fun c hc ↦ (hpeak c hc).filter_mono hU)
      (fun ε hε ↦ (hbar ε hε).filter_mono hU) (hop.mono_left hU)
      (fun a b ↦ (hh a b).mono_left hU) hu hb hz
  exact ⟨(tendsto_iff_ultrafilter ..).mpr fun U hU ↦ (allU U hU).1,
    (tendsto_iff_ultrafilter ..).mpr fun U hU ↦ (allU U hU).2.1,
    (tendsto_iff_ultrafilter ..).mpr fun U hU ↦ (allU U hU).2.2⟩

/-- Fixed-cap extraction. The graph on the quotient indices accounts for almost all the
normalized edges and each of its edges lifts to an entire full `t × t` matrix in `G`. -/
theorem exists_full_quotient {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    (ht : 100000 ≤ t) (G : (i : ι) → Graph (N i)) (hn : Tendsto N F atTop)
    (hpeak : ∀ c < Real.sqrt t, ∀ᶠ i in F, c ≤ edgeRatio (G i))
    (hbar : ∀ ε > 0, ∀ᶠ i in F, high t (G i) ≤ 16*low (G i) + ε)
    (hop : Tendsto (fun i ↦ openMass t (G i)) F (𝓝 0))
    (hh : ∀ a b : (i : ι) → Fin (N i) → Fin (N i),
      Tendsto (fun i ↦ helperMass t (G i) (a i) (b i)) F (𝓝 0)) :
    ∃ (m : ι → ℕ) (Y : (i : ι) → Graph (m i)) (f : (i : ι) → Fin (m i) × Fin t ↪ Fin (N i)),
      (∀ i x y, (Y i).Adj x y → ∀ a b, (G i).Adj (f i (x,a)) (f i (y,b))) ∧
      Tendsto m F atTop ∧ Tendsto (fun i ↦ (m i : ℝ) * t / N i) F (𝓝 1) ∧
      ∀ c < (1 : ℝ), ∀ᶠ i in F, c ≤ edgeRatio (Y i) := by
  obtain ⟨hv,hw,hd⟩ := concentrated ht G hn hpeak hbar hop hh
  exact QuotientLimit.exists_quotient_tendsto (by omega) G hn hv hw hd hpeak

end Cap713.Stability
