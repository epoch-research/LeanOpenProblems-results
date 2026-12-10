import Mathlib
/-! Density points and rotations for a measurable unit-avoiding set. -/
noncomputable section
open Set Filter Metric MeasureTheory Topology
open scoped ENNReal Pointwise
namespace HN.DensityShell

def radius (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
@[simp] lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity
lemma radius_le_one (n : ℕ) : radius n ≤ 1 := by
  unfold radius; apply (div_le_iff₀ (by positivity)).2; simp
lemma radius_tendsto : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma radius_tendsto_pos : Tendsto radius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨radius_tendsto,.of_forall radius_pos⟩

def frac (s : Set ℂ) (r : ℝ) (x : ℂ) : ℝ := volume.real (s ∩ ball x r) / volume.real (ball (0:ℂ) r)
def full (s : Set ℂ) (x : ℂ) : Prop := Tendsto (fun n ↦ frac s (radius n) x) atTop (𝓝 1)
def absent (s : Set ℂ) (x : ℂ) : Prop := Tendsto (fun n ↦ frac s (radius n) x) atTop (𝓝 0)
def nearFull (s : Set ℂ) (x : ℂ) : Prop := ∀ k N : ℕ, ∃ n ≥ N, 1-radius k < frac s (radius n) x

lemma lower_measure_ball (μ : Measure ℂ) (s : Set ℂ) (r : ℝ) :
    LowerSemicontinuous (fun x ↦ μ (s ∩ ball x r)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  apply Metric.isOpen_iff.2
  intro x hx
  change y < μ (s ∩ ball x r) at hx
  let S : ℕ → Set ℂ := fun n ↦ s ∩ ball x (r-radius n)
  have hm : Monotone S := by
    intro i j hij
    apply inter_subset_inter_right
    apply ball_subset_ball
    apply sub_le_sub_left
    exact Nat.one_div_le_one_div hij
  have hu : (⋃ n, S n) = s ∩ ball x r := by
    ext z
    simp only [S, mem_iUnion, mem_inter_iff, mem_ball]
    constructor
    · rintro ⟨i,hi,hi'⟩; exact ⟨hi, by linarith [radius_pos i]⟩
    · rintro ⟨hz,hd⟩
      obtain ⟨i,hi⟩ := (radius_tendsto.eventually_lt_const (show 0 < r-dist z x by linarith)).exists
      exact ⟨i,hz,by linarith⟩
  rw [←hu,hm.measure_iUnion,lt_iSup_iff] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨radius i, radius_pos _, fun z hz ↦ hi.trans_le (measure_mono ?_)⟩
  apply inter_subset_inter_right
  apply ball_subset_ball'
  rw [dist_comm]
  have := Metric.mem_ball.mp hz
  linarith

lemma ball_vol_real_pos {r : ℝ} (hr : 0<r) : 0 < volume.real (ball (0:ℂ) r) :=
  ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne

lemma vol_ball_center (x : ℂ) {r : ℝ} (hr : 0≤r) :
    volume (ball x r) = volume (ball (0:ℂ) r) := by rw [volume.addHaar_ball x hr, volume.addHaar_ball 0 hr]
lemma lower_frac (s : Set ℂ) {r : ℝ} (hr : 0<r) : LowerSemicontinuous (frac s r) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro b
  by_cases hb : b<0
  · have h : frac s r ⁻¹' Ioi b = univ := by
      ext x; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      apply lt_of_lt_of_le hb
      exact div_nonneg (by positivity) (by positivity)
    rw [h]; exact isOpen_univ
  · rw [not_lt] at hb
    let d := volume.real (ball (0:ℂ) r)
    have Hd : 0<d := ball_vol_real_pos hr
    have h : frac s r ⁻¹' Ioi b = (fun x ↦ volume (s ∩ ball x r)) ⁻¹' Ioi (.ofReal (b*d)) := by
      ext x
      change b < volume.real (s ∩ ball x r)/d ↔ _
      rw [lt_div_iff₀ Hd]
      exact (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hb Hd.le) (measure_lt_top_of_subset inter_subset_right measure_ball_lt_top.ne).ne).symm
    rw [h]
    exact (lowerSemicontinuous_iff_isOpen_preimage.1 (lower_measure_ball volume s r)) _

lemma measurableSet_full (s : Set ℂ) : MeasurableSet {x | full s x} :=
  measurableSet_tendsto (hf := fun i => (lower_frac s (radius_pos i)).measurable) (𝓝 1)
lemma measurableSet_absent (s : Set ℂ) : MeasurableSet {x | absent s x} :=
  measurableSet_tendsto (hf := fun i => (lower_frac s (radius_pos i)).measurable) (𝓝 0)

lemma ball_ae_closed (x : ℂ) (r : ℝ) : ball x r =ᵐ[volume] closedBall x r := by
  have h : ∀ᵐ z : ℂ ∂volume, z ∉ sphere x r := by
    rw [ae_iff]; convert volume.addHaar_sphere x r using 2; ext z; simp only [Set.mem_ofPred_eq,not_not]
  filter_upwards [h] with z hz
  simp only [mem_sphere] at hz
  exact propext (lt_iff_le_and_ne.trans (and_iff_left hz))

lemma ae_full (s : Set ℂ) : ∀ᵐ x ∂volume.restrict s, full s x := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume s] with x hx
  have H := (ENNReal.tendsto_toReal (a:=1) (by simp)).comp (hx.comp radius_tendsto_pos)
  simpa only [full, frac, measureReal_def, Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one,
    ← measure_congr ((Filter.EventuallyEq.rfl (f:=s)).inter (ball_ae_closed x _)),
    ← measure_congr (ball_ae_closed x _), vol_ball_center x (radius_pos _).le] using H

lemma nearFull_of_full {s : Set ℂ} {x : ℂ} (hx : full s x) : nearFull s x := by
  intro k N
  exact ((eventually_ge_atTop N).and (Filter.Tendsto.eventually_const_lt (sub_lt_self _ (radius_pos k)) hx)).exists

lemma residual_nearFull {s U : Set ℂ} (hU : IsOpen U)
    (hpos : ∀ (V : Set ℂ), IsOpen V → V.Nonempty → V ⊆ U → 0 < volume (s ∩ V)) :
    {x : U | nearFull s x.val} ∈ residual U := by
  let V (k N : ℕ) : Set U := ⋃ n ≥ N, {x | 1-radius k < frac s (radius n) x.val}
  have op (k N : ℕ) : IsOpen (V k N) := by
    apply isOpen_iUnion; intro n; apply isOpen_iUnion; intro _
    exact ((lowerSemicontinuous_iff_isOpen_preimage.1 (lower_frac s (radius_pos n))) _).preimage continuous_subtype_val
  have d (k N : ℕ) : Dense (V k N) := by
    rw [dense_iff_inter_open]
    intro W hW nhW
    let Y := ((↑) : U → ℂ) '' W
    have hY : IsOpen Y := hU.isOpenMap_subtype_val _ hW
    have hv := hpos Y hY (nhW.image _) (by rintro p ⟨y,_,rfl⟩; exact y.2)
    have hex : ∃ z ∈ Y, full s z := by
      by_contra! hn
      have hpz : (volume.restrict s) Y = 0 := by
        apply measure_mono_null (t := {x | ¬ full s x}) hn
        exact (ae_iff.mp (ae_full s))
      rw [Measure.restrict_apply hY.measurableSet, inter_comm] at hpz
      exact hv.ne' hpz
    obtain ⟨z,⟨x,hx,rfl⟩,hf⟩ := hex
    obtain ⟨n,hn,hn'⟩ := nearFull_of_full hf k N
    exact ⟨x,hx,mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨hn,hn'⟩⟩⟩
  have H : (⋂ k, ⋂ N, V k N) ∈ residual U := by
    apply countable_iInter_mem.mpr; intro k
    apply countable_iInter_mem.mpr; intro N
    exact residual_of_dense_open (op k N) (d k N)
  convert H using 1
  ext x; simp [nearFull,V]

def Independent (s : Set ℂ) : Prop := ∀ ⦃x y⦄, x ∈ s → y ∈ s → ‖x-y‖ ≠ 1

lemma sum_frac_le {s : Set ℂ} (hs : MeasurableSet s) (hin : Independent s)
    {x y : ℂ} (hxy : ‖x-y‖=1) {r : ℝ} (hr : 0<r) :
    frac s r x + frac s r y ≤ 1 := by
  let Y (p : ℂ) := (fun z ↦ p+z) ⁻¹' s ∩ ball (0:ℂ) r
  have hm (p : ℂ) : MeasurableSet (Y p) := (hs.preimage (measurable_const.add measurable_id)).inter measurableSet_ball
  have hi (p : ℂ) : Y p ⊆ ball (0:ℂ) r := inter_subset_right
  have htrans (p : ℂ) : volume.real (s ∩ ball p r) = volume.real (Y p) := by
    apply congrArg ENNReal.toReal
    rw [← measure_preimage_add volume p (s ∩ ball p r)]
    congr 1
    ext a; simp [Y,Metric.mem_ball,dist_eq_norm]
  have hd : Disjoint (Y x) (Y y) := by
    rw [Set.disjoint_left]; intro a ha hb
    exact hin ha.1 hb.1 (by simpa only [add_sub_add_right_eq_sub] using hxy)
  have hsum := measureReal_union (μ:=volume) hd (hm y) (measure_lt_top_of_subset (hi _) measure_ball_lt_top.ne).ne (measure_lt_top_of_subset (hi _) measure_ball_lt_top.ne).ne
  have hle := measureReal_mono (μ:=volume) (union_subset (hi x) (hi y)) measure_ball_lt_top.ne
  unfold frac; rw [←add_div,htrans x,htrans y, ←hsum]
  exact (div_le_one (ball_vol_real_pos hr)).2 hle

lemma absent_of_full {s : Set ℂ} (hs : MeasurableSet s) (hin : Independent s)
    {x y : ℂ} (hxy : ‖x-y‖=1) (hf : full s x) : absent s y := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ ↦ (0:ℝ)) (h:=fun n ↦ 1-frac s (radius n) x)
  · exact tendsto_const_nhds
  · simpa [sub_self] using (tendsto_const_nhds (x:=1) |>.sub hf)
  · exact .of_forall (fun n ↦ div_nonneg (by positivity) (by positivity))
  · exact .of_forall (fun n ↦ by linarith [sum_frac_le hs hin hxy (radius_pos n)])
end HN.DensityShell
