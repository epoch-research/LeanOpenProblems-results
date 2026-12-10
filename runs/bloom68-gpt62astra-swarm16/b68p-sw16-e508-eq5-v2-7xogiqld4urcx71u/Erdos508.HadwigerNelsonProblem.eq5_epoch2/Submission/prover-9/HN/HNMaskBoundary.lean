import Submission.HN.HNMask9PoseAC
import Submission.HN.HNMaskThicken
import Submission.HN.HNMaskCircleLift

/-! # A proper-three binary two-sum model forces a null sign boundary

The nine-vertex pose family is `HNMask9Geometry.pose`. A putative positive-mass
intersection of the two angular essential supports gives a positive-mass family
of simultaneous *supported* opposite-sign requests for the eighteen analytic
summands. Angular support transfer turns those into actual opposite-sign requests.
All nine positions have absolutely continuous laws, so null exceptions in the given
three-colorable domain do not affect the contradiction.
-/
noncomputable section

namespace HNMaskBoundary
open MeasureTheory Set Filter HNMask9Geometry
open scoped Topology

private def F (b : ℝ → Bool) (i : Bool) : Set ℝ := {t | b t = i}
private def K (b : ℝ → Bool) (i : Bool) : Set ℝ := (volume.restrict (F b i)).support
private def B (b : ℝ → Bool) : Set ℝ := K b true ∩ K b false

private theorem measF {b : ℝ → Bool} (hb : Measurable b) (i : Bool) : MeasurableSet (F b i) :=
  measurableSet_eq_fun hb measurable_const

private theorem both {b : ℝ → Bool} {z : ℝ} (hz : z ∈ B b) (i : Bool) : z ∈ K b i := by
  cases i
  · exact hz.2
  · exact hz.1

private theorem shiftB {b : ℝ → Bool} (hb : Measurable b) {d : ℝ} (g : Bool → Bool)
    (hg : Function.Surjective g) (hs : ∀ t, b (t+d) = g (b t)) {z : ℝ} (hz : z ∈ B b) : z+d ∈ B b := by
  have step (i : Bool) : z+d ∈ K b i := by
    obtain ⟨j,rfl⟩ := hg i
    apply (Measure.mem_support_iff_forall _).2
    intro V hV
    have hpre := (continuous_id.add_const d).continuousAt (x := z) hV
    have hp := (Measure.mem_support_iff_forall _).1 (both hz j) _ hpre
    rw [Measure.restrict_apply' (measF hb j)] at hp
    rw [Measure.restrict_apply' (measF hb (g j)), ← measure_preimage_add_right (μ := (volume : Measure ℝ)) d]
    refine hp.trans_le (measure_mono ?_)
    rintro t ⟨ht, hj⟩
    exact ⟨ht, (hs t).trans (congrArg g hj)⟩
  exact ⟨step true,step false⟩

private theorem shift_ray {b : ℝ → Bool} (hb : Measurable b) (hper : Function.Periodic b (2*Real.pi))
    (hflip : ∀ t, b (t+Real.pi/3) = !(b t)) {d : ℝ} {k : ℕ} (h : ang d = R^k)
    {z : ℝ} (hz : z ∈ B b) : z+d ∈ B b := by
  obtain ⟨m,rfl⟩ := angle_of_ray h
  have hnat (n : ℕ) : z+n*(Real.pi/3) ∈ B b := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact shiftB hb Bool.not (fun i ↦ ⟨!i,by simp⟩) hflip ih
  rw [← add_assoc]
  exact shiftB hb id Function.surjective_id (hper.int_mul m) (hnat k)

private theorem ae_own {b : ℝ → Bool} (hb : Measurable b) (i : Bool) :
    ∀ᵐ t ∂volume, b t = i → t ∈ K b i := by
  have h : ∀ᵐ t ∂volume.restrict (F b i), t ∈ K b i :=
    Measure.support_mem_ae (μ := (volume : Measure ℝ).restrict (F b i))
  exact (ae_restrict_iff' (p := fun t ↦ t ∈ K b i) (measF hb i)).1 h

private def req (s : Fin 9 → Bool) (a : PhaseIdx) : Bool := if a.2 then s a.1 else !(s a.1)

private theorem center_flip {b : ℝ → Bool} (hflip : ∀ t, b (t+Real.pi/3) = !(b t)) (θ : ℝ) :
    b (θ + phi (0,true) 0) = !(b (θ + phi (0,false) 0)) := by
  have e : θ + phi (0,true) 0 = θ + phi (0,false) 0 + Real.pi/3 + Real.pi/3 + Real.pi/3 := by
    linarith [center_phase_diff]
  rw [e,hflip,hflip,hflip]; simp

private theorem seed {b : ℝ → Bool} (hb : Measurable b) (hper : Function.Periodic b (2*Real.pi))
    (hflip : ∀ t, b (t+Real.pi/3) = !(b t)) (hpos : volume (B b) ≠ 0) :
    ∃ s : Fin 9 → Bool, 0 < volume {θ : ℝ | ∀ a : PhaseIdx, θ + phi a 0 ∈ K b (req s a)} := by
  classical
  let event (s : Fin 9 → Bool) := {θ : ℝ | ∀ a : PhaseIdx, θ + phi a 0 ∈ K b (req s a)}
  have hown : ∀ᵐ θ ∂volume, ∀ a : PhaseIdx, ∀ i : Bool, b (θ + phi a 0) = i → θ + phi a 0 ∈ K b i :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦
      (eventually_add_right_iff volume (phi a 0)).mpr (ae_own hb i)
  have hsub : (B b) ≤ᵐ[volume] ⋃ s, event s := by
    filter_upwards [hown] with θ hθ hbθ
    let s := fun j : Fin 9 ↦ !(b (θ+phi (j,false) 0))
    apply mem_iUnion.mpr
    refine ⟨s,?_⟩
    rintro ⟨j,_|_⟩
    · apply hθ (j,false)
      simp [s, req]
    · by_cases hj : j=0
      · subst j
        apply hθ (0,true)
        exact center_flip hflip θ
      · obtain ⟨k,hk⟩ := noncentral_plus_ray hj
        exact both (shift_ray hb hper hflip hk hbθ) _
  by_contra! hn
  exact hpos (measure_mono_null_ae hsub (measure_iUnion_null fun s ↦ nonpos_iff_eq_zero.mp (hn s)))

/-- The mixed essential angular boundary has zero length: real-angle interface.
The arbitrary (not necessarily measurable) 3-coloring need only be proper outside an
area-null exceptional set of opposite sums. -/
theorem null_real {b : ℝ → Bool} (hb : Measurable b) (hper : Function.Periodic b (2*Real.pi))
    (hflip : ∀ t, b (t+Real.pi/3) = !(b t)) {N : Set ℂ} (hN : volume N = 0) (c : ℂ → Fin 3)
    (hp : ∀ z ∈ ({z : ℂ | ∃ s t : ℝ, ang s + ang t = z ∧ b s ≠ b t} \ N),
            ∀ w ∈ ({z : ℂ | ∃ s t : ℝ, ang s + ang t = z ∧ b s ≠ b t} \ N),
             dist z w = 1 → c z ≠ c w) :
    volume ((volume.restrict {t | b t = true}).support ∩ (volume.restrict {t | b t = false}).support) = 0 := by
  by_contra hpos
  obtain ⟨s,hs⟩ := seed hb hper hflip hpos
  obtain ⟨r,hr,_,hsum,hreg⟩ := exists_radius
  have hK (a : PhaseIdx) : MeasurableSet (K b (req s a)) := Measure.isClosed_support.measurableSet
  have hF (a : PhaseIdx) : MeasurableSet (F b (req s a)) := measF hb _
  have hsup (a : PhaseIdx) : HNAngularTransfer.SupportedBy (K b (req s a)) (F b (req s a)) :=
    (HNAngularTransfer.supportedBy_iff_subset_support (hF a)).mpr Subset.rfl
  have hth := HNMaskThicken.thicken measurable_phi continuousAt_phi_zero hK hr hs
  have hgood := HNAngularTransfer.transfer_Ioo measurable_phi hreg hF hK hsup hth
  have avoid : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∀ j, pose j q ∉ N :=
    ae_all_pose (P := fun _ z ↦ z ∉ N) (fun _ ↦ compl_mem_ae_iff.mpr hN) Measure.AbsolutelyContinuous.rfl
  obtain ⟨q,⟨ht,hq⟩,hnull⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hgood.ne' (ae_restrict_of_ae avoid)
  have hm (j : Fin 9) : pose j q ∈ ({z : ℂ | ∃ s t : ℝ, ang s + ang t = z ∧ b s ≠ b t} \ N) := by
    refine ⟨⟨q.1 + phi (j,true) q.2,q.1 + phi (j,false) q.2,
        pose_sum_of_sum _ _ (hsum j _ ⟨by linarith [ht.1],ht.2⟩),?_⟩,hnull j⟩
    have h₁ := hq (j,true)
    have h₂ := hq (j,false)
    change b _ = _ at h₁ h₂
    simp only [req,if_true,Bool.false_eq_true,if_false] at h₁ h₂
    rw [h₁,h₂]; cases s j <;> decide
  obtain ⟨i,j,hd,he⟩ := monochromatic_pose_edge q (fun j ↦ c (pose j q))
  exact hp _ (hm i) _ (hm j) hd he

/-- The Haar-circle version. Opposite sums here are precisely the set used by R16Mask. -/
theorem null_circle [MeasurableSpace Circle] [BorelSpace Circle] (μ : Measure Circle)
    [μ.IsMulLeftInvariant] [SFinite μ] {b : Circle → Bool} (hb : Measurable b)
    (hflip : ∀ u, b (Circle.exp (Real.pi/3) * u) = !(b u)) {N : Set ℂ}
    (hN : volume N = 0) (c : ℂ → Fin 3)
    (hp : ∀ z ∈ ({z : ℂ | ∃ u v : Circle, (u : ℂ) + (v : ℂ) = z ∧ b u ≠ b v} \ N),
            ∀ w ∈ ({z : ℂ | ∃ u v : Circle, (u : ℂ) + (v : ℂ) = z ∧ b u ≠ b v} \ N),
             dist z w = 1 → c z ≠ c w) :
    μ ((μ.restrict {u | b u = true}).support ∩ (μ.restrict {u | b u = false}).support) = 0 := by
  apply HNMaskCircleLift.binary_support_inter_null μ b
  rw [HNMaskCircleLift.oppositeSums_eq_lift] at hp
  exact null_real (HNMaskCircleLift.measurable_lift hb) (HNMaskCircleLift.periodic_lift b)
    (HNMaskCircleLift.flip_lift hflip) hN c hp

end HNMaskBoundary
