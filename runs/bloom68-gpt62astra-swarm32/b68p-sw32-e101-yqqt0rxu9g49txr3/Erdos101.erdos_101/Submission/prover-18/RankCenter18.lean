import Submission.RankAngle
import Submission.RankTrackBridge

/-! Actual finite centered ranks and the finite flag measure for the physical patch cut. -/
namespace Erdos101.RankCenter18
noncomputable section
open RankPotential RankTrackBridge Finset Set Metric MeasureTheory
open scoped InnerProductSpace Classical

variable {I : Type*} [Fintype I]

/-- Every actual fractional rank stays in the radius budget for its finite normal roster. -/
lemma rank_norm {n : I → Plane} (b : I → ℝ) {τ M : ℝ} (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hn : ∀ i, ‖n i‖ ≤ M) (e : Plane) : ‖rank n b τ e‖ ≤ M*(Fintype.card I:ℝ) := by
  calc
    _ ≤ ∑ i : I, ‖weight τ (height n b i e) • n i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_eq_abs]; unfold weight; split_ifs
      · simpa only [abs_of_nonneg hτ.1] using (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans (hn i)
      · simpa using hn i
      · simpa using (norm_nonneg _).trans (hn i)
    _ = _ := by simp [mul_comm]

/-- The sum of norms of the normals tied at a point, using the cap on the whole plane. -/
lemma tie_sum_le {m b : I → ℝ} {M : ℝ} (hM : 0 ≤ M) (hn : ∀ i, ‖normals m i‖ ≤ M)
    (hcap : CapFour m b) (p : Plane) :
    (∑ i, if height (normals m) b i p = 0 then ‖normals m i‖ else 0) ≤ 4*M := by
  have h := (capFour_iff_height m b).1 hcap p
  rw [← Finset.sum_filter]
  calc _ ≤ ∑ _i ∈ univ.filter (fun i => height (normals m) b i p = 0), M :=
           sum_le_sum fun i _ => hn i
       _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast h

/-- Good rank sites are centers of honest even-tie polygons. -/
def centers (m b : I → ℝ) (E : Finset Plane) := E.image (centerRank m b)

lemma coe_centers (m b : I → ℝ) (E : Finset Plane) :
    ((centers m b E) : Set Plane) = (centerRank m b) '' (E : Set Plane) := by
  simp [centers]

lemma inv_center {m b : I → ℝ} {e : Plane} {r : ℝ} (hr : 0 < r)
    (he : Margin (normals m) b e r) :
    invRank (normals m) b (centerRank m b e) = e := invRank_ball he (mem_ball_self hr)

lemma inside_centers {m b : I → ℝ} {E : Finset Plane} {r : ℝ} (hr : 0 < r)
    (hm : ∀ e ∈ E, Margin (normals m) b e r) :
    (centers m b E : Set Plane) ⊆ interior (zonogon (normals m)) := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  exact ball_mem_interior (hm e he) (mem_ball_self hr)

lemma center_inj {m b : I → ℝ} {E : Finset Plane} {r : ℝ} (hr : 0 < r)
    (hm : ∀ e ∈ E, Margin (normals m) b e r) : InjOn (centerRank m b) (E : Set Plane) := by
  intro a ha b' hb hh
  rw [← inv_center hr (hm a ha), ← inv_center hr (hm b' hb), hh]

lemma inv_inj {m b : I → ℝ} {E : Finset Plane} {r : ℝ} (hr : 0 < r)
    (hm : ∀ e ∈ E, Margin (normals m) b e r) : InjOn (invRank (normals m) b) (centers m b E) := by
  intro a ha q hq hh
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  rw [inv_center hr (hm e he),inv_center hr (hm p hp)] at hh
  rw [hh]

lemma center_inv {m b : I → ℝ} {E : Finset Plane} {r : ℝ} (hr : 0 < r)
    (hm : ∀ e ∈ E, Margin (normals m) b e r) {a : Plane} (ha : a ∈ centers m b E) :
    invRank (normals m) b a ∈ E ∧ centerRank m b (invRank (normals m) b a) = a := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  rw [inv_center hr (hm e he)]; exact ⟨he,rfl⟩

lemma card_centers {m b : I → ℝ} {E : Finset Plane} {r : ℝ} (hr : 0 < r)
    (hm : ∀ e ∈ E, Margin (normals m) b e r) : (centers m b E).card = E.card :=
  card_image_of_injOn (center_inj hr hm)

lemma sep_centers {m b : I → ℝ} {E : Finset Plane} {r : ℝ} (hr : 0 < r)
    (hm : ∀ e ∈ E, Margin (normals m) b e r) {a q : Plane} (ha : a ∈ centers m b E)
    (hq : q ∈ centers m b E) (hne : a ≠ q) : 2*r ≤ dist a q := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  have hd := disjoint_balls (hm e he) (hm p hp) (fun hh => hne (by rw [hh]))
  simpa only [two_mul] using (disjoint_ball_ball_iff hr hr).1 hd

lemma monotone_centers {m b : I → ℝ} {E : Finset Plane} {r : ℝ} (hr : 0 < r)
    (hm : ∀ e ∈ E, Margin (normals m) b e r) (w : Plane) {a : Plane} (ha : a ∈ centers m b E) :
    0 ≤ ⟪w-invRank (normals m) b a, rank (normals m) b 0 w-a⟫_ℝ := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp ha
  rw [inv_center hr (hm e he)]
  exact supports_mono (rank_supports _ _ (by norm_num) w) (rank_supports _ _ (by norm_num) e)

/-- Each ordered label pair carries one flag. Parallel placeholders are harmless: we will
only use an upper budget on local count, and the global budget is exactly quadratic. -/
def flagMeasure (m b : I → ℝ) : Measure Plane := ∑ q : I × I, Measure.dirac (pairRank m b q)
instance (m b : I → ℝ) : IsFiniteMeasure (flagMeasure m b) := by unfold flagMeasure; infer_instance

lemma flagMeasure_real (m b : I → ℝ) (s : Set Plane) (hs : MeasurableSet s) :
    (flagMeasure m b).real s = (#{q | pairRank m b q ∈ s} : ℝ) := by
  classical
  simp only [flagMeasure,MeasureTheory.measureReal_def, Measure.finsetSum_apply,Measure.dirac_apply' _ hs,
    Set.indicator,Pi.one_apply,Finset.card_filter, Nat.cast_sum]
  simp

lemma flagMeasure_univ (m b : I → ℝ) :
    (flagMeasure m b).real univ = (Fintype.card I : ℝ)^2 := by
  rw [flagMeasure_real _ _ _ MeasurableSet.univ]
  simp [pow_two]

end
end Erdos101.RankCenter18
