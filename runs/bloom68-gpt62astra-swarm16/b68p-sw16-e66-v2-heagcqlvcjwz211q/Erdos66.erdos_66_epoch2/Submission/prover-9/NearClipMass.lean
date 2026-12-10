import Submission.Clipping

/-! # Effect of clipping on the expected sum count
The clipping event is common to every target in the slab; the involution and
pair weights may vary with the target, without affecting the clipping event. -/
namespace Erdos66.NearMass
open Erdos66.Clip Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
variable {U L : Type*} [DecidableEq L] {K : U → Type*}

/-- Actual contribution on active ordered context pairs. -/
noncomputable def raw (s : Finset U) (born : (u : U) → K u → Prop)
    (E : (u v : U) → K u → K v → ℝ) (ω : (u : U) → K u) : ℝ :=
  open Classical in edges E (s.filter (fun u ↦ born u (ω u))) ω

/-- Delete an entire class of active vertices when its occupancy exceeds `C`, and sum
the remaining weighted ordered pairs by their low-digit orbit. -/
noncomputable def count (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (τ : L → L) (E : (u v : U) → K u → K v → ℝ) (ω : (u : U) → K u) : ℝ :=
  ∑ g ∈ orbits τ s cl, edges E (grouped C s cl born g ω) ω

/-- The single cap failure event for a slab, not depending on the target or the grouping. -/
noncomputable def bad (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop) :
    Set ((u : U) → K u) := {ω | ∃ l ∈ s.image cl, C < (live s cl born l ω).card}

variable (C : ℕ) (s : Finset U) (cl : U → L) (born : (u : U) → K u → Prop)
    (τ : L → L) (hτ : Function.Involutive τ) (E : (u v : U) → K u → K v → ℝ)

include hτ in
lemma count_eq_of_good (hc : ∀ u v x y, E u v x y ≠ 0 → cl v = τ (cl u))
    {ω : (u : U) → K u} (h : ω ∉ bad C s cl born) :
    count C s cl born τ E ω = raw s born E ω := by
  classical
  rw [count, raw, ← sum_uncapped s cl born τ hτ E hc ω]
  refine sum_congr rfl fun g hg ↦ ?_
  apply congrArg (fun a ↦ edges E a ω)
  apply grouped_eq_of_good
  intro l _
  by_contra hn
  have hne : (live s cl born l ω).Nonempty := card_pos.mp (Nat.zero_lt_of_lt (lt_of_not_ge hn))
  obtain ⟨u,hu⟩ := hne
  obtain ⟨hus,he,_⟩ := mem_live.mp hu
  exact h ⟨l, mem_image.mpr ⟨u,hus,he⟩,lt_of_not_ge hn⟩

lemma count_nonneg (h0 : ∀ u v x y, 0 ≤ E u v x y) (ω : (u : U) → K u) :
    0 ≤ count C s cl born τ E ω := sum_nonneg fun g _ ↦ edges_nonneg h0 _ _

lemma raw_bound {W : ℝ} (hW : 0 ≤ W) (hb : ∀ u v x y, E u v x y ≤ W)
    (ω : (u : U) → K u) : raw s born E ω ≤ (s.card:ℝ)^2 * W := by
  classical
  apply (edges_le hb _ _).trans
  apply mul_le_mul_of_nonneg_right _ hW
  gcongr
  exact filter_subset .. 

include hτ in
lemma count_le_raw (h0 : ∀ u v x y, 0 ≤ E u v x y)
    (hc : ∀ u v x y, E u v x y ≠ 0 → cl v = τ (cl u)) (ω : (u : U) → K u) :
    count C s cl born τ E ω ≤ raw s born E ω := by
  classical
  rw [count,raw, ← sum_uncapped s cl born τ hτ E hc ω]
  apply sum_le_sum; intro g _
  have hsub : grouped C s cl born g ω ⊆ uncapped s cl born g ω := by
    intro u hu
    obtain ⟨l,hl,hul⟩ := mem_biUnion.mp hu
    obtain ⟨hus,he,hub⟩ := mem_live.mp (kept_subset_live _ _ _ _ _ _ hul)
    simpa only [uncapped, mem_filter] using (show u ∈ s ∧ cl u ∈ g ∧ born u (ω u) from ⟨hus,he ▸ hl,hub⟩)
  unfold edges
  calc _ ≤ ∑ u ∈ grouped C s cl born g ω, ∑ v ∈ uncapped s cl born g ω, E u v (ω u) (ω v) := by
          apply sum_le_sum; intro u _
          exact sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ ↦ h0 u v ..)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ ↦ sum_nonneg (fun v _ ↦ h0 u v ..))

section Meas
variable [∀ u, MeasurableSpace (K u)] [∀ u, MeasurableSingletonClass (K u)] [∀ u, Finite (K u)]

lemma measurable_count : Measurable (count C s cl born τ E) := by
  classical
  apply Finset.measurable_fun_sum
  intro g _
  apply measurable_of_support (s := s.filter (fun u ↦ cl u ∈ g))
  simpa only [coe_filter] using group_dependsOn C s cl born g E

include hτ in
lemma measurable_raw (hc : ∀ u v x y, E u v x y ≠ 0 → cl v = τ (cl u)) :
    Measurable (raw s born E) := by
  classical
  have h : raw s born E = count s.card s cl born τ E := by
    funext ω
    apply (count_eq_of_good _ s cl born τ hτ E hc _).symm
    rintro ⟨l,_,hlo⟩
    exact (not_lt_of_ge (show (live s cl born l ω).card ≤ s.card from card_le_card (fun u hu ↦ (mem_live.mp hu).1))) hlo
  rw [h]; exact measurable_count ..

lemma measurableSet_bad : MeasurableSet (bad C s cl born) := by
  classical
  let f (ω : (u : U) → K u) : ℝ := if ω ∈ bad C s cl born then 1 else 0
  have hf : DependsOn f (s : Set U) := by
    intro x y hxy
    have hc (l : L) : live s cl born l x = live s cl born l y := by
      ext u
      by_cases h : u ∈ s
      · simp [h, hxy u h]
      · simp [h]
    simp only [f, bad, Set.mem_setOf_eq]; simp only [hc]
  have he : bad C s cl born = f ⁻¹' ({1} : Set ℝ) := by ext ω; simp [f]
  rw [he]
  exact measurable_of_support hf (measurableSet_singleton _)

include hτ in
lemma mean_loss (p : (u : U) → Measure (K u)) [∀ i, IsProbabilityMeasure (p i)]
    {W : ℝ} (hW : 0 ≤ W) (h0 : ∀ u v x y, 0 ≤ E u v x y) (hb : ∀ u v x y, E u v x y ≤ W)
    (hc : ∀ u v x y, E u v x y ≠ 0 → cl v = τ (cl u)) :
    |(∫ ω, count C s cl born τ E ω ∂Measure.infinitePi p) - (∫ ω, raw s born E ω ∂Measure.infinitePi p)| ≤
      (s.card:ℝ)^2 * W * (Measure.infinitePi p).real (bad C s cl born) := by
  apply integral_loss (Measure.infinitePi p) _ _ (bad C s cl born)
    (measurableSet_bad ..) (measurable_count ..) (measurable_raw s cl born τ hτ E hc)
  · intro ω
    exact ⟨count_nonneg C s cl born τ E h0 ω, (count_le_raw C s cl born τ hτ E h0 hc ω).trans (raw_bound s born E hW hb ω)⟩
  · intro ω
    exact ⟨edges_nonneg h0 _ _, raw_bound s born E hW hb ω⟩
  · exact fun ω h ↦ count_eq_of_good C s cl born τ hτ E hc h

end Meas
end Erdos66.NearMass
