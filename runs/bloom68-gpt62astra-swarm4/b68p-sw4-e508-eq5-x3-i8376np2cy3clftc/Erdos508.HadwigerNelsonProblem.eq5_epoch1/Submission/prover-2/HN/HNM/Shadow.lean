import Submission.HN.HNM.Blocker

/-! # Safe interior of minimized supports -/

open MeasureTheory MeasureTheory.Measure Set Filter Topology
namespace HNM
variable {S : CircleLaw} {k : ℕ}

/-- If almost no step from *every* site in `U` hits `A`, then almost every site
in `A` has zero incoming exposure to `U`. -/
theorem incoming_null {U A : Set ℂ} (hU : MeasurableSet U) (hA : MeasurableSet A)
    (h : ∀ x ∈ U, ∀ᵐ u ∂S.σ, x+u∉A) :
    ∀ᵐ y ∂(volume : Measure ℂ), ∀ᵐ u ∂S.σ, ¬(y∈A ∧ y-u ∈ U) := by
  have hf : ∀ᵐ x ∂(volume : Measure ℂ), ∀ᵐ u ∂S.σ, ¬(x∈U ∧ x+u∈A) := by
    apply Eventually.of_forall
    intro x
    by_cases hx : x∈U
    · exact (h x hx).mono fun _ ha => fun e => ha e.2
    · exact Eventually.of_forall fun _ e => hx e.1
  have ht := (ae_ae_comm (p := fun x u : ℂ => ¬(x∈U ∧ x+u∈A))
    ((measurable_fst hU).inter ((measurable_fst.add measurable_snd) hA)).compl).1 hf
  apply (ae_ae_comm (p := fun y u : ℂ => ¬(y∈A ∧ y-u ∈ U))
    ((measurable_fst hA).inter ((measurable_fst.sub measurable_snd) hU)).compl).2
  filter_upwards [ht] with u hu
  filter_upwards [(measurePreserving_sub_right (volume : Measure ℂ) u).quasiMeasurePreserving.ae hu] with y hy
  simpa [and_comm] using hy

/-- A minimized closed support does not meet the unit shadow of its interior. -/
theorem support_safe {P : Pack S k} {F : Fin k → Set ℂ} (hc : ∀ i, IsClosed (F i))
    (hs : Supported P F) (hm : Minimal (S := S) F) {i : Fin k} {x : ℂ}
    (hx : x ∈ interior (F i)) (u : ℂ) (hu : ‖u‖ = 1) : x + u ∉ F i := by
  let U := interior (F i)
  let B : Set ℂ := (fun y => y-u) ⁻¹' U
  have ho : IsOpen B := isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hsin := single_arc_null P F hc hs hm i
  have hin := incoming_null isOpen_interior.measurableSet (measurableSet_single P F hc i)
    (fun p (hp : p∈U) => hsin p (interior_subset hp))
  have hn : ∀ᵐ y ∂(volume : Measure ℂ), y∈B → y ∉ single P F i := by
    filter_upwards [hin] with y hy hB hA
    let V := (fun v : ℂ => y-v) ⁻¹' U
    have hopen : IsOpen V := isOpen_interior.preimage (continuous_const.sub continuous_id)
    have hp := S.pos_open u hu V hopen hB
    have hz : ∀ᵐ v ∂S.σ, v ∉ V := hy.mono fun _ hh hv => hh ⟨hA,hv⟩
    rw [ae_iff] at hz
    simpa using (not_lt_of_ge (le_of_eq (by simpa using hz : S.σ V = 0))) hp
  exact (Set.disjoint_left.1 (disjoint_of_single_ae hc hs hm i ho hn))
    (show x+u∈B by change x+u-u∈U; simpa using hx)

/-- The whole interior belongs, area almost everywhere, to the availability set. -/
theorem ae_interior_available {P : Pack S k} {F : Fin k → Set ℂ} (hc : ∀ i, IsClosed (F i))
    (hs : Supported P F) (hm : Minimal (S := S) F) (i : Fin k) :
    ∀ᵐ x ∂(volume : Measure ℂ), x∈interior (F i) → x ∈ available P F i := by
  filter_upwards [Arc.one_step (S:=S) (fun y => y∈P.A i → y∈F i) (hs i)] with x hx h
  refine ⟨interior_subset h, ?_⟩
  filter_upwards [hx, S.unit_ae] with u hu hnu hmem
  exact support_safe hc hs hm h u hnu (hu hmem)

/-- No other minimized support meets an interior. -/
theorem interior_disjoint_support {P : Pack S k} {F : Fin k → Set ℂ} (hc : ∀ i, IsClosed (F i))
    (hs : Supported P F) (hm : Minimal (S := S) F) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (interior (F i)) (F j) := by
  apply disjoint_of_single_ae hc hs hm j isOpen_interior
  filter_upwards [ae_interior_available hc hs hm i] with x hx hxI hsing
  exact hsing i hij (hx hxI)

end HNM
