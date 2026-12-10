import Submission.E101.Camera.ChartChange

/-! # Reading one change of basis measurably

We search a countable group of actual invertible matrices. An anchor
occurrence specifies the real shear multiplier in the search predicate, so
there is no projection of a Borel set along an unrestricted real parameter.
-/
namespace E101.Camera
open Process Periods Periods.CodeGraph Periods.Crop MeasureTheory Matrix
noncomputable section
variable {k : Subfield ℝ} [Countable k] {m : ℕ} {Ω : Type} [MeasurableSpace Ω]

theorem measurable_match {F G : Ω → Display k m} (qF : ∀ i, Measurable fun z => (F z).q i)
    (cF : ∀ j, Measurable fun z => (F z).col j) (qG : ∀ i, Measurable fun z => (G z).q i)
    (cG : ∀ j, Measurable fun z => (G z).col j) (g : Cell) (A : GLab k m) {t : Ω → ℝ} (mt : Measurable t) :
    Measurable fun z => Match (F z) (G z) g A (t z) := by
  have : Countable kˣ := Function.Injective.countable (f := (Units.val : kˣ → k)) Units.val_injective
  have eqn z : Match (F z) (G z) g A (t z) ↔
      (∀ v, (G z).synth (A • v) = t z • shearAt g ((F z).synth v)) ∧
      (∀ i, RayEq ((G z).q i) (A • (F z).q (Code.moveFlag g i))) := ⟨fun h => ⟨h.camera,h.rays⟩,fun h => ⟨h.1,h.2⟩⟩
  simp_rw [eqn]; refine (Measurable.forall fun v => (measurable_combination cG (A • v)).eq ?_).and
    (.forall fun i => .exists fun c : kˣ => (qG i).eq ((measurable_of_countable (fun w : V k m => (c : k) • A • w)).comp (qF _)))
  have sh : Measurable (shearAt g) := (shearAt g).toLinearMap.continuous_of_finiteDimensional.measurable
  exact mt.smul (sh.comp (measurable_combination cF v))

/-- If a chart-changing `Match` with an eligible listed multiplier exists, the selector
returns one. Off that Borel test locus its value is immaterial. -/
theorem select_match [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] (F : Ω → Display k m)
    (qF : ∀ i, Measurable fun z => (F z).q i) (cF : ∀ j, Measurable fun z => (F z).col j)
    (g : Cell) (s : Flag → Ω → ℝ) (ms : ∀ i, Measurable (s i))
    (ok : Flag → Ω → Prop) (mok : ∀ i, Measurable (ok i)) :
    ∃ f : Ω → GLab k m, @Measurable _ _ _ ⊤ f ∧ ∀ z,
      (∃ A a, ok a z ∧ Match (F z) (F (g +ᵥ z)) g A (s a z)) → ∃ a, ok a z ∧ Match (F z) (F (g +ᵥ z)) g (f z) (s a z) := by
  let : MeasurableSpace (GLab k m) := ⊤
  have : Countable (GLab k m) := countable_gl
  exact countable_choice _ (fun A => .exists fun a => (mok a).and (measurable_match qF cF (fun i => (qF i).comp (measurable_const_vadd g))
    (fun j => (cF j).comp (measurable_const_vadd g)) g A (ms a)))

/-- Multiplier on the actual parent, using the name of the new-lab occurrence. -/
def multiplier (g : Cell) (a : Flag) (z : Base) := factor g (parent z.1) (repOf (Code.shift g z.1) a)

theorem measurable_multiplier (g : Cell) (a : Flag) : Measurable (multiplier g a) := by
  have mf : Measurable (fun p : Base × Flag => factor g p.1 p.2) := measurable_from_prod_countable_left (measurable_factor g)
  have hp : Measurable (fun z : Base => parent z.1) := measurable_fst.prodMk measurable_const
  have ha : Measurable (fun z : Base => repOf (Code.shift g z.1) a) := (measurable_repOf a).comp ((Code.measurable_shift g).comp measurable_fst)
  change Measurable ((fun p : Base × Flag => factor g p.1 p.2) ∘ fun z : Base => (parent z.1,repOf (Code.shift g z.1) a))
  exact mf.comp (hp.prodMk ha)

omit [Countable k] in
theorem exists_parent_match {F G : Display k m} {z : Base} {gap : ℝ} {r : ℕ} (g : Cell)
    (hf : F.Presents (raw z)) (hy : G.Presents (raw (reroot g z)))
    (V : Valid gap z.1) (hg : 0 < gap) (hc : ClosedIn k (edges (parent z.1)) z.1.vel) (hr : Ranked k r (reroot g z)) :
    ∃ A a, Anchor (reroot g z) a ∧ Match F G g A (multiplier g a z) := by
  obtain ⟨a,ha,step⟩ := parent_step V hg hc g hr
  obtain ⟨A,hA⟩ := exists_match hf hy (transport (z := parent z.1) V hg g (repOf (Code.shift g z.1) a)) (fun _ => rfl) step
  exact ⟨A,a,ha,hA⟩

end
end E101.Camera
