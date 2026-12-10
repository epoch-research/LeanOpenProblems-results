import Submission.HN.R16RadianMask

/-! Picking the two non-incident colors out of a moving sequence of palettes. -/
noncomputable section
namespace R16Radian
open MeasureTheory Measure Set Filter Function
open scoped Topology ENNReal Real

variable [MeasurableSpace Circle] [BorelSpace Circle] (μ : Measure Circle) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

/-- `P` is the original (physical-label) trace.  If two fixed hues meet almost all
of `P`, then no extra palette shapes, compactness of the trace field, or radius
completion assumptions are needed. The areas, measures, properness constraints
and centers all refer to the same coloring. The standalone final-mask result is
`periodic_output_of_hit` below. -/
theorem binary_of_hit {P : ℕ → ℝ → Finset (Fin 5)} (hP : ∀ n, AEMeasurable (P n) m)
    (hper : ∀ n, Periodic (P n) (2*Real.pi)) {hue : Bool → Fin 5}
    (hh : Tendsto (fun n ↦ m.real {a | hue false ∉ P n a ∧ hue true ∉ P n a}) atTop (𝓝 0))
    (hrot : ∀ n, ∀ᵐ a ∂m, Disjoint (P n a) (P n (a+Real.pi/3)))
    {K : Set ℂ} (hk : IsCompact K) {xn : ℕ → ℂ} (hx : ∀ n, xn n ∈ K)
    {c : ℂ → Fin 5} (hc : AEMeasurable c volume)
    (ha : ∀ n, ∀ᵐ p ∂m.prod m, c (xn n+(Circle.exp p.1:ℂ)+(Circle.exp p.2:ℂ)) ∉ P n p.1) :
    ∃ x ∈ K, ∃ g : Bool → Circle → ℝ, ∃ b : Circle → Bool, R16Mask.BinaryRim μ g c hue x b := by
  obtain ⟨x,hxK,φ,hφ,hxn⟩ := hk.tendsto_subseq hx
  let C (i : Bool) (n : ℕ) : Set ℝ := {a | hue i ∈ P (φ n) a}
  have hC (i : Bool) (n : ℕ) : NullMeasurableSet (C i n) m :=
    (hP (φ n)).nullMeasurable (Set.to_countable {s : Finset (Fin 5) | hue i ∈ s}).measurableSet
  let A (i : Bool) (n : ℕ) := if i then C true n \ C false n else C false n
  have hA (i : Bool) (n : ℕ) : NullMeasurableSet (A i n) m := by
    cases i <;> simp only [A, Bool.false_eq_true, reduceIte, ite_false]
    · exact hC false n
    · exact (hC true n).diff (hC false n)
  have hp (i : Bool) (n : ℕ) : Periodic (fun a ↦ a ∈ A i n) (2*Real.pi) := by
    intro t; cases i <;> simp [A,C,hper (φ n) t]
  have hsub (i : Bool) (n : ℕ) : A i n ⊆ C i n := by cases i <;> simp [A]
  have hh' : Tendsto (fun n ↦ m.real ((A false n ∪ A true n)ᶜ)) atTop (𝓝 0) := by
    refine (hh.comp hφ.tendsto_atTop).congr fun n ↦ ?_
    change m.real {a | hue false ∉ P (φ n) a ∧ hue true ∉ P (φ n) a} = m.real _
    apply congrArg m.real
    ext t; simp [A,C]
  refine ⟨x,hxK,binary_of_periodic μ hA hp ?_ hh' ?_ hxn
    (fun i ↦ hc.nullMeasurable (measurableSet_singleton (hue i))) ?_⟩
  · exact fun n ↦ ae_of_all _ fun _ h h' ↦ h'.2 h
  · intro i n
    filter_upwards [hrot (φ n)] with a h ha hb
    exact Finset.disjoint_left.mp h (hsub i n ha) (hsub i n hb)
  · intro i n
    filter_upwards [ha (φ n)] with p h ha hEq
    apply h; simp only [Function.comp_apply] at hEq
    rw [hEq]; exact hsub i n ha

/-- The circle-to-line bridge at the output. This is the form convenient for H9, with
an arbitrary period lift (not just a.e.-flipping), and for conditioning poses with
an absolutely continuous law on `ℂ`. -/
theorem ExactOutput.on_angles {c : ℂ → Fin 5} {x : ℂ} {hue : Bool → Fin 5} {b : Circle → Bool}
    (H : ExactOutput x c hue b) :
    ∃ β : ℝ → Bool, Measurable β ∧ Periodic β (2*Real.pi) ∧
      (∀ a, β (a+Real.pi/3) = !(β a)) ∧
      ∀ᵐ z : ℂ, ∀ s t : ℝ, (Circle.exp s:ℂ)+(Circle.exp t:ℂ) = z → β s ≠ β t →
        ∀ i, c (x+z) ≠ hue i := by
  refine ⟨b ∘ Circle.exp, H.measurable.comp Circle.exp.continuous.measurable, ?_, ?_, ?_⟩
  · exact Circle.periodic_exp.comp b
  · intro a; simpa only [R, R16Mask.R, Function.comp_apply, Circle.exp_add, mul_comm (Circle.exp a)] using H.flip (Circle.exp a)
  · filter_upwards [H.avoid] with z hz s t h hb using hz ⟨Circle.exp s, Circle.exp t,h,hb⟩

omit [MeasurableSpace Circle] [BorelSpace Circle] [μ.IsHaarMeasure] [IsProbabilityMeasure μ] in
/-- A version free of circle measurability / probability instances or fractional
weights at the interface. All the angle inputs refer to real Lebesgue measure on
`Ioc (-π) π` and the unit phases at the output flip everywhere. -/
theorem periodic_output_of_hit {P : ℕ → ℝ → Finset (Fin 5)} (hP : ∀ n, AEMeasurable (P n) m)
    (hper : ∀ n, Periodic (P n) (2*Real.pi)) {hue : Bool → Fin 5}
    (hh : Tendsto (fun n ↦ m.real {a | hue false ∉ P n a ∧ hue true ∉ P n a}) atTop (𝓝 0))
    (hrot : ∀ n, ∀ᵐ a ∂m, Disjoint (P n a) (P n (a+Real.pi/3)))
    {K : Set ℂ} (hk : IsCompact K) {xn : ℕ → ℂ} (hx : ∀ n, xn n ∈ K)
    {c : ℂ → Fin 5} (hc : AEMeasurable c volume)
    (ha : ∀ n, ∀ᵐ p ∂m.prod m, c (xn n+(Circle.exp p.1:ℂ)+(Circle.exp p.2:ℂ)) ∉ P n p.1) :
    ∃ x ∈ K, ∃ β : ℝ → Bool, Measurable β ∧ Periodic β (2*Real.pi) ∧
      (∀ a, β (a+Real.pi/3) = !(β a)) ∧
      ∀ᵐ z : ℂ, ∀ s t : ℝ, (Circle.exp s:ℂ)+(Circle.exp t:ℂ) = z → β s ≠ β t → ∀ i, c (x+z) ≠ hue i := by
  let : MeasurableSpace Circle := borel Circle
  let : BorelSpace Circle := ⟨rfl⟩
  let ν := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)
  let : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self⟩
  obtain ⟨x,hx,g,b,H⟩ := binary_of_hit ν hP hper hh hrot hk hx hc ha
  exact ⟨x,hx,(exactOutput ν H).on_angles⟩

end R16Radian
