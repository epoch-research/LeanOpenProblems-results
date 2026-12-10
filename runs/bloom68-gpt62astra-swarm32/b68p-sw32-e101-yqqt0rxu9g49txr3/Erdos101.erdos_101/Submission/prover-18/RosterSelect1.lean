import Submission.CompactChoice3

/-!
# Borel selection of normed nullspace residuals on random finite rosters

For each sample with a nonzero constrained nullspace, one wants an exact
velocity array orthogonal to a finite family of known model rows, of energy
`R`, with a uniform deterministic coordinate bound `D`. Neither a Borel basis
of the nullspace nor a measurable choice of a global nonmodel velocity is
needed. Use the compact product of bounded component pairs on all labels and
countable continuous-fiber constraints; default to zero if there is no fit.
-/
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology ENNReal
namespace E101RosterSelect1

abbrev Cell (D : ℝ) := Set.Icc (-D) D
abbrev Mark (I : Type*) (D : ℝ) := I → Cell D × Cell D
abbrev Pair := ℝ × ℝ

def dprod (v w : Pair) := v.1*w.1+v.2*w.2

def read {I : Type*} {D : ℝ} (r : Mark I D) (i : I) : Pair := ((r i).1,(r i).2)

def zeroMark (I : Type*) {D : ℝ} (hD : 0 ≤ D) : Mark I D :=
  fun _ => (⟨0,neg_nonpos.mpr hD,hD⟩,⟨0,neg_nonpos.mpr hD,hD⟩)

lemma read_bounded {I : Type*} {D : ℝ} (r : Mark I D) (i : I) :
    |(read r i).1| ≤ D ∧ |(read r i).2| ≤ D :=
  ⟨abs_le.mpr (r i).1.property, abs_le.mpr (r i).2.property⟩

lemma continuous_read {I : Type*} {D : ℝ} (i : I) : Continuous fun r : Mark I D => read r i :=
  (continuous_subtype_val.comp (continuous_fst.comp (continuous_apply i))).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_apply i)))

variable {Ω I : Type*} [MeasurableSpace Ω] [Countable I]

lemma measurableSet_roster_eq (W : Ω → Finset I) (hm : ∀ i, MeasurableSet {ω | i ∈ W ω})
    (S : Finset I) : MeasurableSet {ω | W ω = S} := by
  classical
  have he : {ω | W ω = S} = ⋂ i, if i ∈ S then {ω | i ∈ W ω} else {ω | i ∈ W ω}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro h i; by_cases hi : i ∈ S <;> simp [hi,h]
    · intro h; ext i; specialize h i; by_cases hi : i ∈ S <;> simpa [hi] using h
  rw [he]
  exact MeasurableSet.iInter fun i => by split <;> simp [hm]

lemma measurable_roster_sum (W : Ω → Finset I) (hm : ∀ i, MeasurableSet {ω | i ∈ W ω})
    (f : Ω → I → ℝ) (hf : ∀ i, Measurable fun ω => f ω i) :
    Measurable fun ω => ∑ i ∈ W ω, f ω i := by
  classical
  intro s hs
  have he : (fun ω => ∑ i ∈ W ω, f ω i) ⁻¹' s =
      ⋃ S : Finset I, ({ω | W ω=S} ∩ (fun ω => ∑ i ∈ S, f ω i) ⁻¹' s) := by
    ext ω; simp
  exact he ▸ MeasurableSet.iUnion (fun S => (measurableSet_roster_eq W hm S).inter
    (Finset.measurable_sum S (fun i _ => hf i) hs))

/-- Ordinary finite row, e.g. `A_i=(c_i * t, c_i)` for a genuine incidence row
or `A_i=projectiveAt ... theta` for a model-orthogonality test. -/
def row (W : Ω → Finset I) (A : Ω → I → Pair) {D : ℝ} (ω : Ω) (r : Mark I D) :=
  ∑ i ∈ W ω, dprod (read r i) (A ω i)

def energy (W : Ω → Finset I) {D : ℝ} (ω : Ω) (r : Mark I D) :=
  ∑ i ∈ W ω, dprod (read r i) (read r i)

lemma measurable_row (W : Ω → Finset I) (hW : ∀ i, MeasurableSet {ω | i ∈ W ω})
    (A : Ω → I → Pair) (hA : ∀ i, Measurable fun ω => A ω i) {D : ℝ} (r : Mark I D) :
    Measurable fun ω => row W A ω r := by
  apply measurable_roster_sum W hW
  intro i; dsimp [dprod,read]; fun_prop

omit [MeasurableSpace Ω] [Countable I] in
lemma continuous_row (W : Ω → Finset I) (A : Ω → I → Pair) {D : ℝ} (ω : Ω) :
    Continuous (row W A (D := D) ω) := by
  apply continuous_finsetSum
  intro i _; exact ((continuous_read i).fst.mul continuous_const).add
    ((continuous_read i).snd.mul continuous_const)

lemma measurable_energy (W : Ω → Finset I) (hW : ∀ i, MeasurableSet {ω | i ∈ W ω})
    {D : ℝ} (r : Mark I D) : Measurable fun ω => energy W ω r := by
  apply measurable_roster_sum W hW; exact fun _ => measurable_const

omit [MeasurableSpace Ω] [Countable I] in
lemma continuous_energy (W : Ω → Finset I) {D : ℝ} (ω : Ω) : Continuous (energy W (D := D) ω) := by
  apply continuous_finsetSum; intro i _
  exact ((continuous_read i).fst.mul (continuous_read i).fst).add
    ((continuous_read i).snd.mul (continuous_read i).snd)

/-- Exact Borel fit, requested homogeneous zeroing off the good roster, and full
normalization. The row list can be infinite countable. -/
def Fits {E : Type*} (W : Ω → Finset I) (A : E → Ω → I → Pair) (R : Ω → ℝ)
    {D : ℝ} (ω : Ω) (r : Mark I D) : Prop :=
  (∀ i ∉ W ω, read r i = (0,0)) ∧ energy W ω r = R ω ∧ ∀ e, row W (A e) ω r = 0

/-- Every quantifier here is strict/pointwise, not a.e. No topology on the base.
One may include any Borel gating event by zero-filling on its complement. -/
theorem select_fit {E : Type*} [Countable E] {D : ℝ} (hD : 0 ≤ D)
    (W : Ω → Finset I) (hW : ∀ i, MeasurableSet {ω | i ∈ W ω})
    (A : E → Ω → I → Pair) (hA : ∀ e i, Measurable fun ω => A e ω i) (R : Ω → ℝ) (hR : Measurable R) :
    MeasurableSet {ω | ∃ r : Mark I D, Fits W A R ω r} ∧
      ∃ g : Ω → Mark I D, Measurable g ∧
      (∀ ω, (∃ r : Mark I D, Fits W A R ω r) → Fits W A R ω (g ω)) ∧
      (∀ ω, ¬ (∃ r : Mark I D, Fits W A R ω r) → g ω = zeroMark I hD) := by
  classical
  let T := Mark I D
  let : MetricSpace T := metrizableSpaceMetric T
  let : Nonempty T := ⟨zeroMark I hD⟩
  let J := (I ⊕ E) ⊕ Unit
  let c : J → Ω → T → ℝ := fun j x r => match j with
    | .inl (.inl i) => if i ∈ W x then 0 else dprod (read r i) (read r i)
    | .inl (.inr e) => row W (A e) x r
    | .inr _ => energy W x r - R x
  have hm (j : J) (r) : Measurable fun x => c j x r := by
    rcases j with (i|e)|⟨⟩
    · exact Measurable.ite (hW i) measurable_const measurable_const
    · exact measurable_row W hW _ (hA e) r
    · exact (measurable_energy W hW r).sub hR
  have hc (j : J) (x) : Continuous (c j x) := by
    rcases j with (i|e)|⟨⟩
    · dsimp only [c]; by_cases h : i ∈ W x
      · simpa only [h,if_true] using (continuous_const : Continuous fun _ : T => (0:ℝ))
      · simp only [h,if_false]
        exact ((continuous_read i).fst.mul (continuous_read i).fst).add
          ((continuous_read i).snd.mul (continuous_read i).snd)
    · exact continuous_row ..
    · exact (continuous_energy W x).sub continuous_const
  obtain ⟨φ,hφ⟩ := exists_surjective_nat J
  let c' (k) := c (φ k)
  have he (ω) (r) : r ∈ CompactChoice3.fiber c' ω ↔ Fits W A R ω r := by
    change (∀ k, c (φ k) ω r = 0) ↔ _
    rw [← hφ.forall (p := fun j => c j ω r = 0)]
    constructor
    · intro h
      refine ⟨fun i hi => ?_,sub_eq_zero.mp (h (.inr ())),fun e => h (.inl (.inr e))⟩
      have hz := h (.inl (.inl i)); dsimp only [c] at hz; rw [if_neg hi] at hz
      change _*_+_*_ = 0 at hz
      exact Prod.ext (by nlinarith [sq_nonneg (read r i).1,sq_nonneg (read r i).2])
        (by nlinarith [sq_nonneg (read r i).1,sq_nonneg (read r i).2])
    · rintro ⟨hzero,henergy,hrow⟩ ((i|e)|⟨⟩)
      · by_cases hi : i ∈ W ω
        · simp [c,hi]
        · simp [c,hi,hzero i hi,dprod]
      · exact hrow e
      · exact sub_eq_zero.mpr henergy
  have hne (ω) : (CompactChoice3.fiber c' ω).Nonempty ↔ ∃ r, Fits W A R ω r := exists_congr (he ω)
  obtain ⟨g,hg,hg₁,hg₀⟩ := CompactChoice3.exists_measurable_selector
    (fun k => hm (φ k)) (fun k => hc (φ k)) (zeroMark I hD)
  refine ⟨?_,g,hg,fun ω h => (he ω _).mp (hg₁ ω ((hne ω).mpr h)),fun ω h => hg₀ ω ?_⟩
  · simpa only [← hne] using CompactChoice3.measurableSet_nonempty (fun k => hm (φ k)) (fun k => hc (φ k))
  · exact Set.not_nonempty_iff_eq_empty.mp (fun h' => h ((hne ω).mp h'))

end E101RosterSelect1
