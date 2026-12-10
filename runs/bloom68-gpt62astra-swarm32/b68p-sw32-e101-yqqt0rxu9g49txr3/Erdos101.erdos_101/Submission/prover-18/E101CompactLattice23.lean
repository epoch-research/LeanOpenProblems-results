import Submission.E101CompactMeasure23

/-!
# Compact fibres for measurable lattice cocycles, modulo null sets
-/

namespace Erdos101.CompactLift
open Set Filter Function MeasureTheory
noncomputable section

variable {Ω A X : Type*}

private theorem lattice_preserving {Y : Type*} [MeasurableSpace Y] {F : ℤ × ℤ → Y → Y}
    {ν : Measure Y} (hF : ∀ g, Measurable (F g)) (hz : ∀ y, F 0 y = y)
    (ha : ∀ g h y, F g (F h y) = F (g+h) y)
    (hx : MeasurePreserving (F (1,0)) ν ν) (hy : MeasurePreserving (F (0,1)) ν ν) :
    ∀ g, MeasurePreserving (F g) ν ν := by
  let H : AddSubgroup (ℤ × ℤ) := {
    carrier := {g | MeasurePreserving (F g) ν ν}
    zero_mem' := (MeasurePreserving.id ν).congr (hF 0) (Eventually.of_forall fun y ↦ (hz y).symm)
    add_mem' := by
      intro g h hg hh
      exact (MeasurePreserving.comp hg hh).congr (hF (g+h)) (Eventually.of_forall <| ha g h)
    neg_mem' := by
      intro g hg
      change MeasurePreserving (F g) ν ν at hg
      refine ⟨hF (-g), ?_⟩
      conv_lhs => arg 2; rw [← hg.map_eq]
      rw [Measure.map_map (hF (-g)) (hF g), show F (-g) ∘ F g = id by
        ext y; simp only [comp_apply, ha, neg_add_cancel, hz, id_eq], Measure.map_id] }
  rintro ⟨i,j⟩
  change (i,j) ∈ H
  have e := H.add_mem (H.zsmul_mem (x := (1,0)) hx i) (H.zsmul_mem (x := (0,1)) hy j)
  simpa [Prod.smul_mk, zsmul_eq_mul] using e

private theorem good_lattice_domain {G : Type*} [AddMonoid G] [Countable G]
    [MeasurableSpace Ω] {μ : Measure Ω} (T : G → Ω → Ω) (S : G → Ω × X → Ω × X)
    (x₀ : X) (proj : ∀ g z, (S g z).1 = T g z.1) (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (h0 : ∀ᵐ ω ∂μ, ∀ x : X, S 0 (ω,x) = (ω,x))
    (hadd : ∀ g h, ∀ᵐ ω ∂μ, ∀ x : X, S g (S h (ω,x)) = S (g+h) (ω,x)) :
    ∃ B : Set Ω, MeasurableSet B ∧ (∀ᵐ ω ∂μ, ω ∈ B) ∧
      (∀ g, MapsTo (T g) B B) ∧ (∀ ω ∈ B, ∀ x, S 0 (ω,x) = (ω,x)) ∧
      (∀ ω ∈ B, ∀ g h x, S g (S h (ω,x)) = S (g+h) (ω,x)) := by
  have hμa : ∀ᵐ ω ∂μ, ∀ g h x, S g (S h (ω,x)) = S (g+h) (ω,x) :=
    ae_all_iff.2 fun g ↦ ae_all_iff.2 (hadd g)
  obtain ⟨b, hbμ, hbm, hb⟩ := (h0.and hμa).exists_measurable_mem
  let B := b ∩ ⋂ g, T g ⁻¹' b
  have hB : ∀ ω, ω ∈ B ↔ ω ∈ b ∧ ∀ g, T g ω ∈ b := by simp [B]
  refine ⟨B, hbm.inter (MeasurableSet.iInter fun g ↦ (hT g).measurable hbm), ?_, ?_,
    fun ω hω ↦ (hb ω ((hB ω).1 hω).1).1, fun ω hω ↦ (hb ω ((hB ω).1 hω).1).2⟩
  · filter_upwards [hbμ, ae_all_iff.2 (fun g ↦ (hT g).quasiMeasurePreserving.ae hbμ)] with ω hb' hh
    exact (hB _).2 ⟨hb',hh⟩
  · intro h ω hω
    obtain ⟨hwa,hw⟩ := (hB _).1 hω
    refine (hB _).2 ⟨hw h, fun g ↦ ?_⟩
    have he := congrArg Prod.fst ((hb ω hwa).2 g h x₀)
    simp only [proj] at he
    rw [he]; exact hw (g+h)

theorem exists_lattice_skew_lift [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X] [CompactSpace X]
    (x₀ : X) (μ : ProbabilityMeasure Ω) (T : (ℤ × ℤ) → Ω → Ω) (t : (ℤ × ℤ) → Ω → A)
    (act : A × X → X) (hT : ∀ g, MeasurePreserving (T g) (μ : Measure Ω) μ)
    (ht : ∀ g, Measurable (t g)) (ha : ∀ a, Continuous (fun x ↦ act (a,x)))
    (h0 : ∀ᵐ ω ∂(μ : Measure Ω), ∀ x : X, skew (T 0) (t 0) act (ω,x) = (ω,x))
    (hadd : ∀ g h, ∀ᵐ ω ∂(μ : Measure Ω), ∀ x : X,
      skew (T g) (t g) act (skew (T h) (t h) act (ω,x)) = skew (T (g+h)) (t (g+h)) act (ω,x)) :
    ∃ ν : ProbabilityMeasure (Ω × X), ν.map measurable_fst.aemeasurable = μ ∧
      ∀ g, MeasurePreserving (skew (T g) (t g) act) (ν : Measure (Ω × X)) ν := by
  classical
  let S (g : ℤ × ℤ) := skew (T g) (t g) act
  obtain ⟨B,hBm,hBae,hBin,hB0,hBadd⟩ := good_lattice_domain T S x₀ (by intros; rfl) hT h0 hadd
  let D := Option A
  let : TopologicalSpace D := ⊥
  let : DiscreteTopology D := ⟨rfl⟩
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let b (g : ℤ × ℤ) (ω : Ω) := if ω ∈ B then T g ω else ω
  let d (g : ℤ × ℤ) (ω : Ω) : D := if ω ∈ B then some (t g ω) else none
  let a : D × X → X := fun p ↦ Option.elim p.1 p.2 (fun i ↦ act (i,p.2))
  have hb (g : ℤ × ℤ) : Measurable (b g) := Measurable.ite hBm (hT g).measurable measurable_id
  have hd (g : ℤ × ℤ) : Measurable (d g) := Measurable.ite hBm
    ((measurable_of_countable (some : A → D)).comp (ht g)) measurable_const
  have ha' (i : D) : Continuous (fun x ↦ a (i,x)) := by cases i with
    | none => exact continuous_id
    | some j => exact ha j
  have htb (g : ℤ × ℤ) : MeasurePreserving (b g) (μ : Measure Ω) μ := by
    apply (hT g).congr (hb g)
    filter_upwards [hBae] with ω hω; simp [b,hω]
  let P (g : ℤ × ℤ) := skew (b g) (d g) a
  have hact : Measurable a := (continuous_prod_of_discrete_left.2 ha').measurable
  have hP (g : ℤ × ℤ) : Measurable (P g) := ((hb g).comp measurable_fst).prodMk
    (hact.comp (((hd g).comp measurable_fst).prodMk measurable_snd))
  have hS (g : ℤ × ℤ) : Measurable (S g) := ((hT g).measurable.comp measurable_fst).prodMk
    (hact.comp ((((measurable_of_countable (some : A → D)).comp (ht g)).comp measurable_fst).prodMk measurable_snd))
  have good {ω : Ω} (hω : ω ∈ B) (g : ℤ × ℤ) (x : X) : P g (ω,x) = S g (ω,x) := by
    simp [P,S,skew,b,d,a,hω]
  have bad {ω : Ω} (hω : ω ∉ B) (g : ℤ × ℤ) (x : X) : P g (ω,x) = (ω,x) := by
    simp [P,skew,b,d,a,hω]
  have hz (z : Ω × X) : P 0 z = z := by
    rcases z with ⟨ω,x⟩
    by_cases hω : ω ∈ B
    · exact (good hω 0 x).trans (hB0 ω hω x)
    · exact bad hω 0 x
  have hplus (g h : ℤ × ℤ) (z : Ω × X) : P g (P h z) = P (g+h) z := by
    rcases z with ⟨ω,x⟩
    by_cases hω : ω ∈ B
    · rw [good hω h, good hω (g+h)]
      exact (good (hBin h hω) g (act (t h ω,x))).trans (hBadd ω hω g h x)
    · rw [bad hω h, bad hω g, bad hω (g+h)]
  have hc : Function.Commute (P (1,0)) (P (0,1)) :=
    fun z ↦ (hplus (1,0) (0,1) z).trans (by rw [add_comm, ← hplus])
  obtain ⟨ν,hm,hx,hy⟩ := exists_invariant_discrete_skew_lift x₀ μ (htb (1,0)) (htb (0,1))
    (hd (1,0)) (hd (0,1)) ha' hc
  have pν : MeasurePreserving Prod.fst (ν : Measure (Ω × X)) (μ : Measure Ω) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hm⟩
  refine ⟨ν, hm, fun g ↦ (lattice_preserving hP hz hplus hx hy g).congr (hS g) ?_⟩
  filter_upwards [pν.quasiMeasurePreserving.ae hBae] with z hz'
  exact good hz' g z.2

end
end Erdos101.CompactLift
