import Submission.E101.Field.PeriodsTests

/-! # Countable basis charts of the public name span

`Display` uses homogeneous vector representatives and a *single* real camera.
`Presents` says that its restriction to public coordinates is a chart of the
actual span. It does not require injectivity after scalar extension to `ℝ`.
Both basis and coefficient choices below are made by countable Borel tests.
-/
namespace E101.Camera
open Process Periods MeasureTheory Function Module Submodule Matrix
noncomputable section

abbrev V (k : Subfield ℝ) (m : ℕ) := Fin m → k

structure Display (k : Subfield ℝ) (m : ℕ) : Type where
  q : Flag → V k m
  col : Fin m → Col

namespace Display
variable {k : Subfield ℝ} {m : ℕ} (F : Display k m)

/-- Camera over the reals and its restriction to public coordinate vectors. -/
def camera : (Fin m → ℝ) →ₗ[ℝ] Col := Fintype.linearCombination ℝ F.col
def synth : V k m →ₗ[k] Col := Fintype.linearCombination k F.col

/-- The same camera as an ordinary `3 × m` matrix (columns, not rows). -/
def matrix : Matrix (Fin 3) (Fin m) ℝ := fun i j => F.col j i

theorem matrix_mulVec (v : Fin m → ℝ) : F.matrix *ᵥ v = F.camera v := by
  funext i
  change (∑ j, F.col j i * v j) = (∑ j, v j • F.col j) i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem camera_public (v : V k m) : F.camera (fun j => (v j : ℝ)) = F.synth v := rfl

structure Presents (x : Flag → Col) : Prop where
  faithful : Injective F.synth
  range_eq : LinearMap.range F.synth = NameSpan k x
  read (i : Flag) : F.synth (F.q i) = x i

variable {F} {x : Flag → Col}

theorem Presents.span (H : F.Presents x) : span k (Set.range F.q) = ⊤ := by
  apply map_injective_of_injective H.faithful
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, H.range_eq]
  exact congrArg (fun f : Flag → Col => Submodule.span k (Set.range f)) (funext H.read)

end Display

/-- Choose a countable witness measurably; no correctness assertion on the
locus where there is none. In particular no search through real matrices. -/
theorem countable_choice {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A] [Countable A] [Nonempty A]
    (P : Ω → A → Prop) (hP : ∀ a, Measurable fun z => P z a) :
    ∃ f : Ω → A, Measurable f ∧ ∀ z, (∃ a, P z a) → P z (f z) := by
  classical
  obtain ⟨e,onto⟩ := exists_surjective_nat A
  let test z n := P z (e n) ∨ ¬ ∃ a, P z a
  have ex z : ∃ n, test z n := by
    by_cases h : ∃ a, P z a
    · obtain ⟨n,hn⟩ := onto.exists.mp h; exact ⟨n,Or.inl hn⟩
    · exact ⟨0,Or.inr h⟩
  exact ⟨fun z => e (Nat.find (ex z)), (measurable_of_countable e).comp
    (measurable_find ex fun n => ((hP _).or (Measurable.exists hP).not).setOf),
    fun z h => (Nat.find_spec (ex z)).resolve_right (not_not_intro h)⟩

variable {k : Subfield ℝ} {m : ℕ}

/-- An ordered basis *from the names*. The padded zero cannot occur in a
nonempty independent tuple. -/
def BasisTest (k : Subfield ℝ) (x : Flag → Col) (b : Fin m → Flag) : Prop :=
  LinearIndependent k (x ∘ b) ∧ ∀ i, ∃ c : V k m, Fintype.linearCombination k (x ∘ b) c = x i

theorem basisTest_iff (x : Flag → Col) : (∃ b : Fin m → Flag, BasisTest k x b) ↔
    FiniteDimensional k (NameSpan k x) ∧ finrank k (NameSpan k x) = m := by
  constructor
  · rintro ⟨b,li,h⟩
    have he : NameSpan k x = span k (Set.range (x ∘ b)) := le_antisymm
      (span_le.mpr (Set.range_subset_iff.mpr fun i => (mem_span_range_iff_exists_fun k).mpr (h i)))
      (span_mono (Set.range_comp_subset_range ..))
    rw [he]; exact ⟨Module.Finite.span_of_finite _ (Set.finite_range _), (finrank_span_eq_card li).trans (Fintype.card_fin m)⟩
  · rintro ⟨_,rfl⟩
    obtain ⟨f,hf,he,li⟩ := exists_fun_fin_finrank_span_eq k (Set.range x)
    choose b hb using hf
    have eqn : x ∘ b = f := funext hb
    refine ⟨b,eqn ▸ li,fun i => (mem_span_range_iff_exists_fun k (v := x ∘ b)).mp ?_⟩
    rw [eqn,he]; exact subset_span ⟨i,rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] [Countable k] {X : Ω → Flag → Col}

omit [Countable k] in
theorem measurable_combination {B : Ω → Fin m → Col} (hB : ∀ j, Measurable fun z => B z j) (c : V k m) :
    Measurable fun z => Fintype.linearCombination k (B z) c := by
  simp only [Fintype.linearCombination_apply]
  exact Finset.measurable_sum _ fun j _ => (hB j).const_smul (c j : ℝ)

theorem measurable_basisTest (hX : ∀ i, Measurable fun z => X z i) (b : Fin m → Flag) :
    Measurable fun z => BasisTest k (X z) b := by
  let S z := Fintype.linearCombination k (X z ∘ b)
  have ms c : Measurable fun z => S z c := measurable_combination (fun j => hX (b j)) c
  simp only [BasisTest,linearIndependent_iff_injective_fintypeLinearCombination,Function.Injective]
  exact (Measurable.forall fun a => .forall fun c => ((ms a).eq (ms c)).imp measurable_const).and
    (.forall fun i => .exists fun c => (ms c).eq (hX i))

/-- Total measurable presentations on the exact-rank stratum (with harmless
fallbacks outside it). The tuple can change completely on rerooting. -/
theorem exists_display (m : ℕ) (hX : ∀ i, Measurable fun z => X z i) :
    ∃ F : Ω → Display k m, (∀ i, Measurable fun z => (F z).q i) ∧ (∀ j, Measurable fun z => (F z).col j) ∧
      ∃ b : Ω → Fin m → Flag, Measurable b ∧ (∀ z, (F z).col = X z ∘ b z) ∧
        ∀ z, (∃ a : Fin m → Flag, BasisTest k (X z) a) → BasisTest k (X z) (b z) ∧ (F z).Presents (X z) := by
  classical
  obtain ⟨b,mb,hb⟩ := countable_choice _ (fun b : Fin m → Flag => measurable_basisTest (k := k) hX b)
  let B z := X z ∘ b z
  have mx : Measurable (fun p : Ω × Flag => X p.1 p.2) := measurable_from_prod_countable_left hX
  have mB j : Measurable fun z => B z j := mx.comp (measurable_id.prodMk ((measurable_pi_apply j).comp mb))
  choose q mq hq using fun i => countable_choice (fun z (c : V k m) => Fintype.linearCombination k (B z) c = X z i)
    (fun c => (measurable_combination mB c).eq (hX i))
  refine ⟨fun z => ⟨fun i => q i z,B z⟩,mq,mB,b,mb,fun _ => rfl,fun z hz => ⟨hb z hz,?_⟩⟩
  have h := hb z hz
  exact ⟨linearIndependent_iff_injective_fintypeLinearCombination.mp h.1, by
    rw [Display.synth,Fintype.range_linearCombination]
    change span k (Set.range (X z ∘ b z)) = span k (Set.range (X z))
    apply le_antisymm (span_mono (Set.range_comp_subset_range ..))
    exact span_le.mpr (Set.range_subset_iff.mpr fun i => (mem_span_range_iff_exists_fun k).mpr (h.2 i)),
    fun i => hq i z (h.2 i)⟩

end
end E101.Camera
