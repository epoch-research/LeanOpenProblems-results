import Mathlib

/-! # Measurable tests on coefficient kernels

Measurability of independence is useful when a sampler supplies conditional
identities in the order `a.e. root, a.e. pair`. We prove it, rather than
postulate joint measurability of a predicate quantifying over Borel sets.
-/

namespace E101.FitLaw
open MeasureTheory Measure ProbabilityTheory MeasurableSpace Set
noncomputable section

variable {T E B C : Type*} [MeasurableSpace T] [MeasurableSpace E] [MeasurableSpace B] [MeasurableSpace C]

/-- Equality of finite kernels is a measurable event on a countably generated
target: test finite intersections from a countable generating sequence. -/
theorem measurableSet_eq_finiteKernel [CountablyGenerated B] (K L : Kernel T B)
    [IsFiniteKernel K] : MeasurableSet {x | K x = L x} := by
  let s (u : Finset ℕ) := ⋂ n ∈ u, natGeneratingSequence B n
  have ms (u) : MeasurableSet (s u) := MeasurableSet.biInter u.countable_toSet fun n _ ↦ measurableSet_natGeneratingSequence (α := B) n
  have gen : ‹MeasurableSpace B› = generateFrom (range s) := by
    apply le_antisymm _ (generateFrom_le (by rintro _ ⟨u,rfl⟩; exact ms u))
    rw [← generateFrom_natGeneratingSequence B]
    apply generateFrom_mono
    rintro _ ⟨n,rfl⟩; exact ⟨{n},by simp [s]⟩
  have piS : IsPiSystem (range s) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ _
    exact ⟨u ∪ v,by ext b; simp [s,or_imp,forall_and]⟩
  have h (x : T) : K x = L x ↔ ∀ u, K x (s u) = L x (s u) := by
    constructor
    · intro e; rw [e]; simp
    · intro H
      apply ext_of_generate_finite (range s) gen piS (by rintro _ ⟨u,rfl⟩; exact H u)
      simpa [s] using H ∅
  simp_rw [h, ofPred_forall]
  exact MeasurableSet.iInter fun u ↦ measurableSet_eq_fun (K.measurable_coe (ms u)) (L.measurable_coe (ms u))

/-- Map a kernel by a jointly measurable reading which depends on the parameter. -/
def readKernel (K : Kernel T E) [IsSFiniteKernel K] (f : T × E → B) (hf : Measurable f) : Kernel T B where
  toFun x := (K x).map (fun c ↦ f (x,c))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s ms
    convert! Kernel.measurable_kernel_prodMk_left (κ := K) (hf ms) using 1
    funext x; exact Measure.map_apply (hf.comp measurable_prodMk_left) ms

instance (K : Kernel T E) [IsMarkovKernel K] (f : T × E → B) (hf : Measurable f) : IsMarkovKernel (readKernel K f hf) where
  isProbabilityMeasure _ := isProbabilityMeasure_map (hf.comp measurable_prodMk_left).aemeasurable

/-- Measurability of the actual Mathlib `IndepFun` assertion, for varying
readings and varying law. No assumption about independence across parameters. -/
theorem measurableSet_indepFun_kernel [CountablyGenerated (B × C)] (K : Kernel T E) [IsMarkovKernel K]
    {f : T × E → B} {g : T × E → C} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | IndepFun (fun c ↦ f (x,c)) (fun c ↦ g (x,c)) (K x)} := by
  let J := readKernel K _ (hf.prodMk hg)
  let P := (readKernel K f hf).prod (readKernel K g hg)
  have eqn (x : T) : IndepFun (fun c ↦ f (x,c)) (fun c ↦ g (x,c)) (K x) ↔ J x = P x := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (f := fun c ↦ f (x,c)) (g := fun c ↦ g (x,c)) (hf.comp measurable_prodMk_left).aemeasurable
      (hg.comp measurable_prodMk_left).aemeasurable]; dsimp only [P]; rw [Kernel.prod_apply]; rfl
  simp_rw [eqn]; exact measurableSet_eq_finiteKernel J P

end
end E101.FitLaw
