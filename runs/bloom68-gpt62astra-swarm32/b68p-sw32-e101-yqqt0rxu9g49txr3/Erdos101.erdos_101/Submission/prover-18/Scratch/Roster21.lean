import Submission.Scratch.RelativeStable21

/-! Concrete load and forbidden-rank applications on the countable bit cube. -/
noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped Topology
namespace RelativeStableRoster
abbrev Bits := ℕ → Bool
variable {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  {ι : Type*} {l : Filter ι} [l.NeBot] {p : ι → ProbabilityMeasure (X × Bits)}
  {μ : ProbabilityMeasure (X × Bits)} {P : ProbabilityMeasure X}

def weight (c : Bool) : ℝ := if c then 1 else 0

def load (I : X → Finset ℕ) (z : X × Bits) : ℝ := ∑ j ∈ I z.1, weight (z.2 j)

/-- The integral of the number of marked roster members converges, with no uniform cap
on the size of the roster. -/
theorem tendsto_load (hp : Tendsto p l (𝓝 μ)) (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P)
    {I : X → Finset ℕ} (hI : Measurable I) (hb : Integrable (fun x => ((I x).card : ℝ)) (P : Measure X)) :
    Tendsto (fun i => ∫ z, load I z ∂(p i : Measure (X × Bits))) l
      (𝓝 (∫ z, load I z ∂(μ : Measure (X × Bits)))) := by
  have hw : Continuous weight := continuous_of_discreteTopology
  refine E101Relative.tendsto_integral_of_fiber_continuous hp hP (f := load I) ?_ ?_ hb ?_
  · intro k
    exact ((measurable_of_countable (fun s : Finset ℕ => ∑ j ∈ s, weight (k j))).comp hI).aemeasurable
  · refine ae_of_all _ fun x => ?_
    change Continuous (fun k : Bits => ∑ j ∈ I x, weight (k j))
    exact continuous_finsetSum (I x) fun j _ => hw.comp (continuous_apply j)
  · refine ae_of_all _ fun x k => ?_
    calc
      _ ≤ ∑ j ∈ I x, ‖weight (k j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ I x, (1 : ℝ) := Finset.sum_le_sum fun j _ => by cases k j <;> simp [weight]
      _ = _ := by simp

def allOn (I : Finset ℕ) : Set Bits := ⋂ j ∈ I, (fun b : Bits => b j) ⁻¹' {true}

theorem clopen_allOn (I : Finset ℕ) : IsClopen (allOn I) :=
  isClopen_biInter_finset fun j _ => (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply j)

/-- `B j` is any Borel predicate (e.g. full rank) on the base for a fixed finite tuple. -/
theorem ae_no_bad_tuple (hp : Tendsto p l (𝓝 μ)) (hP : ∀ i, (p i).map measurable_fst.aemeasurable = P)
    {J : Type*} [Countable J] (I : J → Finset ℕ) {B : J → Set X} (hB : ∀ j, MeasurableSet (B j))
    (hz : ∀ j, ∃ᶠ i in l, (p i : Measure (X × Bits)) (B j ×ˢ allOn (I j)) = 0) :
    ∀ᵐ z ∂(μ : Measure (X × Bits)), ∀ j, z.1 ∈ B j → ¬∀ n ∈ I j, z.2 n = true := by
  have h := E101Relative.ae_avoid_of_clopen_fibers hp hP
    (fun j => (hB j).prod (clopen_allOn (I j)).isClosed.measurableSet) ?_ hz
  · filter_upwards [h] with z hz j hb ht
    exact hz j ⟨hb, by simpa [allOn] using ht⟩
  · intro j
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ B j
    · have he : Prod.mk x ⁻¹' (B j ×ˢ allOn (I j)) = allOn (I j) := by ext; simp [hx]
      rw [he]; exact clopen_allOn _
    · have he : Prod.mk x ⁻¹' (B j ×ˢ allOn (I j)) = ∅ := by ext; simp [hx]
      rw [he]; exact isClopen_empty

end RelativeStableRoster
