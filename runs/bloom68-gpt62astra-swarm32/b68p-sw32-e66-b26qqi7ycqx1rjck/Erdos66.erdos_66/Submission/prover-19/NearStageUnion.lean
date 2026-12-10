import FormalConjecturesUtil

/-! # A stage exception estimate with two different entropies

`F` is an exceptional event controlled on the coarse partition and is paid only once.
The auxiliary error events `D n` are constant on a finer signature partition. The true
bad events `E n` need not be constant there (deterministic centering/loop errors can
vary within a signature class).
-/
namespace Erdos66.NearStageUnion
open Finset MeasureTheory

/-- Compress before summing the off-gate tail probabilities. -/
theorem stage_le {Ω I Sig : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [DecidableEq Sig] (s : Finset I) (σ : I → Sig) (F : Set Ω) (E D : I → Set Ω)
    (hED : ∀ n ∈ s, E n ⊆ D n ∪ F)
    (hsig : ∀ n ∈ s, ∀ n' ∈ s, σ n = σ n' → D n = D n') {b : ℝ}
    (hD : ∀ n ∈ s, μ.real (D n \ F) ≤ b) :
    μ.real (⋃ n ∈ s, E n) ≤ μ.real F + (s.image σ).card * b := by
  classical
  let code := s.image σ
  let r (a : code) : I := Classical.choose (mem_image.mp a.2)
  have hr (a : code) : r a ∈ s ∧ σ (r a) = a := Classical.choose_spec (mem_image.mp a.2)
  have cover : (⋃ n ∈ s, E n) ⊆ F ∪ ⋃ a : code, (D (r a) \ F) := by
    rintro ω hw
    obtain ⟨n, hn, hen⟩ := Set.mem_iUnion₂.mp hw
    rcases (hED n hn hen) with hd | hf
    · by_cases hf : ω ∈ F
      · exact Or.inl hf
      · let a : code := ⟨σ n, mem_image_of_mem σ hn⟩
        refine Or.inr (Set.mem_iUnion.mpr ⟨a, ?_, hf⟩)
        rwa [← hsig n hn (r a) (hr a).1 (hr a).2.symm]
    · exact Or.inl hf
  calc
    _ ≤ μ.real (F ∪ ⋃ a : code, (D (r a) \ F)) := measureReal_mono cover
    _ ≤ μ.real F + μ.real (⋃ a : code, (D (r a) \ F)) := measureReal_union_le ..
    _ ≤ _ := by
      gcongr
      have hi : μ.real (⋃ a : code, (D (r a) \ F)) ≤ ∑ a : code, μ.real (D (r a) \ F) := by
        simpa using measureReal_biUnion_finset_le (μ := μ)
          (univ : Finset code) (fun a ↦ D (r a) \ F)
      exact hi.trans ((sum_le_sum (s := univ) fun a _ ↦ hD (r a) (hr a).1).trans_eq (by simp [code]))

end Erdos66.NearStageUnion
