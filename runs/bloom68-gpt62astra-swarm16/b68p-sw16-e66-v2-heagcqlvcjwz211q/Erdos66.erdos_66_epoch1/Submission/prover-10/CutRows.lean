import Submission.ScheduleAdapter
import Submission.GraphGround

/-! # Cutoff for the fixed scheduled near rows

Chain epochs are numbered from zero; the corresponding physical stages are one
larger. Both offsets in the row list are bounded independently of the chain.
-/

namespace Erdos66.Stream.CutRows
open Finset Filter Erdos66.Sliding
noncomputable section
variable {Good : ℕ → ℕ → Prop} {F : ℕ → ℝ} (s : Chain Good F)

/-- Definitionally `ScheduledHalf.TStage`, without importing its analytic estimates. -/
def TStage (J : ℕ) : Finset (ℕ × ℕ) :=
  ((((range 2) ×ˢ (range 2049)).image (fun de ↦ (J-de.1-de.2, J-de.1))).filter
    (fun ij ↦ s.hi ij.2 ≤ ij.1)).image (fun ij ↦ (ij.1+1, ij.2+1))

/-- The maximal backward displacement is `1 + 2048` chain epochs. -/
theorem cutoff_of_mem_TStage {cut J : ℕ} (hJ : cut + 2049 ≤ J)
    {u : ℕ × ℕ} (hu : u ∈ TStage s J) : cut+1 ≤ u.1 ∧ cut+1 ≤ u.2 := by
  obtain ⟨ij, hij, rfl⟩ := mem_image.mp hu
  obtain ⟨de, hde, rfl⟩ := mem_image.mp (mem_filter.mp hij).1
  obtain ⟨hd, he⟩ := mem_product.mp hde
  simp only [mem_range] at hd he
  dsimp only
  omega

theorem eventually_TStage_cutoff (cut : ℕ) :
    ∀ᶠ J : ℕ in atTop, ∀ u ∈ TStage s J, cut+1 ≤ u.1 ∧ cut+1 ≤ u.2 := by
  filter_upwards [eventually_ge_atTop (cut + 2049)] with J hJ u hu
  exact cutoff_of_mem_TStage s hJ hu

/-- A fixed row list works for every horizon and target; only `n ≤ N` is needed. -/
theorem graph_supported {C : Configuration} {cut J n N : ℕ} (hJ : cut + 2049 ≤ J)
    (hn : n ≤ N) {e : Finset Key}
    (he : e ∈ C.graphKeys s.stage (fun u ↦ u ∈ TStage s J ∨ u.swap ∈ TStage s J) n) :
    e ⊆ Ground.ground C (cut+1) N :=
  Ground.graph_supported_symm (fun _ hu ↦ cutoff_of_mem_TStage s hJ hu) hn he

/-- Ground support in the cellwise form, uniformly in the finite model horizon `N`. -/
theorem eventually_graph_supported (S : ℕ → Finset ℕ) (col : ℕ → ℕ → ℕ) (cut : ℕ) :
    let C := s.config S col
    ∀ᶠ J : ℕ in atTop, ∀ N, ∀ n ∈ C.cell (J+1), n ≤ N →
      ∀ e ∈ C.graphKeys s.stage (fun u ↦ u ∈ TStage s J ∨ u.swap ∈ TStage s J) n,
        e ⊆ Ground.ground C (cut+1) N := by
  dsimp only
  filter_upwards [eventually_TStage_cutoff s cut] with J hJ N n _ hn e he
  exact Ground.graph_supported_symm hJ hn he

end
end Erdos66.Stream.CutRows
