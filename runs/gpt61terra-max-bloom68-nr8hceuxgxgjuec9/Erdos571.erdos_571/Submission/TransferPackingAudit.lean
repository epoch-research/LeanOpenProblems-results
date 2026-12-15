import Submission.TransferShadowMultiplicity
import Submission.TransferPathCount
import Submission.TransferGraphHeavy

/-!
# Nonvacuity and axiom audit for the elementary transfer ingredients

The complete graph on four vertices contains two explicitly different
ordered two-edge paths from `0` to `1`, with distinct physical interiors.
The example holds for every choice of raw-light thresholds, because length
2 has no proper contiguous subpath of length at least 2.
-/

open Finset SimpleGraph
open scoped Classical
open E571ThetaFamily E571TransferRawLightPaths

namespace E571TransferPackingAudit

/-- The ordered path `0-2-1`. -/
def pathA : Fin 3 → Fin 4 := ![0,2,1]

/-- The ordered path `0-3-1`. -/
def pathB : Fin 3 → Fin 4 := ![0,3,1]

noncomputable def examplePaths : Finset (Fin 3 → Fin 4) := {pathA, pathB}

/-- The example has two distinct labelled paths. -/
theorem examplePaths_card : examplePaths.card = 2 := by decide

theorem pathA_data : RootedPathData (⊤ : SimpleGraph (Fin 4)) 2 (by decide) 0 1 pathA := by
  unfold RootedPathData
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [pathA]
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [pathA, SimpleGraph.pathGraph_adj]

theorem pathB_data : RootedPathData (⊤ : SimpleGraph (Fin 4)) 2 (by decide) 0 1 pathB := by
  unfold RootedPathData
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [pathB]
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [pathB, SimpleGraph.pathGraph_adj]

/-- Both are actual injective paths in the host and are clean at length two. -/
theorem examplePaths_subset_clean (M : ℕ → ℕ) :
    examplePaths ⊆ cleanPaths (⊤ : SimpleGraph (Fin 4)) M 2 0 1 := by
  intro f hf
  simp only [examplePaths, Finset.mem_insert, Finset.mem_singleton] at hf
  have hfdata : RootedPathData (⊤ : SimpleGraph (Fin 4)) 2 (by decide) 0 1 f := by
    rcases hf with rfl | rfl
    · exact pathA_data
    · exact pathB_data
  apply (mem_cleanPaths _ _ _ _ _ _).mpr
  exact ⟨(mem_rawPaths _ _ _ _ _).mpr hfdata, properLight_two _ _ _⟩

/-- The chosen physical interiors are disjoint, not just distinct as
abstract labels. -/
theorem examplePaths_disjoint :
    ∀ f ∈ examplePaths, ∀ g ∈ examplePaths, f ≠ g →
      Disjoint (internalImage 2 (by decide) f) (internalImage 2 (by decide) g) := by
  decide

/-- A genuine two-path packing exists in a finite host for every threshold
function. -/
theorem nonvacuous_clean_packing (M : ℕ → ℕ) :
    ∃ S : Finset (Fin 3 → Fin 4),
      S ⊆ cleanPaths (⊤ : SimpleGraph (Fin 4)) M 2 0 1 ∧ S.card = 2 ∧
      ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (internalImage 2 (by decide) f) (internalImage 2 (by decide) g) :=
  ⟨examplePaths, examplePaths_subset_clean M, examplePaths_card, examplePaths_disjoint⟩

/-- At length three, the sum in the claimed load bound has two terms. -/
theorem loadBound_three (M : ℕ → ℕ) : loadBound M 3 = 2 * M 2 := by
  simp [loadBound, mu, Fin.sum_univ_two, Nat.two_mul]


/-- A pair of four-edge witnesses with a shared `v`, but different `u` and
central vertices.  They respect the five physical roles simultaneously. -/
def longPathA : Fin 5 → Fin 7 := ![0,1,2,3,4]
def longPathB : Fin 5 → Fin 7 := ![0,5,6,3,4]
def exampleRole : Fin 7 → Fin 5 := ![0,1,2,3,4,1,2]
def exampleThreshold (m : ℕ) : ℕ := 7^(m+1)+1
noncomputable def longPaths : Finset (Fin 5 → Fin 7) := {longPathA, longPathB}

theorem longPathA_data : RootedPathData (⊤ : SimpleGraph (Fin 7)) 4 (by decide) 0 4 longPathA := by
  unfold RootedPathData
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [longPathA]
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [longPathA, SimpleGraph.pathGraph_adj]

theorem longPathB_data : RootedPathData (⊤ : SimpleGraph (Fin 7)) 4 (by decide) 0 4 longPathB := by
  unfold RootedPathData
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all [longPathB]
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [longPathB, SimpleGraph.pathGraph_adj]

/-- The positional roles apply to every witness in this example. -/
theorem longPaths_roles : ∀ f ∈ longPaths, ∀ i, exampleRole (f i) = i := by
  intro f hf i
  simp only [longPaths, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl <;> fin_cases i <;> decide

/-- These thresholds really dominate raw whole-host path counts, without
restricting witnesses to the prescribed roles. -/
theorem longPath_light (f : Fin 5 → Fin 7) :
    E571TransferShadowPruning.LightUpTo (⊤ : SimpleGraph (Fin 7)) exampleThreshold 4 2 f := by
  intro a b _ _
  have h := Finset.card_le_univ
    (rawPaths (⊤ : SimpleGraph (Fin 7)) (b.val-a.val) (f a) (f b))
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  dsimp [exampleThreshold]
  omega

/-- A nonempty output of the complete fixed-shadow pruning pipeline on an
explicit graph, with all assumptions proved from its actual path data. -/
theorem nonvacuous_shadow_pruning :
    ∃ S : Finset (Fin 5 → Fin 7), S ⊆ longPaths ∧ S.Nonempty ∧
      ∀ f ∈ S, ∀ g ∈ S, f ≠ g →
        Disjoint (E571TransferShadowPruning.centerImage 2 (by decide) f)
          (E571TransferShadowPruning.centerImage 2 (by decide) g) := by
  have hdata : ∀ f ∈ longPaths,
      RootedPathData (⊤ : SimpleGraph (Fin 7)) 4 (by decide) 0 4 f := by
    intro f hf
    simp only [longPaths, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact longPathA_data
    · exact longPathB_data
  have hlight : ∀ f ∈ longPaths,
      E571TransferShadowPruning.LightUpTo (⊤ : SimpleGraph (Fin 7)) exampleThreshold 4 2 f :=
    fun f _ => longPath_light f
  obtain ⟨S, hsub, _, hdisj, _, hcount⟩ :=
    E571TransferShadowMultiplicity.prune_all_light_shadow_witnesses
      (⊤ : SimpleGraph (Fin 7)) exampleThreshold 2 (by decide) 0 4
      longPaths hdata hlight exampleRole longPaths_roles
  have hnonempty : S.Nonempty := by
    by_contra h
    have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hF : longPaths.card = 2 := by decide
    rw [hzero, hF] at hcount
    simp only [Finset.image_empty, Finset.card_empty, Nat.zero_mul, Nat.mul_zero] at hcount
    omega
  exact ⟨S, hsub, hnonempty, hdisj⟩

end E571TransferPackingAudit

#print axioms E571TransferSupportPruning.exists_disjoint_indexed_subfamily
#print axioms E571TransferRawLightPaths.exists_raw_light_path_packing
#print axioms E571TransferRawLightPaths.exists_raw_light_p_paths
#print axioms E571TransferRawLightPaths.exists_raw_light_path_avoiding
#print axioms E571TransferRawLightPaths.canonical_clean_path_packing
#print axioms E571TransferShadowPruning.prune_raw_light_shadow_with_roles
#print axioms E571TransferShadowMultiplicity.prune_all_light_shadow_witnesses
#print axioms E571TransferPathCount.allPaths_card_lower
#print axioms E571TransferGraphHeavy.rawHeavyPaths_le_cleanRich_add_twice_unclean
#print axioms E571TransferPackingAudit.nonvacuous_clean_packing

#print axioms E571TransferPackingAudit.nonvacuous_shadow_pruning
