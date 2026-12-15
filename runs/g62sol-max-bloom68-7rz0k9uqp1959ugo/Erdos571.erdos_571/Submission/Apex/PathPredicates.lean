import Submission.Apex.CriticalFamilies

/-! Finite ordered path families used for pruning and localization. -/

namespace Apex

open Finset SimpleGraph
open scoped Classical

set_option autoImplicit false

variable {W : Type*}

/-- The long path has `L` middle edges and two short apex edges. Every
contiguous subpath of length between `1` and `L` must be good. -/
def Clean (G : SimpleGraph W) (Good : ℕ → W → List W → Prop) (L : ℕ)
    (x : W) (p : List W) : Prop :=
  PathFrom G x (L+2) p ∧ ∀ pre mid post : List W, p = pre ++ mid ++ post →
    0 < mid.length → mid.length ≤ L → Good mid.length (pre.getLastD x) mid

variable [Fintype W]

/-- Ordered clean long paths, represented by their initial vertex and tail. -/
noncomputable def cleanPaths (G : SimpleGraph W) (Good : ℕ → W → List W → Prop) (L : ℕ) :
    Finset (W × List W) :=
  (univ ×ˢ CriticalFamily.words (L+2)).filter (fun p ↦ Clean G Good L p.1 p.2)

@[simp] theorem mem_cleanPaths {G : SimpleGraph W} {Good : ℕ → W → List W → Prop} {L : ℕ}
    {p : W × List W} : p ∈ cleanPaths G Good L ↔ Clean G Good L p.1 p.2 := by
  simp only [cleanPaths, mem_filter, mem_product, mem_univ, true_and, CriticalFamily.mem_words]
  exact ⟨And.right, fun h ↦ ⟨h.1.length_eq,h⟩⟩

/-- Admissible paths whose whole ordered endpoint fibre exceeds the cutoff. -/
noncomputable def criticalPaths (G : SimpleGraph W) (Good : ℕ → W → List W → Prop)
    (t cut : ℕ) : Finset (W × List W) :=
  (univ ×ˢ CriticalFamily.words t).filter (fun p ↦ CriticalFamily.Admissible G Good t p.1 p.2 ∧
    cut < (CriticalFamily.fibre (CriticalFamily.Admissible G Good) t p.1 (p.2.getLastD p.1)).card)

@[simp] theorem mem_criticalPaths {G : SimpleGraph W} {Good : ℕ → W → List W → Prop} {t cut : ℕ}
    {p : W × List W} : p ∈ criticalPaths G Good t cut ↔
      CriticalFamily.Admissible G Good t p.1 p.2 ∧
      cut < (CriticalFamily.fibre (CriticalFamily.Admissible G Good) t p.1 (p.2.getLastD p.1)).card := by
  simp only [criticalPaths, mem_filter, mem_product, mem_univ, true_and, CriticalFamily.mem_words]
  exact ⟨And.right, fun h ↦ ⟨h.1.1.length_eq,h⟩⟩

end Apex
