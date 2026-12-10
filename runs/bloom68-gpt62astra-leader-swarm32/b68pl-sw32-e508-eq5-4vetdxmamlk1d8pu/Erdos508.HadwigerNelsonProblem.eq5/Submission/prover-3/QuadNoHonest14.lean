import Submission.QuadShell9
import Submission.C4NoSingle14

open Set SimpleGraph
namespace HN.HonestLF

/-- There is no honest four-cycle at any point with a spare hue. The three-state shell
classification rules out both diagonal states having interior; the surviving single
diagonal, together with the spare hue, is independently forbidden by the finite template. -/
theorem no_honest_quad (U : Fin 5 → Set ℂ)
    (ho : ∀ i, IsOpen (U i)) (hd : Dense (⋃ i, U i))
    (hind : ∀ i, ∀ {x y : ℂ}, x∈U i → y∈U i → dist x y≠1)
    {p : ℂ} (c : (cycleGraph 4).Copy (graph (fun i => closure (U i)) p))
    {e : Fin 5} (he : p ∉ closure (U e))
    (ex : Exclusion (fun i => closure (U i)) p)
    (tr : Transverse (fun i => closure (U i)) p)
    (gaps : MixedGaps (fun i => closure (U i)) p e) (obs : PhaseObstruction) : False := by
  let F := fun i => closure (U i)
  have hF : ∀ i, IsClosed (F i) := fun _ => isClosed_closure
  obtain ⟨hne,-⟩ := quad_enum hF c he
  obtain ⟨hT,hcov⟩ := quad_type_cover hF c he ex
  rcases one_type_dense hT hcov (quad_no_mixed hF c he ex tr gaps obs) with h|h
  · apply no_single_diagonal_shell U ho hd hind p (c.injective.ne (show (0 : Fin 4) ≠ 2 by decide)) (hne 0) (hne 2)
    apply h.mono
    rintro u (hu|hu)
    · exact Or.inl (interior_subset (s:=phaseType F p c e 0) hu)
    · exact Or.inr (interior_subset (s:=phaseType F p c e 1) hu)
  · apply no_single_diagonal_shell U ho hd hind p (c.injective.ne (show (1 : Fin 4) ≠ 3 by decide)) (hne 1) (hne 3)
    apply h.mono
    rintro u (hu|hu)
    · exact Or.inl (interior_subset (s:=phaseType F p c e 0) hu)
    · exact Or.inr (interior_subset (s:=phaseType F p c e 2) hu)

end HN.HonestLF
