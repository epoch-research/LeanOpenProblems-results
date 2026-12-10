import Mathlib

namespace Erdos74
open SimpleGraph Set

/-- Compactness of the product of finite color sets. -/
theorem fourColor_of_finite {V : Type*} (G : SimpleGraph V)
    (hf : ∀ s : Finset V, (G.induce (s : Set V)).Colorable 4) : G.Colorable 4 := by
  classical
  let U (e : V × V) : Set (V → Fin 4) := {c | G.Adj e.1 e.2 → c e.1 ≠ c e.2}
  have hU (e : V × V) : IsClosed (U e) := by
    change IsClosed ((fun c : V → Fin 4 => (c e.1, c e.2)) ⁻¹' {p | G.Adj e.1 e.2 → p.1 ≠ p.2})
    exact (isClosed_discrete _).preimage ((continuous_apply e.1).prodMk (continuous_apply e.2))
  have hfin (s : Finset (V × V)) : (⋂ e ∈ s, U e).Nonempty := by
    let t := s.image Prod.fst ∪ s.image Prod.snd
    obtain ⟨col⟩ := hf t
    refine ⟨fun v => if hv : v ∈ t then col ⟨v, hv⟩ else 0, mem_iInter₂.mpr ?_⟩
    intro e he ha
    have hx : e.1 ∈ t := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    have hy : e.2 ∈ t := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    change (if hv : e.1 ∈ t then col ⟨_, hv⟩ else 0) ≠ (if hv : e.2 ∈ t then col ⟨_, hv⟩ else 0)
    simpa only [dif_pos hx, dif_pos hy] using col.valid (v := ⟨_, hx⟩) (w := ⟨_, hy⟩) ha
  obtain ⟨c, hc⟩ := CompactSpace.iInter_nonempty hU hfin
  exact ⟨Coloring.mk c fun {x y} hxy => mem_iInter.mp hc (x, y) hxy⟩

end Erdos74
