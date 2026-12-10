import Submission.Certificate

/-! Finite edge repairs pull back along injective graph homomorphisms. -/

open SimpleGraph
namespace Erdos74.Cert
universe u v
lemma CheapOn.pullback {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq W] {U : Finset V} {k : ℕ}
    (g : G →g H) (hg : Function.Injective g) (h : CheapOn H (U.image g) k) :
    CheapOn G U k := by
  classical
  obtain ⟨F, hF, c, hc⟩ := h
  let D := F.preimage (Sym2.map g) (Sym2.map.injective hg).injOn
  refine ⟨D, ?_, c ∘ g, ?_⟩
  · dsimp only [D]; rw [Finset.card_preimage]
    exact (Finset.card_filter_le ..).trans hF
  · intro x y hx hy hxy he
    exact hc _ _ (Finset.mem_image_of_mem g hx) (Finset.mem_image_of_mem g hy) (g.map_rel hxy)
      (fun h => he (Finset.mem_preimage.mpr h))
end Erdos74.Cert
