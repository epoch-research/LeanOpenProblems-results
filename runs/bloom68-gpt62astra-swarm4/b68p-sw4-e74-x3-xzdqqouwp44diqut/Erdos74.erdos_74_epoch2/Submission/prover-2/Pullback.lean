import Submission.Certificate

/-! Pulling an edge repair back along an injective homomorphism. -/

open SimpleGraph

namespace Erdos74.Cert

/-- Local graph repair is inherited under injective homomorphisms. -/
theorem CheapOn.pullback {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableEq W] (g : G →g H) (hg : Function.Injective g)
    {U : Finset V} {k : ℕ} (h : CheapOn H (U.image g) k) : CheapOn G U k := by
  classical
  obtain ⟨F, hF, c, hc⟩ := h
  let D := F.preimage (Sym2.map g) (Sym2.map.injective hg).injOn
  refine ⟨D, ?_, c ∘ g, ?_⟩
  · change (F.preimage ..).card ≤ _
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le ..).trans hF
  · intro x y hx hy hxy hf
    apply hc (g x) (g y) (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) (g.map_rel hxy)
    intro he
    exact hf (Finset.mem_preimage.mpr he)

end Erdos74.Cert
