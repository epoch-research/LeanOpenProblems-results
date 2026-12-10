import Submission.Certificate

/-! # Pulling a local bipartition back under an injective graph map -/

open SimpleGraph
namespace Erdos74.Cert

theorem CheapOn.pullback {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (g : G →g H) (hg : Function.Injective g) {U : Finset V} {k : ℕ} [DecidableEq W]
    (h : CheapOn H (U.image g) k) : CheapOn G U k := by
  classical
  obtain ⟨F, hF, c, hc⟩ := h
  let pre := F.preimage (Sym2.map g) (Sym2.map.injective hg).injOn
  refine ⟨pre, ?_, c ∘ g, ?_⟩
  · dsimp [pre]; rw [Finset.card_preimage]; exact (Finset.card_filter_le ..).trans hF
  · intro x y hx hy hxy hn
    exact hc _ _ (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy) (g.map_adj hxy)
      (fun hm => hn (Finset.mem_preimage.mpr hm))

end Erdos74.Cert
