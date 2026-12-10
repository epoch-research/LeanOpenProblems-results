import FormalConjecturesUtil

/-! Converting the edge-arrow property into the two conclusions on a witness graph. -/

namespace Erdos595.Static

universe u

open SimpleGraph

theorem bad_of_mono {V : Type u} (G : SimpleGraph V)
    (h : ∀ c : V → V → ℕ, ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
      c x y = c y z ∧ c y z = c x z) :
    ¬∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i := by
  classical
  rintro ⟨H, hH, hG⟩
  have h₁ {x y : V} (hxy : G.Adj x y) : ∃ i, (H i).Adj x y := by
    exact SimpleGraph.iSup_adj.mp (hG ▸ hxy)
  let c (x y : V) : ℕ := if hxy : G.Adj x y then (h₁ hxy).choose else 0
  have hc {x y : V} (hxy : G.Adj x y) : (H (c x y)).Adj x y := by
    simpa only [c, dif_pos hxy] using (h₁ hxy).choose_spec
  obtain ⟨x, y, z, xy, yz, xz, h₁', h₂'⟩ := h c
  apply hH (c y z) {x, y, z}
  apply SimpleGraph.is3Clique_triple_iff.mpr
  exact ⟨h₁' ▸ hc xy, h₂'.symm ▸ hc xz, hc yz⟩

/-- Coloring by the first endpoint rules out a countable witness. -/
theorem infinite_of_mono {V : Type u} (G : SimpleGraph V)
    (h : ∀ c : V → V → ℕ, ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
      c x y = c y z ∧ c y z = c x z) : Infinite V := by
  classical
  by_contra hv
  have : Finite V := Finite.of_not_infinite hv
  obtain ⟨f, hf⟩ := exists_injective_nat V
  obtain ⟨x, y, z, xy, _, _, hxy, _⟩ := h fun a _ => f a
  exact xy.ne (hf hxy)

end Erdos595.Static
