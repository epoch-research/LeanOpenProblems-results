import FormalConjecturesUtil

/-! # From pair-color Ramsey obstruction to triangle-free graph covers -/

namespace E595
open SimpleGraph

private theorem color_of_cover {V : Type*} {G : SimpleGraph V}
    (h : ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) :
    ∃ c : V → V → ℕ,
      ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → c x y = c x z → c x y ≠ c y z := by
  classical
  obtain ⟨H, hfree, rfl⟩ := h
  let color (e : Sym2 V) : ℕ := if he : ∃ i, e ∈ (H i).edgeSet then he.choose else 0
  have he {x y : V} (hxy : (⨆ i, H i).Adj x y) : (H (color s(x, y))).Adj x y := by
    have hex : ∃ i, s(x, y) ∈ (H i).edgeSet := iSup_adj.mp hxy
    simp only [color, dif_pos hex]
    exact hex.choose_spec
  refine ⟨fun x y => color s(x, y), ?_⟩
  intro x y z hxy hxz hyz h₁ h₂
  dsimp only at h₁ h₂
  exact hfree (color s(x, y)) {x,y,z} (is3Clique_triple_iff.mpr
    ⟨he hxy, h₁.symm ▸ he hxz, h₂.symm ▸ he hyz⟩)

/-- Lift the small-universe witness and convert color obstruction to cover obstruction. -/
theorem finish.{u} (h : ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
    ∀ c : V → V → ℕ, ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      c x y = c x z ∧ c x y = c y z) :
    ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ¬(∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) := by
  classical
  obtain ⟨V,G,hfree,htri⟩ := h
  have infi : Infinite V := by
    by_contra hn
    let _ := Finite.of_not_infinite hn
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat V
    obtain ⟨x,y,z,hxy,_,_,_,hc⟩ := htri (fun x _ => f x)
    exact hxy.ne (hf hc)
  let E : ULift.{u} V ↪ V := Equiv.ulift.toEmbedding
  let K := G.comap E
  refine ⟨ULift.{u} V, inferInstance, K,
    hfree.comap (SimpleGraph.Embedding.comap E G).isContained, ?_⟩
  intro hc
  obtain ⟨c,hn⟩ := color_of_cover hc
  obtain ⟨x,y,z,hxy,hxz,hyz,h₁,h₂⟩ := htri (fun x y => c (ULift.up x) (ULift.up y))
  exact hn (ULift.up x) (ULift.up y) (ULift.up z) hxy hxz hyz h₁ h₂

end E595
