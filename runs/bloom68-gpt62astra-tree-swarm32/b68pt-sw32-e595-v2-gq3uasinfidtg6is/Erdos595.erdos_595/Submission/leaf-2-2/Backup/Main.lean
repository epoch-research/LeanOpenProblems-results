import Submission.Backup.Run

/-! Construct the required graph and read off the obstruction. -/
namespace Erdos595.Backup

open SimpleGraph

theorem counterexample : ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i := by
  classical
  obtain ⟨A, oA, wo, hR⟩ := pair3 ℕ
  let _ := oA
  let _ := wo
  obtain ⟨I, oI, hT⟩ := tag_parameter (A → A → ℕ)
  let _ := oI
  obtain ⟨K, hK⟩ := Sizes.uniform_align I (Trace A I)
  obtain ⟨U, hU⟩ := Sizes.uniform_injection (PoolIndex A I K) (Ix A I K → ℕ)
  let W := Carrier A I K U
  let G : SimpleGraph W := Staged.graph
  let j : W ↪ W ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨W ⊕ ℕ, inferInstance, G.map j, ?_, ?_⟩
  · by_cases hW : Nonempty W
    · exact (SimpleGraph.cliqueFree_map_iff).mpr Staged.cliqueFree_four
    · let _ := not_nonempty_iff.mp hW
      have hbot : G.map j = ⊥ := by ext x y; simp [map_adj]
      rw [hbot]; exact cliqueFree_bot (by decide)
  · rintro ⟨H, hH, h⟩
    have hex (x y : W) (hxy : G.Adj x y) : ∃ n, (H n).Adj (j x) (j y) := by
      have hm : (G.map j).Adj (j x) (j y) := (SimpleGraph.map_adj _ _ _ _).mpr ⟨x,y,hxy,rfl,rfl⟩
      rwa [h, iSup_adj] at hm
    let c : Label A I K U := fun x y => if hx : G.Adj x y then (hex x y hx).choose else 0
    have c_spec (x y : W) (hx : G.Adj x y) : (H (c x y)).Adj (j x) (j y) := by
      simpa [c,hx] using (hex x y hx).choose_spec
    apply run hT hR hK hU c
    intro x y z hxy hxz hyz h1 h2
    have hxy' := c_spec x y hxy
    have hxz' := c_spec x z hxz
    have hyz' := c_spec y z hyz
    rw [← h1] at hxz'
    rw [← h2, ← h1] at hyz'
    exact hH _ _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy',hxz',hyz'⟩)

end Erdos595.Backup

#print axioms Erdos595.Backup.counterexample
