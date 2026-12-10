import FormalConjecturesUtil

/-! Passing edge-error profiles to finite induced subgraphs and back to global colourability. -/

namespace E74

open SimpleGraph

variable {V : Type*}

/-- A quantitative edge-deletion estimate passes to every induced subgraph. -/
theorem onInduce {G : SimpleGraph V} {f : ℕ → ℕ}
    (h : ∀ U : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f U.card ∧ ∃ c : V → Bool,
      ∀ ⦃x y : V⦄, x ∈ U → y ∈ U → G.Adj x y → s(x,y) ∉ E → c x ≠ c y)
    (S : Set V) (U : Finset S) :
    ∃ E : Finset (Sym2 S), E.card ≤ f U.card ∧ ∃ c : S → Bool,
      ∀ ⦃x y : S⦄, x ∈ U → y ∈ U → (G.induce S).Adj x y → s(x,y) ∉ E → c x ≠ c y := by
  classical
  let incl : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨E, hE, c, hc⟩ := h (U.map incl)
  let q := incl.sym2Map
  refine ⟨E.preimage q q.injective.injOn, ?_, c ∘ incl, ?_⟩
  · exact (le_of_eq (Finset.card_preimage E q _)).trans
      ((Finset.card_filter_le ..).trans (by simpa using hE))
  · intro x y hx hy hxy hq
    exact hc (Finset.mem_map_of_mem incl hx) (Finset.mem_map_of_mem incl hy) hxy
      (fun he ↦ hq <| Finset.mem_preimage.2 he)

/-- Graph-colouring compactness, phrased for finite induced subgraphs. -/
theorem colorableOfFinite (G : SimpleGraph V) (n : ℕ)
    (h : ∀ W : Finset V, (G.induce (W : Set V)).Colorable n) : G.Colorable n := by
  classical
  let g (W : Finset V) := (h W).some
  obtain ⟨c, hc⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin n) (fun W ↦ (g W : W → Fin n))
  refine ⟨Coloring.mk c ?_⟩
  intro x y hxy
  let A : Finset V := {x, y}
  have hx : x ∈ A := by simp [A]
  have hy : y ∈ A := by simp [A]
  obtain ⟨W, hAW, hW⟩ := hc A
  rw [show c x = _ from hW ⟨x, hx⟩, show c y = _ from hW ⟨y, hy⟩]
  exact (g W).valid hxy

end E74
