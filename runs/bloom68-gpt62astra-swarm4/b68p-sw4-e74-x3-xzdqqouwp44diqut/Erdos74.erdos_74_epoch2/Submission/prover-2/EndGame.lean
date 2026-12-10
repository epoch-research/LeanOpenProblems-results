import Submission.Patch

/-! # Slow growth and compactness

Invert the finite obstruction-size bound to get a divergent repair budget. For a graph
with the resulting hereditary repair property, combine the four-colorings of all its
finite induced subgraphs by Rado selection.
-/

namespace Erdos74

open SimpleGraph Filter

theorem exists_slow (g : ℕ → ℕ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ {k n : ℕ}, n ≤ g k → f n ≤ k := by
  classical
  let h (k : ℕ) := k + g k
  have hex (n : ℕ) : ∃ k, n ≤ h k := ⟨n, Nat.le_add_right _ _⟩
  let f (n : ℕ) := Nat.find (hex n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro m
    refine ⟨(Finset.range m).sup h + 1, ?_⟩
    intro n hn
    by_contra! hlt
    have hle : h (f n) ≤ (Finset.range m).sup h := Finset.le_sup (Finset.mem_range.mpr hlt)
    have hn' : n ≤ h (f n) := Nat.find_spec (hex n)
    omega
  · intro k n hk
    exact Nat.find_min' (hex n) (hk.trans (Nat.le_add_left _ _))

theorem not_infinite_of_local {V : Type*} (G : SimpleGraph V)
    (hG : ∀ (k : ℕ) (U : Finset V),
      U.card ≤ Cert.bound (2*(k+1)) (Patch.rad (k+1)) k → Cert.CheapOn G U k) :
    G.chromaticNumber ≠ ⊤ := by
  classical
  have hfin (s : Finset V) : ∃ C : s → Fin 2 × Fin 2,
      ∀ x y : s, G.Adj (x : V) (y : V) → C x ≠ C y := by
    let g : G.induce (s : Set V) ↪g G := Embedding.induce (s : Set V)
    apply Patch.fourColor (G.induce (s : Set V))
    intro k U hU
    exact Cert.CheapOn.pullback g.toHom g.injective
      (hG k (U.image g.toHom) (Finset.card_image_le.trans hU))
  choose C hC using hfin
  obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V => Fin 2 × Fin 2) C
  have coloring : G.Coloring (Fin 2 × Fin 2) := Coloring.mk χ (by
    intro x y hxy
    let s : Finset V := {x, y}
    let x' : s := ⟨x, by simp [s]⟩
    let y' : s := ⟨y, by simp [s]⟩
    obtain ⟨t, hst, ht⟩ := hχ s
    change χ (x' : V) ≠ χ (y' : V)
    rw [ht x', ht y']
    exact hC t _ _ hxy)
  intro h
  simpa [h] using coloring.colorable.chromaticNumber_le

end Erdos74
