import Submission.Basic

/-! # Four-coloring a graph from two-colorable layers -/

namespace E74

open SimpleGraph

/-- Two-colorings of successive layers and of the outside give a four-coloring
when neighbors of vertices in `X i` lie in `X (i + 1)`. -/
theorem colorLayers {V : Type*} (G : SimpleGraph V) (X : ℕ → Set V)
    (h0 : X 0 = ∅) (hm : Monotone X)
    (hn : ∀ (i : ℕ) {a b : V}, a ∈ X i → G.Adj a b → b ∈ X (i + 1))
    (hc : ∀ i, (G.induce (X (i + 1) \ X i)).Colorable 2)
    (ho : (G.induce (⋃ i, X i)ᶜ).Colorable 2) : G.Colorable 4 := by
  classical
  let L (i : ℕ) : Set V := X (i + 1) \ X i
  -- A vertex entering the union for the first time at `i + 1` is in layer `i`.
  have hasLayer (v : V) (hv : v ∈ ⋃ i, X i) : ∃ i, v ∈ L i := by
    have hex := Set.mem_iUnion.mp hv
    have hmem := Nat.find_spec hex
    cases h : Nat.find hex with
    | zero => simp [h, h0] at hmem
    | succ i => exact ⟨i, h ▸ hmem, Nat.find_min hex (by omega)⟩
  choose layer mem using hasLayer
  let paint (i : ℕ) (v : L i) : Fin 2 × Fin 2 :=
    (⟨i % 2, Nat.mod_lt _ (by decide)⟩, (hc i).some v)
  -- An edge from layer `i` cannot reach any layer beyond `i + 1`.
  have step {i j : ℕ} {a : L i} {b : L j}
      (hab : G.Adj a.val b.val) : j ≤ i + 1 := by
    apply le_of_not_gt
    intro h
    exact b.property.2 (hm (Nat.succ_le_of_lt h) (hn _ a.property.1 hab))
  have paint_valid {i j : ℕ} (a : L i) (b : L j)
      (hab : G.Adj a.val b.val) : paint i a ≠ paint j b := by
    intro heq
    have hij := step (a := a) (b := b) hab
    have hji := step (a := b) (b := a) hab.symm
    have hpar : i % 2 = j % 2 := congrArg (fun p : Fin 2 × Fin 2 ↦ p.1.val) heq
    have : i = j := by omega
    subst j
    exact (hc i).some.valid (v := a) (w := b) hab (congrArg Prod.snd heq)
  -- No edge leaves the union, so the outside may reuse either parity's palette.
  have inside {a b : V} (ha : a ∈ ⋃ i, X i) (hab : G.Adj a b) : b ∈ ⋃ i, X i := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i + 1, hn i hi hab⟩
  let color (v : V) : Fin 2 × Fin 2 :=
    if hv : v ∈ ⋃ i, X i then paint (layer v hv) ⟨v, mem v hv⟩ else (0, ho.some ⟨v, hv⟩)
  have C : G.Coloring (Fin 2 × Fin 2) := by
    refine Coloring.mk color ?_
    intro a b hab
    by_cases ha : a ∈ ⋃ i, X i
    · have hb := inside ha hab
      simp only [color, dif_pos ha, dif_pos hb]
      exact paint_valid _ _ hab
    · have hb : b ∉ ⋃ i, X i := fun hb ↦ ha (inside hb hab.symm)
      simp only [color, dif_neg ha, dif_neg hb]
      exact fun heq ↦ ho.some.valid (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab (congrArg Prod.snd heq)
  simpa using C.colorable

end E74
