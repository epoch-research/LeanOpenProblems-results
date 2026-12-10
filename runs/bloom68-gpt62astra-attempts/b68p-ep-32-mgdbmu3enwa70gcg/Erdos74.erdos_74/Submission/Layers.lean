import Submission.Local

/-! Gluing bicolorings of successive layers to a four-coloring. -/

namespace E74

open SimpleGraph

/-- Bicolorability on a set can be checked on its finite subsets. -/
private theorem bicolOn_of_finset {V : Type*} (G : SimpleGraph V) (A : Set V)
    (h : ∀ S : Finset V, (S : Set V) ⊆ A → BicolOn G (S : Set V)) : BicolOn G A := by
  classical
  have hlocal (S : Finset V) : BicolOn G (↑(S.filter (· ∈ A)) : Set V) :=
    h _ fun _ hx => (Finset.mem_filter.mp hx).2
  choose d hd using hlocal
  obtain ⟨c, hc⟩ := Finset.rado_selection (β := fun _ : V => Fin 2) d
  refine ⟨c, ?_⟩
  intro x y hx hy hxy
  obtain ⟨S, hS, hagree⟩ := hc {x, y}
  have h₁ : x ∈ ({x, y} : Finset V) := by simp
  have h₂ : y ∈ ({x, y} : Finset V) := by simp
  rw [hagree x h₁, hagree y h₂]
  exact hd S (Finset.mem_filter.mpr ⟨hS h₁, hx⟩) (Finset.mem_filter.mpr ⟨hS h₂, hy⟩) hxy

/-- If edges cannot skip a layer, alternating two palettes suffices to glue the
layer bicolorings. The exterior has no edges to the layers and can reuse a palette. -/
theorem color_layers {V : Type*} (G : SimpleGraph V) (B : ℕ → Set V) (hm : Monotone B)
    (hN : ∀ i ⦃x y : V⦄, x ∈ B i → G.Adj x y → y ∈ B (i+1)) (h₀ : BicolOn G (B 0))
    (hstep : ∀ i, BicolOn G (B (i+1) \ B i))
    (hrest : ∀ W : Finset V, (∀ x ∈ W, ∀ i, x ∉ B i) → BicolOn G (W : Set V)) :
    G.chromaticNumber ≠ ⊤ := by
  classical
  let visits (x : V) : Set ℕ := {i | x ∈ B i}
  let U : Set V := {x | (visits x).Nonempty}
  -- On U, the level is the least index containing the vertex.
  let level (x : V) : ℕ := sInf (visits x)
  have level_le {x : V} (hx : x ∈ U) (i : ℕ) : level x ≤ i ↔ x ∈ B i :=
    ⟨fun hi => hm hi (Nat.sInf_mem (s := visits x) hx), fun hi => Nat.sInf_le (s := visits x) hi⟩
  have next_mem {x y : V} (hx : x ∈ U) (hxy : G.Adj x y) : y ∈ B (level x + 1) :=
    hN _ ((level_le hx _).mp le_rfl) hxy

  let L : ℕ → Set V
    | 0 => B 0
    | i+1 => B (i+1) \ B i
  have hL (i : ℕ) : BicolOn G (L i) := by
    cases i with
    | zero => exact h₀
    | succ i => exact hstep i
  choose c hc using hL
  have mem_layer {x : V} (hx : x ∈ U) : x ∈ L (level x) := by
    cases hi : level x with
    | zero => exact (level_le hx 0).mp hi.le
    | succ i =>
      refine ⟨(level_le hx (i+1)).mp hi.le, fun h => ?_⟩
      have := (level_le hx i).mpr h
      omega

  have houter : BicolOn G Uᶜ := bicolOn_of_finset G Uᶜ fun S hS =>
    hrest S fun x hx i hi => hS hx ⟨i, hi⟩
  obtain ⟨outer, ho⟩ := houter
  let color (x : V) : Fin 2 × Fin 2 :=
    if x ∈ U then (Fin.ofNat 2 (level x), c (level x) x) else (0, outer x)
  refine chromaticNumber_ne_top_iff_exists.mpr ⟨_, (Coloring.mk color ?_).colorable⟩
  intro x y hxy heq
  by_cases hx : x ∈ U
  · have hyB := next_mem hx hxy
    have hy : y ∈ U := ⟨_, hyB⟩
    have hyx := (level_le hy _).mpr hyB
    have hxy' := (level_le hx _).mpr (next_mem hy hxy.symm)
    -- Adjacent levels differ by at most one, so equal parity forces equal levels.
    simp only [color, if_pos hx, if_pos hy, Prod.mk.injEq] at heq
    obtain ⟨hp, hcol⟩ := heq
    have hpar : level x % 2 = level y % 2 := congrArg Fin.val hp
    have hlevel : level x = level y := by omega
    have hyL := mem_layer hy
    rw [← hlevel] at hyL hcol
    exact hc _ (mem_layer hx) hyL hxy hcol
  · have hy : y ∉ U := fun hy => hx ⟨_, next_mem hy hxy.symm⟩
    simp only [color, if_neg hx, if_neg hy] at heq
    exact ho hx hy hxy (congrArg Prod.snd heq)

end E74
