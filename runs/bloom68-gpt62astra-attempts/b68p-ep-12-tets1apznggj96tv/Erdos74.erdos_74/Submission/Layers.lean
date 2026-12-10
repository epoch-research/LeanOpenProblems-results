import Submission.Local

/-! # Four-coloring a graph by layers -/

namespace Erdos74Aux

open SimpleGraph

/-- Combine binary colorings of successive layers using the parity of the layer index.
The complement of their union has no edges to the union, so it can reuse two colors. -/
theorem color_layers {V : Type*} (G : SimpleGraph V) (X : ℕ → V → Prop)
    (h0 : ∀ v, ¬ X 0 v) (hm : ∀ i v, X i v → X (i+1) v)
    (ha : ∀ i x y, X i x → G.Adj x y → X (i+1) y)
    (hc : ∀ i, ∃ c : V → Fin 2, ProperOn G (fun v => X (i+1) v ∧ ¬ X i v) c)
    (ho : ∃ c : V → Fin 2, ProperOn G (fun v => ¬ ∃ i, X i v) c) : G.Colorable 4 := by
  classical
  choose c hproper using hc
  obtain ⟨outside, hout⟩ := ho
  let U (v : V) := ∃ i, X i v
  have closed {x y : V} (hxy : G.Adj x y) : U x → U y := by
    rintro ⟨i, hi⟩
    exact ⟨i + 1, ha i x y hi hxy⟩
  have appears {v : V} (hv : U v) : ∃ i, X (i + 1) v := by
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, hm i v hi⟩
  -- Level i means the vertex first appears in X (i + 1).
  let level {v : V} (hv : U v) := Nat.find (appears hv)
  have mem_layer {v : V} (hv : U v) : X (level hv + 1) v ∧ ¬ X (level hv) v := by
    refine ⟨Nat.find_spec (appears hv), ?_⟩
    cases hn : level hv with
    | zero => exact h0 v
    | succ n => exact Nat.find_min (appears hv) (show n < level hv by omega)
  have level_step {x y : V} (hx : U x) (hy : U y) (hxy : G.Adj x y) :
      level hy ≤ level hx + 1 :=
    Nat.find_min' (appears hy) (ha _ x y (mem_layer hx).1 hxy)
  let label (v : V) : Fin 2 × Fin 2 :=
    if hv : U v then (Fin.ofNat 2 (level hv), c (level hv) v) else (0, outside v)
  refine ⟨Coloring.mk (fun v => finProdFinEquiv (label v)) ?_⟩
  intro x y hxy h
  have he : label x = label y := finProdFinEquiv.injective h
  by_cases hx : U x
  · have hy := closed hxy hx
    simp only [label, dif_pos hx, dif_pos hy, Prod.mk.injEq] at he
    have hpar : level hx % 2 = level hy % 2 := congrArg Fin.val he.1
    have hle := level_step hx hy hxy
    have hge := level_step hy hx hxy.symm
    have hl : level hx = level hy := by omega
    apply hproper (level hy) (hl ▸ mem_layer hx) (mem_layer hy) hxy
    simpa only [hl] using he.2
  · have hy : ¬ U y := fun hy => hx (closed hxy.symm hy)
    apply hout hx hy hxy
    simpa only [label, dif_neg hx, dif_neg hy] using congrArg Prod.snd he

end Erdos74Aux
