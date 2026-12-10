import Submission.ScaleDefs

/-!
# Gluing two-colorings of layers

An edge between layers can change the least layer index by at most one.
Thus the parity of this index distinguishes adjacent layers, while the
layer coloring separates endpoints in the same layer. The exterior is
isolated from the layers and can reuse their colors.
-/

open SimpleGraph

namespace Erdos74.Aux

/-- On a set avoided by every deletion, a closed walk survives the deletion
whose length bound covers that walk. -/
private theorem exterior_colorable {V : Type*} (G : SimpleGraph V) (E : Set V)
    (D : ℕ → Finset (Sym2 V)) (L : ℕ → ℕ) (hL : ∀ n, ∃ i, n ≤ L i)
    (hshort : ∀ i, ShortEven (G.deleteEdges (↑(D i) : Set _)) (L i))
    (havoid : ∀ i (x y : V), x ∈ E → s(x, y) ∉ D i) : (G.induce E).Colorable 2 := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro x p
  obtain ⟨i, hi⟩ := hL p.length
  let f : G.induce E →g G.deleteEdges (↑(D i) : Set _) :=
    ⟨Subtype.val, fun {a b} hab => deleteEdges_adj.mpr ⟨hab, havoid i a b a.property⟩⟩
  rw [← p.length_map f] at hi ⊢
  exact hshort i (f x) (p.map f) hi

/-- Two-colorable layers with neighbors at most one layer away glue to a
four-coloring, provided the exterior avoids the unbounded short-even tests' deletions. -/
theorem colorable_layers {V : Type*} (G : SimpleGraph V) (U : ℕ → V → Prop)
    (h0 : ∀ v, ¬ U 0 v) (hmono : ∀ i v, U i v → U (i + 1) v)
    (hadj : ∀ i x y, U i x → G.Adj x y → U (i + 1) y)
    (hlayer : ∀ i, ∃ c : V → Fin 2, GoodOn G (fun v => U (i + 1) v ∧ ¬ U i v) c)
    (D : ℕ → Finset (Sym2 V)) (L : ℕ → ℕ) (hL : ∀ n, ∃ i, n ≤ L i)
    (hshort : ∀ i, ShortEven (G.deleteEdges (↑(D i) : Set _)) (L i))
    (havoid : ∀ i (x y : V), (∀ j, ¬ U j x) → s(x, y) ∉ D i) : G.Colorable 4 := by
  classical
  let inside : Set V := {v | ∃ i, U (i + 1) v}
  obtain ⟨outer⟩ := exterior_colorable G insideᶜ D L hL hshort (by
    intro i x y hx
    exact havoid i x y fun j hj => hx ⟨j, hmono j x hj⟩)
  -- Index a layer by its lower boundary: vertex `v` first enters at `idx v hv + 1`.
  let idx (v : V) (hv : v ∈ inside) : ℕ := Nat.find hv
  have mem_layer (v : V) (hv : v ∈ inside) :
      U (idx v hv + 1) v ∧ ¬ U (idx v hv) v := by
    refine ⟨Nat.find_spec hv, ?_⟩
    intro h
    cases hi : idx v hv with
    | zero => exact h0 v (hi ▸ h)
    | succ i =>
      exact Nat.find_min hv (m := i) (show i < idx v hv by omega) (hi ▸ h)
  have neighbor_mem {x y : V} (hx : x ∈ inside) (hxy : G.Adj x y) :
      U ((idx x hx + 1) + 1) y := hadj _ x y (mem_layer x hx).1 hxy
  choose c hc using hlayer
  let color (v : V) : Fin 2 × Fin 2 :=
    if h : v ∈ inside then
      (⟨idx v h % 2, Nat.mod_lt _ (by decide)⟩, c (idx v h) v)
    else (0, outer ⟨v, h⟩)
  refine ⟨G.recolorOfEquiv finProdFinEquiv (Coloring.mk color ?_)⟩
  intro x y hxy heq
  by_cases hx : x ∈ inside
  · have hy : y ∈ inside := ⟨idx x hx + 1, neighbor_mem hx hxy⟩
    simp only [color, dif_pos hx, dif_pos hy, Prod.mk.injEq] at heq
    have hmod := congrArg Fin.val heq.1
    change idx x hx % 2 = idx y hy % 2 at hmod
    have hidx : idx x hx = idx y hy := by
      have hle : idx y hy ≤ idx x hx + 1 := Nat.find_min' hy (neighbor_mem hx hxy)
      have hge : idx x hx ≤ idx y hy + 1 := Nat.find_min' hx (neighbor_mem hy hxy.symm)
      omega
    apply hc (idx y hy) (hidx ▸ mem_layer x hx) (mem_layer y hy) hxy
    simpa only [hidx] using heq.2
  · have hy : y ∉ inside := fun hy => hx ⟨idx y hy + 1, neighbor_mem hy hxy.symm⟩
    simp only [color, dif_neg hx, dif_neg hy] at heq
    exact outer.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy (congrArg Prod.snd heq)

end Erdos74.Aux
