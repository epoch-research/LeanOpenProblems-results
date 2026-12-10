import FormalConjecturesUtil

/-! # Assembling a coloring of successive bipartite layers -/

namespace Erdos74
open SimpleGraph

/-- The residual set, touching none of the edit sets, contains no odd closed walk,
since one can test a fixed walk at a scale at least its length. -/
theorem outsideColor {V : Type*} (G : SimpleGraph V) (B : Set V)
    (D : ℕ → Finset (Sym2 V)) (g : ℕ → ℕ) (hg : ∀ i, i ≤ g i)
    (hs : ∀ i, ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → s(x,y) ∉ D i)
    (hc : ∀ i v (w : (G.deleteEdges (↑(D i) : Set (Sym2 V))).Walk v v),
      w.length ≤ g i → Even w.length) : (G.induce B).Colorable 2 := by
  apply two_colorable_iff_forall_loop_even.2
  intro v w
  let i := w.length
  let φ : G.induce B →g G.deleteEdges (↑(D i) : Set (Sym2 V)) :=
    ⟨Subtype.val, fun {x y} h ↦ deleteEdges_adj.mpr ⟨h, hs i x x.prop y y.prop h⟩⟩
  simpa using hc i _ (w.map φ) (by simpa using hg i)

/-- A family `P i` of regions with no edge skipping a level yields a 4-coloring
if its successive new regions can each be independently 2-colored. -/
theorem stitchLayers {V : Type*} (G : SimpleGraph V) (P : ℕ → V → Prop)
    (hnbr : ∀ i {x y}, P i x → G.Adj x y → P (i+1) y)
    (hc : ∀ i, ∃ c : V → Fin 2, ∀ {x y}, P i x → (∀ j < i, ¬ P j x) →
      P i y → (∀ j < i, ¬ P j y) → G.Adj x y → c x ≠ c y)
    (hout : (G.induce {v | ¬ ∃ i, P i v}).Colorable 2) : G.Colorable 4 := by
  classical
  let inside x := ∃ i, P i x
  let level x := if hx : inside x then Nat.find hx else 0
  have atLevel {x : V} (hx : inside x) : P (level x) x := by
    simpa only [level, dif_pos hx] using Nat.find_spec hx
  have least {x : V} (hx : inside x) {i : ℕ} (h : P i x) : level x ≤ i := by
    simpa only [level, dif_pos hx] using Nat.find_min' hx h
  have before {x : V} (hx : inside x) : ∀ j < level x, ¬ P j x := by
    intro j hj h
    exact hj.not_ge (least hx h)
  choose col hcol using hc
  let o := hout.some
  let c (x : V) : Fin 2 × Fin 2 := if hx : inside x then
    (⟨level x % 2, Nat.mod_lt _ (by decide)⟩, col (level x) x) else (0, o ⟨x,hx⟩)
  refine ⟨⟨fun x ↦ finProdFinEquiv (c x), ?_⟩⟩
  intro x y h heq
  have he := finProdFinEquiv.injective heq
  by_cases hx : inside x
  · have hy : inside y := ⟨_, hnbr _ (atLevel hx) h⟩
    have hxy := least hy (hnbr _ (atLevel hx) h)
    have hyx := least hx (hnbr _ (atLevel hy) h.symm)
    have hp := congrArg (fun z : Fin 2 × Fin 2 ↦ z.1.val) he
    simp only [c, dif_pos hx, dif_pos hy] at hp
    have hl : level x = level y := by omega
    have ha := atLevel hy
    have hb := before hy
    rw [← hl] at ha hb
    apply hcol _ (atLevel hx) (before hx) ha hb h
    simpa only [c, dif_pos hx, dif_pos hy, hl] using congrArg Prod.snd he
  · have hy : ¬ inside y := fun h' ↦ hx ⟨_, hnbr _ (atLevel h') h.symm⟩
    apply o.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) h
    simpa only [c, dif_neg hx, dif_neg hy] using congrArg Prod.snd he

end Erdos74
