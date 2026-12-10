import Mathlib

/-! # Alternate palettes on bipartite graph layers. -/
open SimpleGraph
namespace Erdos74.Disproof
universe u
variable {V : Type u}

/-- Bipartite annuli whose edges skip no layers can be colored with alternating
pairs of colors. The component outside their union uses the first pair again. -/
theorem layeredColorable (G : SimpleGraph V) (B : ℕ → Set V)
    (_mono : ∀ i, B i ⊆ B (i+1))
    (nbr : ∀ {i x y}, x ∈ B i → G.Adj x y → y ∈ B (i+1))
    (base : (G.induce (B 0)).Colorable 2)
    (step : ∀ i, (G.induce (B (i+1) \ B i)).Colorable 2)
    (outc : (G.induce (⋃ i, B i)ᶜ).Colorable 2) : G.Colorable 4 := by
  classical
  let U : Set V := ⋃ i, B i
  let existsLevel (x : U) : ∃ n, x.val ∈ B n := Set.mem_iUnion.mp x.property
  let lev (x : U) : ℕ := Nat.find (existsLevel x)
  have atLev (x : U) : (x : V) ∈ B (lev x) := Nat.find_spec (existsLevel x)
  let band : ℕ → Set V
    | 0 => B 0
    | i+1 => B (i+1) \ B i
  have hb (i : ℕ) : (G.induce (band i)).Colorable 2 := by
    cases i with
    | zero => exact base
    | succ i => exact step i
  have inBand (x : U) : (x : V) ∈ band (lev x) := by
    cases e : lev x with
    | zero => simpa [band, e] using atLev x
    | succ i =>
      refine ⟨by simpa [e] using atLev x, ?_⟩
      exact Nat.find_min (existsLevel x) (show i < lev x by omega)
  let c (i : ℕ) (x : V) : Fin 2 :=
    if h : x ∈ band i then (hb i).some ⟨x,h⟩ else 0
  have hc (i : ℕ) {x y : V} (hx : x ∈ band i) (hy : y ∈ band i) (hxy : G.Adj x y) :
      c i x ≠ c i y := by
    simpa [c, hx, hy] using (hb i).some.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) hxy
  let color (x : U) : Fin 4 :=
    ⟨2 * (lev x % 2) + (c (lev x) x).val, by have := (c (lev x) x).isLt; omega⟩
  have jump {x y : U} (hxy : G.Adj x.val y.val) : lev y ≤ lev x + 1 :=
    Nat.find_min' _ (nbr (atLev x) hxy)
  have valid {x y : U} (hxy : G.Adj x.val y.val) : color x ≠ color y := by
    intro heq
    have eqval := congrArg Fin.val heq
    change 2 * (lev x % 2) + (c (lev x) x).val = 2 * (lev y % 2) + (c (lev y) y).val at eqval
    have h1 := jump hxy
    have h2 := jump hxy.symm
    have hx2 := (c (lev x) x).isLt
    have hy2 := (c (lev y) y).isLt
    have hl : lev x = lev y := by omega
    have hine : (y : V) ∈ band (lev x) := hl ▸ inBand y
    apply hc (lev x) (inBand x) hine hxy
    exact Fin.ext (by rw [← hl] at eqval; omega)
  let co := outc.some
  let global (x : V) : Fin 4 := if hx : x ∈ U then color ⟨x,hx⟩ else (co ⟨x,hx⟩).castLE (by decide)
  refine ⟨Coloring.mk global fun {x y} hxy ↦ ?_⟩
  have stable {a b : V} (ha : a ∈ U) (hab : G.Adj a b) : b ∈ U := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨_, nbr hi hab⟩
  by_cases hx : x ∈ U
  · have hy := stable hx hxy
    simpa only [global, dif_pos hx, dif_pos hy] using (valid (x := ⟨x,hx⟩) (y := ⟨y,hy⟩) hxy)
  · have hy : y ∉ U := fun hy ↦ hx (stable hy hxy.symm)
    simp only [global, dif_neg hx, dif_neg hy]
    intro heq
    exact co.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) hxy (Fin.ext (congrArg (@Fin.val 4) heq))

/-- The residual region outside all layers is bipartite when for arbitrarily
long lengths the ambient graph admits a small odd-walk transversal in some layer. -/
theorem exteriorColorable (G : SimpleGraph V) (B : ℕ → Set V) (E : ℕ → Finset (Sym2 V))
    (L : ℕ → ℕ) (unbounded : ∀ m, ∃ i, m ≤ L i)
    (covered : ∀ {i x y}, s(x,y) ∈ E i → x ∈ B i)
    (noOdd : ∀ i x (w : (G.deleteEdges (E i : Set (Sym2 V))).Walk x x),
      w.length ≤ L i → Even w.length) :
    (G.induce (⋃ i, B i)ᶜ).Colorable 2 := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro x w
  obtain ⟨i, hi⟩ := unbounded w.length
  let emb : G.induce (⋃ i, B i)ᶜ →g G.deleteEdges (E i : Set (Sym2 V)) :=
    ⟨Subtype.val, fun {a b} hab ↦ deleteEdges_adj.mpr ⟨hab, fun he ↦ a.property <|
      Set.mem_iUnion.mpr ⟨i, covered he⟩⟩⟩
  simpa only [Walk.length_map] using noOdd i _ (w.map emb) (by simpa only [Walk.length_map])

end Erdos74.Disproof
