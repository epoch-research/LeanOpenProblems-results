import FormalConjecturesUtil

/-! # Coloring a graph by bipartite layers -/
namespace Erdos74
open SimpleGraph

/-- A walk outside all the expanding regions is unaffected by all the deletions, so
it can be tested for even length at any sufficiently large scale. -/
theorem outsideColorable {V : Type*} (G : SimpleGraph V) (U : ℕ → Set V)
    (E : ℕ → Finset (Sym2 V)) (L : ℕ → ℕ)
    (hend : ∀ i {x y : V}, s(x, y) ∈ E i → x ∈ U i)
    (hL : ∀ m, ∃ i, m ≤ L i)
    (hwalk : ∀ i (x : V) (p : (G.deleteEdges (E i)).Walk x x), p.length ≤ L i → Even p.length) :
    (G.induce (⋃ i, U i)ᶜ).IsBipartite := by
  apply two_colorable_iff_forall_loop_even.mpr
  intro x p
  obtain ⟨i, hi⟩ := hL p.length
  let φ : (G.induce (⋃ j, U j)ᶜ) →g G.deleteEdges (E i) :=
    { toFun := Subtype.val
      map_rel' := by
        intro a b hab
        apply deleteEdges_adj.mpr
        refine ⟨hab, ?_⟩
        intro he
        exact a.property (Set.mem_iUnion.mpr ⟨i, hend i he⟩) }
  simpa using hwalk i _ (p.map φ) (by simpa using hi)

/-- Neighborhood containment ensures that adjacent vertices enter the filtration at
consecutive or equal indices. The parity of the layer and its local two-coloring
therefore give a four-coloring; uncovered components have their own two-coloring. -/
theorem layerColorable {V : Type*} (G : SimpleGraph V) (U : ℕ → Set V)
    (hzero : U 0 = ∅)
    (hnext : ∀ i ⦃x y⦄, x ∈ U i → G.Adj x y → y ∈ U (i+1))
    (hlayers : ∀ i, (G.induce (U (i+1) \ U i)).IsBipartite)
    (hrest : (G.induce (⋃ i, U i)ᶜ).IsBipartite) : G.Colorable 4 := by
  classical
  let C (i : ℕ) (x : V) : Fin 2 :=
    if h : x ∈ U (i+1) \ U i then (hlayers i).some ⟨x, h⟩ else 0
  have cgood (i) {x y : V} (hx : x ∈ U (i+1) \ U i) (hy : y ∈ U (i+1) \ U i)
      (hadj : G.Adj x y) : C i x ≠ C i y := by
    simpa only [C, dif_pos hx, dif_pos hy] using (hlayers i).some.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hadj
  let P (x : V) := ∃ i : ℕ, x ∈ U (i+1)
  have hmem {x} (h : P x) : x ∈ U (Nat.find h + 1) \ U (Nat.find h) := by
    refine ⟨Nat.find_spec h, ?_⟩
    intro h'
    cases he : Nat.find h with
    | zero => simp [he, hzero] at h'
    | succ i => exact Nat.find_min h (show i < Nat.find h by omega) (by simpa [he] using h')
  have hout {x} (h : ¬ P x) : x ∈ (⋃ i, U i)ᶜ := by
    rintro ⟨_, ⟨i, rfl⟩, hi⟩
    cases i with
    | zero => simp [hzero] at hi
    | succ i => exact h ⟨i, hi⟩
  have hnbr {x y} (hx : P x) (hadj : G.Adj x y) : P y :=
    ⟨Nat.find hx + 1, hnext _ (hmem hx).1 hadj⟩
  have hnear {x y} (hx : P x) (hy : P y) (hadj : G.Adj x y) :
      Nat.find hy ≤ Nat.find hx + 1 := Nat.find_min' hy (hnext _ (hmem hx).1 hadj)
  let col (x : V) : Fin 2 × Fin 2 := if h : P x then
    (⟨Nat.find h % 2, Nat.mod_lt _ (by decide)⟩, C (Nat.find h) x)
    else (0, hrest.some ⟨x, hout h⟩)
  have good : ∀ {x y}, G.Adj x y → col x ≠ col y := by
    intro x y hadj heq
    by_cases hx : P x
    · have hy := hnbr hx hadj
      simp only [col, dif_pos hx, dif_pos hy, Prod.mk.injEq, Fin.mk.injEq] at heq
      have h₁ := hnear hx hy hadj
      have h₂ := hnear hy hx hadj.symm
      have hi : Nat.find hx = Nat.find hy := by omega
      have hm := hmem hx
      rw [hi] at hm heq
      exact cgood _ hm (hmem hy) hadj heq.2
    · have hy : ¬ P y := fun hy => hx (hnbr hy hadj.symm)
      simp only [col, dif_neg hx, dif_neg hy, Prod.mk.injEq, true_and] at heq
      exact hrest.some.valid (v := ⟨x, hout hx⟩) (w := ⟨y, hout hy⟩) hadj heq
  simpa using (SimpleGraph.Coloring.mk col good).colorable

end Erdos74
