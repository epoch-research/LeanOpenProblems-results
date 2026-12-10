import Submission.E571.HostDef
import Submission.E571.Trees

/-! # Dimension bound for a rooted graph power in the polynomial host -/

set_option autoImplicit false

namespace Erdos571.Host

open Function IntermediateField Set

/-- The hidden and visible slots together cover every right-hand coordinate. -/
private theorem hidden_or_visible {a b : ℕ} (hab : a ≤ b) (j : Fin b) :
    (∃ i : Fin a, hidden hab i = j) ∨ (∃ i : Fin (b - a), visible (a := a) i = j) := by
  by_cases h : j.val < a
  · exact Or.inl ⟨⟨j.val, h⟩, rfl⟩
  · let i : Fin (b - a) := ⟨j.val - a, by have := j.isLt; omega⟩
    refine Or.inr ⟨i, Fin.ext ?_⟩
    change a + (j.val - a) = j.val
    omega

/-- In a fixed `(a,b)` host, a petal with `#P` private vertices costs `b * #P`
coordinates but saves `a * #edges` coefficient dimensions. If the latter dominates,
only the root-coordinate budget remains over the generic coefficient field. -/
theorem dim_bound_of_density {a b s d : ℕ} (hab : a ≤ b) {R P : Type*} [Finite R] [Finite P]
    (T : Trees.RootedGraph R P) (density : b * Nat.card P ≤ a * Nat.card T.graph.edgeSet)
    (hd : s * Nat.card T.graph.edgeSet - 1 ≤ d)
    {K : Type*} [Field K] [Algebra (ZMod 2) K] (c : CIdx a b d → K)
    (f : Trees.RootedGraph.PowerVertex R P s → Vertex b K) (hinj : Injective f)
    (hmap : ∀ v w, (T.power s).Adj v w → (graph hab c).Adj (f v) (f w))
    (hc : AlgebraicIndependent (ZMod 2) c) :
    Algebra.trdeg (adjoin (ZMod 2) (range c))
        (adjoin (adjoin (ZMod 2) (range c))
          (range (fun z : Fin b × (R ⊕ Fin s × P) => (f z.2).2 z.1))) ≤
      ↑(b * Nat.card R) := by
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite (T.power s).edgeSet
  have orient (e : (T.power s).edgeSet) : ∃ l r, s(l, r) = e.val ∧
      (f l).1 = false ∧ (f r).1 = true ∧ Fits hab c (f l).2 (f r).2 := by
    obtain ⟨⟨v, w⟩, hvw⟩ := e
    rcases hmap v w hvw with h | h
    · exact ⟨v, w, rfl, h⟩
    · exact ⟨w, v, Sym2.eq_swap, h⟩
  choose left right hedge hleft hright hfit using orient

  let coord (z : Fin b × (R ⊕ Fin s × P)) := (f z.2).2 z.1
  let x (t : (T.power s).edgeSet) := input (a := a) (f (left t)).2 (f (right t)).2
  let y (t : (T.power s).edgeSet) (i : Fin a) := (f (right t)).2 (hidden hab i)
  have hx (t) (j : Sig a b) : x t j ∈ range coord := by
    cases j with
    | inl j => exact ⟨(j, left t), rfl⟩
    | inr j => exact ⟨(visible (a := a) j, right t), rfl⟩
  have hy (t) (i) : y t i ∈ range coord := ⟨(hidden hab i, right t), rfl⟩

  -- Equal input and output recover both placed vertices, hence the original unordered edge.
  have distinct : Injective (fun t => (x t, y t)) := by
    intro t u h
    obtain ⟨hx', hy'⟩ := Prod.mk.inj h
    have hl : left t = left u := hinj <| Prod.ext ((hleft t).trans (hleft u).symm)
      (funext fun j => congrFun hx' (.inl j))
    have hr : right t = right u := by
      apply hinj
      apply Prod.ext ((hright t).trans (hright u).symm)
      funext j
      rcases hidden_or_visible hab j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact congrFun hy' i
      · exact congrFun hx' (.inr i)
    apply Subtype.ext
    rw [← hedge t, ← hedge u, hl, hr]

  have inj := Dimension.injective_inputs_of_edges x y
    (fun w i => MvPolynomial.eval w (Dimension.polyOfCoeffs (fun m => c (i, m))))
    (fun t => funext (hfit t)) distinct
  have joint := Dimension.trdeg_evaluation_le (ZMod 2) coord (curry c) x (fun i t => y t i)
    (fun t j => subset_adjoin _ _ (hx t j)) (fun i t => subset_adjoin _ _ (hy t i)) inj
    (by rwa [← Nat.card_eq_fintype_card, T.power_card_edges]) (fun i t => hfit t i)
  rw [uncurry_curry] at joint
  have count (D : ℕ) : D + b * (Nat.card R + s * Nat.card P) - a * (s * Nat.card T.graph.edgeSet)
      ≤ D + b * Nat.card R := by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mul_left_comm b s, Nat.mul_left_comm a s]
    have := Nat.mul_le_mul_left s density
    omega
  apply Dimension.trdeg_over_generic_le (ZMod 2) c hc (range coord)
  refine joint.trans (Nat.cast_le.mpr ?_)
  simpa only [CIdx, ← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_sum, Nat.card_fin,
    T.power_card_edges] using count (a * Nat.card (Dimension.Powers (Sig a b) d))

/-- For generic coefficients, the coordinates of an injectively placed clean power
have transcendence degree at most the number of root slots over the coefficient field. -/
theorem dim_bound {a b r s d : ℕ} (hab : a ≤ b) (hd : s * b - 1 ≤ d)
    (T : Trees.RootedGraph (Fin r) (Fin a)) (enum : Fin b ≃ T.graph.edgeSet)
    {K : Type*} [Field K] [Algebra (ZMod 2) K] (c : CIdx a b d → K)
    (f : Trees.RootedGraph.PowerVertex (Fin r) (Fin a) s → Vertex b K)
    (hinj : Injective f)
    (hmap : ∀ v w, (T.power s).Adj v w → (graph hab c).Adj (f v) (f w))
    (hc : AlgebraicIndependent (ZMod 2) c) :
    Algebra.trdeg (adjoin (ZMod 2) (range c))
        (adjoin (adjoin (ZMod 2) (range c))
          (range (fun z : Fin b × (Fin r ⊕ Fin s × Fin a) => (f z.2).2 z.1))) ≤
      (b * r : Cardinal) := by
  have he : Nat.card T.graph.edgeSet = b := by simpa using Nat.card_congr enum.symm
  have h := dim_bound_of_density hab T (by simp [he, Nat.mul_comm]) (by simpa [he] using hd)
    c f hinj hmap hc
  simpa only [Nat.card_fin, Nat.cast_mul] using h

end Erdos571.Host
