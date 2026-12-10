import FormalConjecturesUtil

/-!
# Four-coloring by least layers

Assign each covered vertex to the first set that contains it. This partitions the
covered vertices into layers even when the sets themselves are not nested.
-/

open SimpleGraph

namespace Erdos74

/-- Two-colorings of the layer differences and of the uncovered vertices give a
four-coloring when every neighbor of a vertex in `A i` lies in `A (i + 1)`. -/
lemma colorable_of_layers {V : Type*} (G : SimpleGraph V) (A : ℕ → Set V)
    (h0 : A 0 = ∅)
    (hstep : ∀ i ⦃x y⦄, x ∈ A i → G.Adj x y → y ∈ A (i + 1))
    (hc : ∀ i, ∃ c : V → Fin 2, ∀ ⦃x y⦄, x ∈ A (i + 1) → y ∈ A (i + 1) →
      x ∉ A i → y ∉ A i → G.Adj x y → c x ≠ c y)
    (hout : (G.induce {x | ∀ i, x ∉ A i}).Colorable 2) : G.Colorable 4 := by
  classical
  choose c hcolor using hc
  obtain ⟨cout⟩ := hout
  let reached (x : V) := ∃ i, x ∈ A (i + 1)
  have outside {x : V} (hx : ¬reached x) : ∀ i, x ∉ A i
    | 0 => by simp [h0]
    | i + 1 => fun h => hx ⟨i, h⟩
  have neighbor {x y : V} (hxy : G.Adj x y) : reached x → reached y :=
    fun ⟨i, h⟩ => ⟨i + 1, hstep _ h hxy⟩
  -- If i is the first index with x ∈ A (i + 1), then x is in the layer difference.
  have previous {x : V} (hx : reached x) : x ∉ A (Nat.find hx) := by
    cases e : Nat.find hx with
    | zero => simp [h0]
    | succ i => exact Nat.find_min hx (m := i) (by omega)
  have near {x y : V} (hx : reached x) (hy : reached y) (hxy : G.Adj x y) :
      Nat.find hy ≤ Nat.find hx + 1 :=
    Nat.find_min' hy (hstep _ (Nat.find_spec hx) hxy)
  let paint (x : V) : Fin 2 × Fin 2 :=
    if hx : reached x then (Fin.ofNat 2 (Nat.find hx), c (Nat.find hx) x)
    else (0, cout ⟨x, outside hx⟩)
  refine ⟨Coloring.mk (fun x => finProdFinEquiv (paint x)) ?_⟩
  intro x y hxy heq
  have hp : paint x = paint y := finProdFinEquiv.injective heq
  by_cases hx : reached x
  · have hy := neighbor hxy hx
    simp only [paint, dif_pos hx, dif_pos hy] at hp
    -- Adjacent indices differ by at most one, so equal parities force the same layer.
    have h₁ := near hx hy hxy
    have h₂ := near hy hx hxy.symm
    have hpar : Nat.find hx % 2 = Nat.find hy % 2 :=
      congrArg (fun p : Fin 2 × Fin 2 => p.1.val) hp
    have hi : Nat.find hx = Nat.find hy := by omega
    have hm := Nat.find_spec hx
    have hn := previous hx
    rw [hi] at hp hm hn
    exact hcolor _ hm (Nat.find_spec hy) hn (previous hy) hxy (congrArg Prod.snd hp)
  · have hy : ¬reached y := fun hy => hx (neighbor hxy.symm hy)
    simp only [paint, dif_neg hx, dif_neg hy] at hp
    exact cout.valid (v := ⟨x, outside hx⟩) (w := ⟨y, outside hy⟩) hxy (congrArg Prod.snd hp)

end Erdos74
