import Submission.Common

/-!
# Four-coloring a graph by layers

When edges take vertices in `X n` into `X (n + 1)`, the first indices of adjacent
admitted vertices are equal or consecutive. This lets us glue two-colorings of
the layers with two alternating palettes.
-/

namespace Erdos74Proof

open SimpleGraph

/-- Glue the two-colorings of the layers by using the parity of each vertex's first
index to distinguish adjacent layers. The sets `X n` need not be increasing. -/
theorem colorable_of_layers {V : Type*} (G : SimpleGraph V) (X : ℕ → Set V)
    (h0 : X 0 = ∅)
    (hstep : ∀ (n : ℕ) ⦃x y : V⦄, x ∈ X n → G.Adj x y → y ∈ X (n + 1))
    (hc : ∀ n, ∃ c : V → Fin 2, ∀ ⦃x y⦄, x ∈ X (n + 1) \ X n →
      y ∈ X (n + 1) \ X n → G.Adj x y → c x ≠ c y)
    (hout : (G.induce {x : V | ∀ n, x ∉ X n}).Colorable 2) : G.Colorable 4 := by
  classical
  choose c hc_valid using hc
  obtain ⟨co⟩ := hout
  let seen (x : V) := ∃ n, x ∈ X n
  let first (x : V) (hx : seen x) := Nat.find hx
  have mem_first {x : V} (hx : seen x) : x ∈ X (first x hx) := Nat.find_spec hx
  have mem_layer {x : V} (hx : seen x) :
      x ∈ X (first x hx - 1 + 1) \ X (first x hx - 1) := by
    have hpos : first x hx ≠ 0 := by
      intro hz
      have hm := mem_first hx
      rw [hz, h0] at hm
      exact hm
    have hpred : first x hx - 1 + 1 = first x hx := by omega
    refine ⟨?_, Nat.find_min hx (show first x hx - 1 < first x hx by omega)⟩
    rw [hpred]
    exact mem_first hx
  have seen_adj {x y : V} (hx : seen x) (hxy : G.Adj x y) : seen y :=
    ⟨_, hstep _ (mem_first hx) hxy⟩
  have first_le {x y : V} (hx : seen x) (hy : seen y) (hxy : G.Adj x y) :
      first y hy ≤ first x hx + 1 := Nat.find_min' hy (hstep _ (mem_first hx) hxy)
  let color (x : V) : Fin 2 × Fin 2 :=
    if hx : seen x then
      (⟨first x hx % 2, Nat.mod_lt _ (by decide)⟩, c (first x hx - 1) x)
    else
      (0, co ⟨x, fun n hn => hx ⟨n, hn⟩⟩)
  refine ⟨Coloring.mk (fun x => finProdFinEquiv (color x)) ?_⟩
  intro x y hxy heq
  have hpair : color x = color y := finProdFinEquiv.injective heq
  by_cases hx : seen x
  · have hy := seen_adj hx hxy
    simp only [color, dif_pos hx, dif_pos hy] at hpair
    have hpar : first x hx % 2 = first y hy % 2 :=
      congrArg (fun p : Fin 2 × Fin 2 => p.1.val) hpair
    have hxy_le := first_le hx hy hxy
    have hyx_le := first_le hy hx hxy.symm
    have hsame : first x hx = first y hy := by omega
    have hc_eq : c (first x hx - 1) x = c (first y hy - 1) y := congrArg Prod.snd hpair
    have hm := mem_layer hx
    rw [hsame] at hm hc_eq
    exact hc_valid _ hm (mem_layer hy) hxy hc_eq
  · have hy : ¬seen y := fun hy => hx (seen_adj hy hxy.symm)
    simp only [color, dif_neg hx, dif_neg hy] at hpair
    refine co.valid ?_ (congrArg Prod.snd hpair)
    exact hxy

end Erdos74Proof
