import Submission.NonFano.Gadget

/-!
# Ordered codegree excess under a clone embedding

Natural subtraction implements the positive part. Diagonal *ordered pairs*
are excluded, but there is no restriction on adjacency of the two endpoints.
Different clones of the same vertex may increase excess; the lower bound uses
only pairs over distinct base vertices.
-/

namespace NonFano.TwinQuotient

open Finset SimpleGraph

variable {V W : Type*}

/-- Number of common neighbors. Using `Nat.card` avoids imposing a particular
adjacency decision procedure on either end of a graph copy. -/
noncomputable def codeg (G : SimpleGraph V) (x y : V) : ℕ := Nat.card (G.commonNeighbors x y)

theorem codeg_eq_card_inter [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) : codeg G x y = (G.neighborFinset x ∩ G.neighborFinset y).card := by
  rw [codeg, Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1
  ext z
  simp [SimpleGraph.mem_commonNeighbors]

/-- The contribution of one ordered pair, with the diagonal clamped to zero. -/
noncomputable def excessAt [DecidableEq V] (G : SimpleGraph V) (j : ℕ) (x y : V) : ℕ :=
  if x = y then 0 else codeg G x y - j

/-- `T_j(G)` on ordered distinct pairs, with clamped subtraction in `ℕ`. -/
noncomputable def excess [Fintype V] [DecidableEq V] (G : SimpleGraph V) (j : ℕ) : ℕ :=
  ∑ x, ∑ y, excessAt G j x y

/-- An ordinary copy gives an injection of each common-neighbor set, even if
its image has additional edges. -/
theorem codeg_le_of_copy [Finite W] {G : SimpleGraph V} {H : SimpleGraph W} (f : Copy G H)
    (x y : V) : codeg G x y ≤ codeg H (f x) (f y) := by
  let g (z : G.commonNeighbors x y) : H.commonNeighbors (f x) (f y) :=
    ⟨f z.val, f.toHom.map_rel' z.property.1, f.toHom.map_rel' z.property.2⟩
  exact Nat.card_le_card_of_injective g (fun a b h => Subtype.ext (f.injective (congrArg Subtype.val h)))

private theorem sum_image_le {α β : Type*} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Injective f) (g : β → ℕ) : ∑ a, g (f a) ≤ ∑ b, g b := by
  classical
  calc
    _ = ∑ b ∈ univ.image f, g b := (sum_image hf.injOn).symm
    _ ≤ _ := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Monotonicity of the full off-diagonal excess under ordinary containment. -/
theorem excess_le_of_copy [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : Copy G H) (j : ℕ) : excess G j ≤ excess H j := by
  unfold excess
  calc
    _ ≤ ∑ x : V, ∑ y : V, excessAt H j (f x) (f y) := by
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
      by_cases h : x = y
      · simp [excessAt, h]
      · have h' : f x ≠ f y := fun he => h (f.injective he)
        simpa only [excessAt, if_neg h, if_neg h'] using
          Nat.sub_le_sub_right (codeg_le_of_copy f x y) j
    _ ≤ ∑ x : V, ∑ y : W, excessAt H j (f x) y :=
      sum_le_sum fun x _ => sum_image_le f f.injective _
    _ ≤ _ := sum_image_le f f.injective (fun x => ∑ y, excessAt H j x y)

/-- Each entire common-neighbor fiber contributes `k` vertices. -/
theorem codeg_clone (Q : SimpleGraph V) (k : ℕ) (x y : V × Fin k) :
    codeg (clone Q k) x y = k * codeg Q x.1 y.1 := by
  let e : (clone Q k).commonNeighbors x y ≃ (Q.commonNeighbors x.1 y.1 × Fin k) :=
    { toFun := fun z => (⟨z.val.1, z.property⟩, z.val.2)
      invFun := fun p => ⟨(p.1.val, p.2), p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (by simp [Nat.card_prod, codeg, Nat.mul_comm])

/-- Two clone coordinates for endpoints and one for the common neighbor.
Same-base pairs are not needed on the right-hand side. -/
theorem excess_clone_le [Fintype V] [DecidableEq V] (Q : SimpleGraph V) (k j : ℕ) :
    k ^ 3 * excess Q j ≤ excess (clone Q k) (k * j) := by
  calc
    _ = ∑ a : V × Fin k, ∑ b : V × Fin k, k * excessAt Q j a.1 b.1 := by
      simp only [excess, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id, ← mul_sum]
      ring
    _ ≤ _ := by
      unfold excess
      apply sum_le_sum; intro a _; apply sum_le_sum; intro b _
      by_cases h : a.1 = b.1
      · simp [excessAt, h]
      · have hab : a ≠ b := fun e => h (congrArg Prod.fst e)
        simp only [excessAt, if_neg h, if_neg hab, codeg_clone, Nat.mul_sub, le_refl]

theorem excess_le_of_clone_contained [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {Q : SimpleGraph V} {G : SimpleGraph W} {k : ℕ} (h : clone Q k ⊑ G) (j : ℕ) :
    k ^ 3 * excess Q j ≤ excess G (k * j) := by
  obtain ⟨f⟩ := h
  exact (excess_clone_le Q k j).trans (excess_le_of_copy f _)

end NonFano.TwinQuotient
