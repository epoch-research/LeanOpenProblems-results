import Submission.E713.PTFCut

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The single-test bound, in squared form and with natural-valued multiplicities. -/
namespace Erdos713Partial.Prism.PTF

private theorem sum_num_swap {A B : Type} [Fintype A] [Fintype B] (R : A → B → Prop) :
    (∑ a, num (R a)) = ∑ b, num (fun a ↦ R a b) := by
  classical
  let eqv : (Σ a : A, {b : B // R a b}) ≃ Σ b : B, {a : A // R a b} :=
    { toFun := fun s ↦ ⟨s.2.1, s.1, s.2.2⟩
      invFun := fun s ↦ ⟨s.2.1, s.1, s.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa only [Nat.card_sigma, num] using Nat.card_congr eqv

/-- Regroup a sum over arcs and vertices by the chosen endpoint of the arc. -/
private theorem group_endpoint {E X : Type} [Fintype E] [Fintype X] [DecidableEq X]
    (s : E → X) (F : X → X → E → ℕ) :
    (∑ z : E × X, F (s z.1) z.2 z.1) = ∑ x, ∑ y, ∑ e : {e // s e = x}, F x y e := by
  classical
  rw [Fintype.sum_prod_type, ← Fintype.sum_fiberwise s (fun e ↦ ∑ y, F (s e) y e)]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro e _
  simp only [e.2]

variable {X E : Type} (g : SymArcs X E) (T : E → E → Prop) (k : Fin 32)
    [Fintype E] {b D : ℕ}

private theorem U_le (x y : X) (e : E) : U g T k x y e ≤ count g 31 x y :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private theorem sum_U [DecidableEq X] (hT : ∀ x a, num (fun e ↦ g.src e = x ∧ T e a) ≤ b) (x y : X) :
    (∑ e : {e // g.src e = x}, U g T k x y e) ≤ b * count g 31 x y := by
  classical
  calc
    _ = ∑ p : W g 31 x y, num (fun e : {e // g.src e = x} ↦ T e.1 (p.1 k)) :=
      sum_num_swap _
    _ ≤ ∑ _p : W g 31 x y, b := by
      apply Finset.sum_le_sum; intro p _
      exact (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun e ↦ g.src e = x)
        (fun e ↦ T e (p.1 k)))).le.trans (hT x _)
    _ = _ := by simp [count, Nat.card_eq_fintype_card, Nat.mul_comm]

private theorem dst_cap (hD : ∀ x, num (fun e ↦ g.src e = x) ≤ D) (x : X) :
    num (fun e ↦ g.dst e = x) ≤ D := by
  apply le_trans _ (hD x)
  apply Nat.card_le_card_of_injective (fun a ↦ ⟨g.rev a.1, (g.src_rev a.1).trans a.2⟩)
  intro a b hab; exact Subtype.ext (g.rev.injective (congrArg Subtype.val hab))

variable [Fintype X] [DecidableEq X]

private theorem sum_U_sq (hT : ∀ x a, num (fun e ↦ g.src e = x ∧ T e a) ≤ b) :
    (∑ z : E × X, (U g T k (g.src z.1) z.2 z.1)^2) ≤ b * moment g 31 := by
  classical
  rw [group_endpoint g.src (fun x y e ↦ (U g T k x y e)^2)]
  simp only [moment, Finset.mul_sum]
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro y _
  calc
    _ ≤ ∑ e : {e // g.src e = x}, U g T k x y e * count g 31 x y := by
      apply Finset.sum_le_sum; intro e _; rw [pow_two]
      exact Nat.mul_le_mul_left _ (U_le g T k x y e)
    _ = _ := (Finset.sum_mul ..).symm
    _ ≤ (b * count g 31 x y) * count g 31 x y := Nat.mul_le_mul_right _ (sum_U g T k hT x y)
    _ = _ := by ring

private theorem sum_return_sq (hD : ∀ x, num (fun e ↦ g.src e = x) ≤ D) :
    (∑ z : E × X, (count g 30 z.2 (g.dst z.1))^2) ≤ D * moment g 30 := by
  classical
  rw [group_endpoint g.dst (fun x y _ ↦ (count g 30 y x)^2), Finset.sum_comm]
  simp only [moment, Finset.mul_sum]
  apply Finset.sum_le_sum; intro y _
  apply Finset.sum_le_sum; intro x _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ (dst_cap g hD x)

/-- For each prescribed position and comparison, the squared number of failing cycles
is at most `b H₆₄ D H₆₂`.  No division or positivity assumptions on the counts. -/
theorem single_test (hT : ∀ x a, num (fun e ↦ g.src e = x ∧ T e a) ≤ b)
    (hD : ∀ x, num (fun e ↦ g.src e = x) ≤ D) :
    num (Bad g T k)^2 ≤ (b * moment g 31) * (D * moment g 30) := by
  classical
  calc
    _ ≤ (∑ z : E × X, U g T k (g.src z.1) z.2 z.1 * count g 30 z.2 (g.dst z.1))^2 :=
      Nat.pow_le_pow_left (cut_bound g T k) 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := Nat.mul_le_mul (sum_U_sq g T k hT) (sum_return_sq g hD)

end Erdos713Partial.Prism.PTF
