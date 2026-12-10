import FormalConjecturesUtil

/-!
# Avoiding forbidden tuples in a finite sample

We count samples padded with three extra values. At a violation of arity `k`, the `k`
forbidden entries can be exchanged with `k` of the padding values. Thus we can cover all
padded bad samples using an arbitrary sample, a choice of indices, a forbidden tuple,
and just `3 - k` further values. This avoids any lower bound on the number of indices.
-/

namespace Trident.OpenTriple

open Fintype (card)
open Function (update)

/-- A finite sample can simultaneously avoid forbidden values, ordered pairs and ordered
triples if the sum of the three first-moment bounds is strictly less than one (after
clearing denominators). Only the indices in a pair or triple must be distinct. -/
theorem exists_sample_avoiding {U I : Type*} [Fintype U] [Fintype I]
    (e1 : Finset U) (e2 : Finset (U × U)) (e3 : Finset (U × (U × U)))
    (hn : 0 < card U)
    (h : card I * e1.card * card U ^ 2 + card I ^ 2 * e2.card * card U +
      card I ^ 3 * e3.card < card U ^ 3) :
    ∃ f : I → U, (∀ i, f i ∉ e1) ∧
      (∀ i j, i ≠ j → (f i, f j) ∉ e2) ∧
      (∀ i j l, i ≠ j → j ≠ l → i ≠ l → (f i, (f j, f l)) ∉ e3) := by
  classical
  let Code := (I × ↥e1 × U × U) ⊕ (I × I × ↥e2 × U) ⊕ (I × I × I × ↥e3)
  -- Plant the forbidden entries in the sample, saving the displaced values in the padding.
  let decode : ((I → U) × Code) → (I → U) × U × U × U
    | (g, .inl (i, u, b, c)) => (update g i u.val, g i, b, c)
    | (g, .inr (.inl (i, j, u, c))) =>
      (update (update g j u.val.2) i u.val.1, g i, g j, c)
    | (g, .inr (.inr (i, j, l, u))) =>
      (update (update (update g l u.val.2.2) j u.val.2.1) i u.val.1, g i, g j, g l)
  have hF : 0 < card (I → U) := by
    rw [Fintype.card_fun]
    exact pow_pos hn _
  have hlt : card ((I → U) × Code) < card ((I → U) × U × U × U) := by
    simpa only [Code, Fintype.card_prod, Fintype.card_sum, Fintype.card_coe,
      pow_succ, pow_zero, one_mul, mul_assoc, add_assoc] using Nat.mul_lt_mul_of_pos_left h hF
  have hmiss : ¬ ∀ x, ∃ y, decode y = x := fun hs =>
    hlt.not_ge (Fintype.card_le_of_surjective decode hs)
  obtain ⟨⟨f, a, b, c⟩, hm⟩ := not_forall.mp hmiss
  -- Any violation by this `f` would give an explicit preimage of the missing output.
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi
    apply hm
    exact ⟨(update f i a, .inl (i, ⟨f i, hi⟩, b, c)), by simp [decode]⟩
  · intro i j hij he
    apply hm
    refine ⟨(update (update f j b) i a, .inr (.inl (i, j, ⟨(f i, f j), he⟩, c))), ?_⟩
    simp [decode, hij.symm]
    funext x
    simp only [Function.update_apply]
    split_ifs <;> subst_vars <;> rfl
  · intro i j l hij hjl hil he
    apply hm
    refine ⟨(update (update (update f l c) j b) i a,
      .inr (.inr (i, j, l, ⟨(f i, (f j, f l)), he⟩))), ?_⟩
    simp [decode, hij.symm, hjl.symm, hil.symm]
    funext x
    simp only [Function.update_apply]
    split_ifs <;> subst_vars <;> rfl

end Trident.OpenTriple
