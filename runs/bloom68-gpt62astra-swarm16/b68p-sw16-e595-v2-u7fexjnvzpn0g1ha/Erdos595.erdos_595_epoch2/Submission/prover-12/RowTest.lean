import Submission.RowFinal

/-! # Final test for rows of a masked array -/
namespace Erdos595.RowFinal
universe u v w
variable {J : Type u} {I : Type v} {K : Type w} [LinearOrder J] [LinearOrder I]

def Through (m : J → I → K) (x z : J) (j : I) (t : J → K) : Prop :=
  ∀ a, x < a → a ≤ z → t a = m a j

theorem exists_noRowFork
    (m : J → I → K) (row ray : J → I → I → (J → K) → J → ℕ)
    (transfer : ∀ ⦃z x y : J⦄, x < z → y < z → ∀ ⦃i j : I⦄, i < j → ∀ t : J → K,
      Through m x z j t → ∃ t', Through m x z j t' ∧
        row x i j t' y = row x i j t y ∧ ray x i j t' z = row x i j t z)
    (tested : ∀ ⦃x y z : J⦄, x < y → y < z → ∀ ⦃i j k : I⦄, i < j → j < k →
      ∀ t s : J → K, Through m x z j t → Through m y z k s →
      row x i j t y = ray x i j t z → ray x i j t z = ray y j k s z → False) :
    ∃ d : I → I → J → J → ℕ, ∀ ⦃i j k : I⦄, i < j → j < k →
      ∀ ⦃x y z : J⦄, x < y → y < z → d i j x y = d i j x z →
        d i j x z = d j k y z → False := by
  let key (j : I) (z : J) := m z j
  have hk (x z : J) (j : I) : Through m x z j (key j) := fun _ _ _ => rfl
  let d (i j : I) (x y : J) := row x i j (key j) y
  refine ⟨d, ?_⟩
  intro i j k hij hjk x y z hxy hyz hc₁ hc₂
  obtain ⟨t, ht, htold, htnew⟩ := transfer (hxy.trans hyz) hyz hij (key j) (hk _ _ _)
  obtain ⟨s, hs, -, hsnew⟩ := transfer hyz hyz hjk (key k) (hk _ _ _)
  exact tested hxy hyz hij hjk t s ht hs (htold.trans (hc₁.trans htnew.symm))
    (htnew.trans (hc₂.trans hsnew.symm))

end Erdos595.RowFinal
