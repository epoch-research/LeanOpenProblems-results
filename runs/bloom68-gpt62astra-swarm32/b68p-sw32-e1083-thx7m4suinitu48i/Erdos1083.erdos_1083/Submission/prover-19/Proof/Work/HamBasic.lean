import FormalConjecturesUtil

/-! # Coefficients, general position, and strict-side balance for homogeneous cuts -/

namespace HamCut

abbrev Coeff (m : ℕ) := Fin (m + 1) → ℝ

noncomputable def dotH {m : ℕ} (x h : Coeff m) : ℝ := ∑ i, x i * h i

def GenPos {m : ℕ} {α : Type*} [Fintype α] (v : α → Coeff m) : Prop :=
  ∀ S : Finset α, S.card ≤ m + 1 → LinearIndependent ℝ (fun a : S => v a)

def Balanced {m : ℕ} {α : Type*} [Fintype α] (col : α → Fin m)
    (v : α → Coeff m) (h : Coeff m) : Prop := by
  classical
  exact ∀ i : Fin m,
    2 * (Finset.univ.filter fun a => col a = i ∧ dotH (v a) h < 0).card ≤
        (Finset.univ.filter fun a => col a = i).card ∧
    2 * (Finset.univ.filter fun a => col a = i ∧ 0 < dotH (v a) h).card ≤
        (Finset.univ.filter fun a => col a = i).card

end HamCut
