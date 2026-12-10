import Submission.FlagRouteBase

/-! # Fresh opposite flags from the one-label diffusion condition -/
namespace FlagWalk
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V} (C : Complex G)

/-- A finite union bound, accounting for hits in either coordinate and not excluding the
starting state from the blocker. -/
theorem exists_fresh_positive {p : ℝ} (hd : C.diffuse p) (x : C.F) (B : Finset V)
    (small : (B.card : ℝ)*p < 1) : ∃ y : C.F, 0 < C.K x y ∧ y.val.1 ∉ B ∧ y.val.2 ∉ B := by
  classical
  by_contra no
  let z (v : V) (y : C.F) : ℝ := if y.val.1 = v ∨ y.val.2 = v then C.K x y else 0
  have nz (v y) : 0 ≤ z v y := by dsimp only [z]; split <;> first | exact C.K_nonneg x y | rfl
  have bound (y : C.F) : C.K x y ≤ ∑ v ∈ B, z v y := by
    by_cases pos : 0 < C.K x y
    · obtain ⟨v,hv,hit⟩ : ∃ v ∈ B, y.val.1 = v ∨ y.val.2 = v := by
        by_cases h₁ : y.val.1 ∈ B
        · exact ⟨_,h₁,Or.inl rfl⟩
        by_cases h₂ : y.val.2 ∈ B
        · exact ⟨_,h₂,Or.inr rfl⟩
        exact (no ⟨y,pos,h₁,h₂⟩).elim
      simpa only [z, if_pos hit] using single_le_sum (fun v _ => nz v y) hv
    · exact (le_of_not_gt pos).trans (sum_nonneg fun v _ => nz v y)
  apply not_le.mpr small
  calc
    (1 : ℝ) = ∑ y, C.K x y := (C.row_sum x).symm
    _ ≤ ∑ y, ∑ v ∈ B, z v y := sum_le_sum fun y _ => bound y
    _ = ∑ v ∈ B, ∑ y, z v y := sum_comm
    _ ≤ B.card • p := B.sum_le_card_nsmul _ _ fun v _ => by simpa [sum_filter,z] using hd x v
    _ = _ := nsmul_eq_mul ..

/-- Local supply of cross-active opposite flags, with no stationary positivity assumption. -/
theorem fresh_of_diffuse {m : ℕ} {p : ℝ} (hd : C.diffuse p) (small : (m : ℝ)*p < 1) : Fresh C m := by
  intro x B hB
  have hp : 0 ≤ p := le_trans (sum_nonneg fun y _ => C.K_nonneg x y) (hd x x.val.1)
  obtain ⟨y,pos,out₁,out₂⟩ := exists_fresh_positive C hd x B
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) hp).trans_lt small)
  exact ⟨y,C.cross x y pos,out₁,out₂⟩

end FlagWalk
