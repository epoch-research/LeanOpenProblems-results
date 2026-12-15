import Submission.Puncture
import Submission.Series

/-! # Simultaneous control of correlations near unit and near zero -/

namespace Erdos508.Average
noncomputable section

structure Bounds (c : ℂ → ℝ) where
  L : ℝ
  hL : 0 ≤ L
  ρ : ℕ → ℝ
  pos : ∀ n, 0 < ρ n
  unit : ∀ n (x y p q : ℂ), dist x y = 1 → dist x p < ρ n → dist y q < ρ n → c (q-p) ≤ err n
  upper : ∀ n (x p q : ℂ), dist x p < ρ n → dist x q < ρ n → p ≠ q → c (q-p) ≤ L + err n ^ 2
  lower : ∀ n (x p q : ℂ), dist x p < ρ n → dist x q < ρ (n+1) → L - err n ^ 2 ≤ c (q-p)

theorem fine (A : IsoMean) (f : ℂ → Fin 5) (hf : ∀ x y, dist x y = 1 → f x ≠ f y) :
    Nonempty (Bounds (A.corr f)) := by
  obtain ⟨L,hl,h',h⟩ := (A.radial f).origin
  choose δ hd hδ using fun n => h ((err n)^2) (sq_pos_of_pos (err_pos n))
  choose σ hs hσ using fun n => A.small_agreement f hf (err_pos n)
  let ρ (n : ℕ) := min (σ n) (min (δ n) (δ (n-1))) / 2
  have pos (n : ℕ) : 0 < ρ n := by unfold ρ; have := hd n; have := hd (n-1); have := hs n; positivity
  have d (n) : 2*ρ n ≤ δ n := by
    have := (min_le_right (σ n) (min (δ n) (δ (n-1)))).trans (min_le_left _ _)
    unfold ρ;linarith
  refine ⟨L,hl,ρ,pos,?_,?_,?_⟩
  · intro n x y p q dxy hp hq
    rw [A.corr_move]
    apply (hσ n p q _).le
    have e := dist_dist_dist_le x y p q
    rw [Real.dist_eq,dxy,abs_sub_comm] at e
    have : 2*ρ n ≤ σ n := by
      unfold ρ
      linarith [min_le_left (σ n) (min (δ n) (δ (n-1)))]
    linarith
  · intro n x p q hp hq ne
    have r : ‖q-p‖ < δ n := by
      rw [← dist_eq_norm_sub]
      linarith [dist_triangle_left q p x,d n,dist_comm x p,dist_comm x q]
    exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (hδ n _ (sub_ne_zero.mpr ne.symm) r).le))
  · intro n x p q hp hq
    by_cases e : q = p
    · rw [e,sub_self,A.corr_one]; linarith [sq_nonneg (err n)]
    have t : 2*ρ (n+1) ≤ δ n := by
      have := (min_le_right (σ (n+1)) (min (δ (n+1)) (δ n))).trans (min_le_right _ _)
      unfold ρ;rw [Nat.add_sub_cancel]; linarith
    have r : ‖q-p‖ < δ n := by
      rw [← dist_eq_norm_sub]
      linarith [dist_triangle_left q p x,d n,dist_comm x p,dist_comm x q]
    linarith [abs_lt.mp (hδ n _ (sub_ne_zero.mpr e) r)]

end
end Erdos508.Average
