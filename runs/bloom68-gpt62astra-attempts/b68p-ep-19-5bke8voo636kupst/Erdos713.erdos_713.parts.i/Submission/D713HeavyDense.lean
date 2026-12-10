import Submission.D713HeavyGraph

/-! Polynomial surplus: after disjoint-mark selection the real spine graph has
order `n` and at least a fixed multiple of `n^(1+1/256)` distinct edges. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Heavy
open Filter Finset SimpleGraph
open scoped Classical
noncomputable section

theorem dense (c C θ : ℝ) (hc : 0<c) (hC : 0<C) (hθ : 0<θ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (D : Deck G), D.Regular c C →
      D.books.card ≤ 2*D.heavy.card → ∃ S : Selection D θ, (n:ℝ)^(1+1/512:ℝ) ≤ S.graph.edgeFinset.card := by
  let K := 2 * cost C θ
  have lim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/512)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_ge_atTop (K/c),eventually_gt_atTop (0:ℕ)] with n big pos
  change K/c ≤ (n:ℝ)^(1/512:ℝ) at big
  intro G D reg many
  obtain ⟨S,charge⟩ := select D hC hθ reg
  simp only [Fintype.card_fin] at charge
  have low := reg.1; simp only [Fintype.card_fin] at low
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr pos
  have hp : (n:ℝ)^(3/2:ℝ) = n*Real.sqrt n := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add hn, Real.rpow_one,← Real.sqrt_eq_rpow]
  rw [hp] at low
  have half : (D.books.card:ℝ) ≤ 2*D.heavy.card := by exact_mod_cast many
  have h₁ : (n:ℝ)*c ≤ S.reps.card*K := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos hn)
    dsimp only [K]; linarith only [low,half,charge]
  have h₂ : (n:ℝ) ≤ S.reps.card*(n:ℝ)^(1/512:ℝ) := calc
    _ ≤ S.reps.card*K/c := (le_div_iff₀ hc).mpr h₁
    _ = S.reps.card*(K/c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left big (Nat.cast_nonneg _)
  refine ⟨S,?_⟩; apply le_trans _ (by simpa only [Fintype.card_fin] using S.edges)
  rw [Real.rpow_add hn,Real.rpow_one,show (1/256:ℝ) = 1/512+1/512 by norm_num,Real.rpow_add hn,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₂ (Real.rpow_pos_of_pos hn _).le

end
end D713.Pack.Heavy
