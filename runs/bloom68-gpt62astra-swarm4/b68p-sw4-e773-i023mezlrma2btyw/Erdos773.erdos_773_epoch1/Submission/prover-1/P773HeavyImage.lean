import Mathlib

/-! # Counting *distinct* large signals in an average with bounded fibres

The denominator is `M²`, not `#T`: in the native prime-pair law the
normalization still includes the deleted diagonal. No phases or signs of the
summands are assumed to agree. -/
namespace P773HeavyImage
open Finset
noncomputable section

/-- Use the same off-diagonal domain for a fibre count and a nested `erase` sum. -/
theorem sum_offDiag {α V : Type*} [DecidableEq α] [AddCommMonoid V]
    (S : Finset α) (v : α × α → V) :
    ∑ p ∈ S.offDiag, v p = ∑ x ∈ S, ∑ y ∈ S.erase x, v (x,y) := by
  classical
  have ht : S.offDiag = (S ×ˢ S).filter (fun p => p.2 ≠ p.1) := by
    ext p; simp [mem_offDiag, ne_comm, and_assoc]
  rw [ht, sum_filter, sum_product]
  apply sum_congr rfl; intro x _
  have he : S.erase x = S.filter (· ≠ x) := by ext y; simp [and_comm]
  rw [he, sum_filter]

/-- If the norm of the normalized sum is at least `1/K`, then the labels
above `1/(2K)` have cardinal at least `P²/(2*d*C*K³)`. The multiplication
form also handles zero caps without division. `P ≤ K*M` expresses richness. -/
theorem many_distinct {α β : Type*} [DecidableEq β] (T : Finset α) (π : α → β) (v : β → ℂ)
    {d M P : ℕ} {C K : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (hcount : T.card ≤ M^2)
    (hrich : (P:ℝ) ≤ K*M) (hf : ∀ b, (T.filter fun x => π x = b).card ≤ d)
    (hb : ∀ x ∈ T, ‖v (π x)‖ ≤ C) (hsig : 1/K ≤ ‖(∑ x ∈ T, v (π x))/(M:ℂ)^2‖) :
    ∃ B ⊆ T.image π, (P:ℝ)^2 ≤ (2*d*C*K^3) * B.card ∧ ∀ b ∈ B, 1/(2*K) ≤ ‖v b‖ := by
  classical
  let H := T.filter fun x => 1/(2*K) ≤ ‖v (π x)‖
  refine ⟨H.image π, image_subset_image (filter_subset _ _), ?_, ?_⟩
  · have hM : 0 < (M:ℝ) := by
      by_contra! h
      have hm : M = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg M)
      simp [hm] at hsig
      linarith [one_div_pos.mpr hK]
    rw [norm_div, norm_pow, Complex.norm_natCast] at hsig
    have hs := ((le_div_iff₀ (sq_pos_of_pos hM)).mp hsig).trans (norm_sum_le _ _)
    have hlow : (M:ℝ)^2 ≤ K*(∑ x ∈ T, ‖v (π x)‖) := by
      calc _ = K*(1/K*(M:ℝ)^2) := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left hs hK.le
    have up : ∑ x ∈ T, (2*K)*‖v (π x)‖ ≤ (T.card:ℝ) + H.card * ((2*K)*C) := calc
      _ ≤ ∑ x ∈ T, ((1:ℝ) + if 1/(2*K) ≤ ‖v (π x)‖ then (2*K)*C else 0) := by
        apply sum_le_sum; intro x hx
        split_ifs with h
        · linarith [mul_le_mul_of_nonneg_left (hb x hx) (by positivity : 0 ≤ 2*K)]
        · have := (lt_div_iff₀ (show 0<2*K by positivity)).mp (lt_of_not_ge h)
          linarith
      _ = _ := by rw [sum_add_distrib, ←sum_filter]; simp [H]
    rw [←mul_sum] at up
    have hH : H.card ≤ d*(H.image π).card := card_le_mul_card_image H d fun b _ =>
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hf b)
    have hHr : (H.card:ℝ) ≤ d*((H.image π).card:ℝ) := by exact_mod_cast hH
    have ht : (T.card:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast hcount
    have hm : (M:ℝ)^2 ≤ (d*((H.image π).card:ℝ))*((2*K)*C) := by
      linarith [mul_le_mul_of_nonneg_right hHr (show 0 ≤ (2*K)*C by positivity)]
    calc (P:ℝ)^2 ≤ (K*(M:ℝ))^2 := by gcongr
         _ ≤ K^2 * ((d*((H.image π).card:ℝ))*((2*K)*C)) := by rw [mul_pow]; gcongr
         _ = _ := by ring
  · intro b hb'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb'
    exact (mem_filter.mp hx).2

end
end P773HeavyImage
