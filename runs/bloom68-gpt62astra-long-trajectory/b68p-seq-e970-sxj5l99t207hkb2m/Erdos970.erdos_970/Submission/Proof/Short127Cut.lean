import Submission.Proof.Short127Weights

/-! # Eliminating aliased physical scales using the actual smoothing box

A single short sinc suffices: large unsplit signal forces
`|h| N/(P m K) ≤ M C L³ / δ` (up to the fixed dyad ratio). -/
namespace Erdos970.Research.Short127
open Finset ClassSmooth126
noncomputable section

theorem weight_cut {N b l P m K k v : ℕ} (pp : 0<P) (mp : 0 < m) (kp : 0 < k) (lo : P ≤ v) (hi : v≤2*P)
    {h : ℤ} (hn : h≠0) (half : 2*|(h:ℝ)| ≤ (P:ℝ)*m*k) {C : ℝ} (ub : (k:ℝ)≤C*K) :
    ‖weightAt N b l h m k v‖ * (|(h:ℝ)| *((b:ℝ)+1)) ≤ C*((P:ℝ)*m*K) := by
  let u := ((v:ℝ)*m*k)⁻¹
  have vp := pp.trans_le lo
  have up : 0<u := by dsimp [u]; positivity
  have hh : 2*|(h:ℝ)*u|≤1 := by
    rw [abs_mul,abs_of_pos up,← mul_assoc]; dsimp [u]; rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact half.trans (by gcongr)
  have d := numerical_decay N b (l+1) up hn hh
  have H : 1≤|(h:ℝ)| := by simpa only [Nat.cast_natAbs,Int.cast_abs] using (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr hn) : (1:ℝ)≤h.natAbs)
  have hp : 0 < |(h:ℝ)| := by linarith
  let x := 1/(2*|(h:ℝ)*u| *((b:ℝ)+1))
  have xp : 0≤x := by dsimp [x]; positivity
  have e : ‖weightAt N b l h m k v‖ ≤ x := by
    by_cases h : 1≤x
    · exact (numerical_unit _ _ _ up hn hh).trans h
    · have pow : x^(l+1) ≤ x := by rw [pow_succ]; exact mul_le_of_le_one_left xp (pow_le_one₀ xp (le_of_not_ge h))
      exact d.trans ((mul_le_of_le_one_left (pow_nonneg xp _) ((div_le_one (by positivity)).mpr (by linarith))).trans pow)
  calc _ ≤ x*(|(h:ℝ)| *((b:ℝ)+1)) := by gcongr
       _ = ((v:ℝ)*m*k)/2 := by dsimp only [x]; rw [abs_mul,abs_of_pos up]; dsimp only [u]; field_simp [hp.ne']
       _ ≤ _ := by
         have e1 : (v:ℝ) ≤ 2*P := by exact_mod_cast hi
         have e2 := mul_le_mul (mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg (α:=ℝ) m)) ub (Nat.cast_nonneg _) (by positivity : 0≤2*(P:ℝ)*m)
         linarith only [e2]

/-- Generic coefficient budget applied to the actual short sinc. Works with a
mean lower bound; the maximizing tuple or owner need not have been preselected. -/
theorem cut_of_signal {N b l P m K : ℕ} (pp : 0<P) (mp : 0 < m) {h : ℤ} (hn : h≠0)
    (T H : Finset ℕ) (ne : H.Nonempty) (box : H ⊆ Ico P (P+P)) (a : ℕ → ℂ) (phase : ℕ → ℕ → ℂ)
    {C M δ : ℝ} (ub : ∀ k ∈ T, (k:ℝ)≤C*K) (kp : ∀ k ∈ T, 0<k)
    (half : ∀ k ∈ T, 2*|(h:ℝ)| ≤ (P:ℝ)*m*k) (unit : ∀ k ∈ T, ∀ v ∈ H, ‖phase k v‖≤1)
    (mass : ∑ k ∈ T, ‖a k‖≤M) (cn : 0≤C) (signal : H.card*δ ≤ ∑ v ∈ H, ‖∑ k ∈ T, a k*(phase k v*weightAt N b l h m k v)‖) :
    δ*(|(h:ℝ)| *((b:ℝ)+1)) ≤ M*(C*((P:ℝ)*m*K)) := by
  let Y := |(h:ℝ)| *((b:ℝ)+1)
  have yn : 0≤Y := by dsimp [Y]; positivity
  have each (v) (hv : v∈H) : ‖∑ k ∈ T, a k*(phase k v*weightAt N b l h m k v)‖*Y ≤ M*(C*((P:ℝ)*m*K)) := by
    have ⟨lo,hi⟩ := mem_Ico.mp (box hv)
    calc _ ≤ (∑ k ∈ T, ‖a k*(phase k v*weightAt N b l h m k v)‖)*Y := mul_le_mul_of_nonneg_right (norm_sum_le ..) yn
         _ ≤ ∑ k ∈ T, ‖a k‖ * (C*((P:ℝ)*m*K)) := by
           rw [sum_mul]; apply sum_le_sum; intro k hk; simp only [norm_mul]; rw [mul_assoc,mul_assoc]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
           apply (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) yn) (unit _ hk _ hv)).trans
           exact weight_cut pp mp (kp k hk) lo (by omega) hn (half k hk) (ub k hk)
         _ ≤ _ := by rw [← sum_mul]; gcongr
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr ne) : (0:ℝ)<H.card)
  rw [← mul_assoc]; apply (mul_le_mul_of_nonneg_right signal yn).trans; rw [sum_mul]
  exact (sum_le_sum each).trans_eq (by simp only [sum_const,nsmul_eq_mul])

end
end Erdos970.Research.Short127
