import Submission.Proof.ClassSmooth126

/-! # Cauchy on the unsplit score, then extension to the whole dyad -/
namespace Erdos970.Research.Short127
open Finset
open scoped ComplexConjugate
noncomputable section

/-- Per-pair majorants are charged *after* normalizing by `P`. The hypothesis on
`H` is only the sum of the norms of the joint complex scores. -/
theorem energy {P : ℕ} (T H : Finset ℕ) (a : ℕ → ℂ) (f : ℕ → ℕ → ℂ)
    (box : H ⊆ Ico P (P+P)) (ne : H.Nonempty) {δ : ℝ} (dt : 0≤δ)
    (signal : H.card*δ ≤ ∑ v ∈ H, ‖∑ k ∈ T, a k*f k v‖) (B : ℕ → ℕ → ℝ)
    (pair : ∀ k ∈ T, ∀ j ∈ T, ‖∑ i ∈ range P, f k (P+i)*conj (f j (P+i))‖ ≤ P*B k j) :
    (H.card:ℝ)*δ^2 ≤ P * ∑ k ∈ T, ‖a k‖ * ∑ j ∈ T, ‖a j‖*B k j := by
  let z := fun v => ∑ k ∈ T, a k*f k v
  have pos : 0<(H.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have low : (H.card:ℝ)*δ^2 ≤ ∑ v ∈ H, ‖z v‖^2 := by
    have c := (pow_le_pow_left₀ (by positivity) signal 2).trans sq_sum_le_card_mul_sum_sq
    apply le_of_mul_le_mul_left _ pos; change _ ≤ H.card * ∑ v ∈ H, ‖∑ k ∈ T, a k*f k v‖^2; linarith only [c]
  apply low.trans
  have sub : ∑ v ∈ H, ‖z v‖^2 ≤ ∑ i ∈ range P, ‖z (P+i)‖^2 := by
    apply (sum_le_sum_of_subset_of_nonneg box (fun _ _ _ => sq_nonneg _)).trans_eq
    apply sum_nbij' (· - P) (P+·)
    · intro v hv; have := mem_Ico.mp hv; exact mem_range.mpr (by omega)
    · intro i hi; have := mem_range.mp hi; exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro v hv; have := mem_Ico.mp hv; omega
    · intro i _; omega
    · intro v hv; rw [Nat.add_sub_of_le (mem_Ico.mp hv).1]
  apply sub.trans
  let corr := fun k j => ∑ i ∈ range P, f k (P+i)*conj (f j (P+i))
  have eqn : ((∑ i ∈ range P, ‖z (P+i)‖^2 : ℝ):ℂ) = ∑ k ∈ T, ∑ j ∈ T, (a k*conj (a j))*corr k j := by
    have e (v : ℕ) : ((‖z v‖^2:ℝ):ℂ) = ∑ k ∈ T, ∑ j ∈ T, (a k*conj (a j))*(f k v*conj (f j v)) := by
      rw [Complex.ofReal_pow,← Complex.mul_conj']; dsimp only [z]
      simp only [map_sum,map_mul,sum_mul,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro k _; apply sum_congr rfl; intro j _; ring
    rw [Complex.ofReal_sum]; simp_rw [e]; rw [sum_comm]; apply sum_congr rfl; intro k _; rw [sum_comm]; apply sum_congr rfl; intro j _; dsimp only [corr]; rw [mul_sum]
  have nn : 0≤ ∑ i ∈ range P, ‖z (P+i)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← abs_of_nonneg nn,← Real.norm_eq_abs,← Complex.norm_real,eqn,mul_sum]
  apply norm_sum_le_of_le; intro k hk
  rw [← mul_assoc,mul_sum]
  apply norm_sum_le_of_le; intro j hj; simp only [norm_mul,Complex.norm_conj]
  calc _ ≤ (‖a k‖*‖a j‖)*(P*B k j) := mul_le_mul_of_nonneg_left (pair k hk j hj) (by positivity)
       _ = _ := by ring

/-- One high-correlation exceptional set in each numerical row. No factor
`#T` accompanies a uniform error. -/
theorem charge_rows (T : Finset ℕ) (a : ℕ → ℂ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    {M Z E X : ℝ} (mass : ∑ k ∈ T, ‖a k‖ ≤ M) (sup : ∀ k ∈ T, ‖a k‖≤Z) (ep : 0≤E) (lp : 0≤Z) (xp : 0≤X)
    (count : ∀ k ∈ T, ((T.filter (bad k)).card:ℝ) ≤ X) :
    ∑ k ∈ T, ‖a k‖ * ∑ j ∈ T, ‖a j‖*(E + if bad k j then 1 else 0) ≤
      M * (M*E+Z*X) := by
  have mp := (sum_nonneg (s:=T) fun k _ => norm_nonneg (a k)).trans mass
  calc _ ≤ ∑ k ∈ T, ‖a k‖*(M*E+Z*X) := by
            apply sum_le_sum; intro k hk; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            simp only [mul_add,sum_add_distrib,← sum_mul,mul_ite,mul_one,mul_zero,← sum_filter]
            apply add_le_add (mul_le_mul_of_nonneg_right mass ep)
            calc _ ≤ ∑ _ ∈ T.filter (bad k), Z := sum_le_sum fun j hj => sup j (mem_filter.mp hj).1
                 _ ≤ _ := by simp only [sum_const,nsmul_eq_mul]; rw [mul_comm Z]; gcongr; exact count k hk
         _ ≤ _ := by rw [← sum_mul]; gcongr

end
end Erdos970.Research.Short127
