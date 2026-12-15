import Submission.Flow

/-! Support and square-sum estimates for the physical graph tests. -/
namespace E821.Band
open Finset
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι]

theorem col_boxed [DecidableEq ι] (R : ℕ) (F : ℕ → ℂ) : b.boxed R (b.col (ι := ι) R F) := by
  intro s t ht
  rw [col, if_neg]
  intro h
  have := mem_Icc.mp h.1
  rw [abs_of_nonneg (show 0 ≤ t by omega)] at ht
  omega

theorem col_sup [DecidableEq ι] (R : ℕ) (F : ℕ → ℂ) (T : ℝ) (ht : 0 ≤ T)
    (hF : ∀ n, ‖F n‖ ≤ T)
    (s : b.Labels ι) (t : ℤ) : ‖b.col R F s t‖ ≤ T := by
  unfold col
  split
  · exact hF _
  · rwa [norm_zero]

variable [DecidableEq ι]

/-- For fixed labels only the positive multiples of their product contribute. -/
private lemma col_sum_le (R : ℕ) (F : ℕ → ℂ) (hf : b.invariant F) (s : b.Labels ι) :
    (∑ t ∈ Icc (-(R : ℤ)) R, ‖b.col R F s t‖^2) ≤
      ∑ u ∈ Icc 1 (R / b.prod univ s), ‖F u‖^2 := by
  let d := b.prod univ s
  have hd : 0 < d := b.prod_pos _ _
  calc
    _ = ∑ u ∈ Icc 1 (R / d), ‖b.col R F s (↑(d*u) : ℤ)‖^2 := by
      symm
      refine sum_of_injOn (fun u : ℕ => (↑(d*u) : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
      · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd (Int.ofNat_injective h)
      · intro u hu
        have h := (Nat.le_div_iff_mul_le hd).mp (mem_Icc.mp hu).2
        rw [mul_comm] at h
        exact mem_Icc.mpr (by dsimp only; omega)
      · intro t _ hout
        have hoff : ¬ (t.toNat ∈ Icc 1 R ∧ b.valid s t.toNat) := by
          rintro ⟨ht, _, u, hu⟩
          change t.toNat = d * u at hu
          rw [mem_Icc, hu] at ht
          apply hout
          refine ⟨u, mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left ht.1, ?_⟩, ?_⟩
          · rw [Nat.le_div_iff_mul_le hd, mul_comm]; exact ht.2
          · dsimp only; omega
        rw [col, if_neg hoff]; simp
    _ ≤ _ := by
      refine sum_le_sum fun u _ => ?_
      simp only [col, Int.toNat_natCast, d, b.invariant_prod hf]
      split
      · exact le_rfl
      · simp

theorem col_sq (W : ℕ) (F : ℕ → ℂ) (hf : b.invariant F) (M : ℝ) (hm : 0 ≤ M)
    (hF : ∀ N ≤ 4*W, (∑ n ∈ Icc 1 N, ‖F n‖^2) ≤ N*M) :
    b.sq (4*W) (b.col (ι := ι) (4*W) F) ≤ 4*W * b.L^(Fintype.card ι) * M := by
  unfold sq
  calc
    _ ≤ ∑ s : b.Labels ι, (b.labels ι).w s * (4*W * b.L^(Fintype.card ι) * M) := by
      refine sum_le_sum fun s _ => (b.col_sum_le (4*W) F hf s).trans ?_
      refine (hF _ (Nat.div_le_self _ _)).trans ?_
      refine (mul_le_mul_of_nonneg_right Nat.cast_div_le hm).trans_eq ?_
      rw [b.iid_W]
      push_cast
      field_simp [b.Lpos.ne', (b.prod_pos univ s).ne']
    _ = _ := by rw [← sum_mul, (b.labels ι).one, one_mul]

/-- On the dyadic support the extra row factor has norm at most one. -/
theorem row_sq (W : ℕ) (τ : ℝ) (F : ℕ → ℂ) (hf : b.invariant F) (M : ℝ) (hm : 0 ≤ M)
    (hF : ∀ N ≤ 4*W, (∑ n ∈ Icc 1 N, ‖F n‖^2) ≤ N*M) :
    b.sq (4*W) (b.row (ι := ι) W τ F) ≤ 4*W * b.L^(Fintype.card ι) * M := by
  refine le_trans ?_ (b.col_sq (ι := ι) W F hf M hm hF)
  unfold sq
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  unfold row
  split
  · rename_i h
    have ht := mem_Ico.mp h.1
    have hmem : t.toNat ∈ Icc 1 (4*W) := mem_Icc.mpr (by omega)
    rw [col, if_pos ⟨hmem, h.2⟩, Complex.norm_conj, norm_mul, norm_mul, norm_e, mul_one,
      norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (div_le_one_of_le₀ (Nat.cast_le.mpr ht.1) (by positivity))
  · rw [norm_zero]; exact norm_nonneg _

end E821.Band
