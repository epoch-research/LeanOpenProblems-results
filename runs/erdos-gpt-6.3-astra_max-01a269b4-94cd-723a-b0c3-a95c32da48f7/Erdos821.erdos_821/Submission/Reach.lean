import Submission.Spread
/-! Transfer a walk estimate to integer data by Fourier inversion on a finite window. -/
noncomputable section
namespace E821.Band
open Finset
open scoped Classical

private abbrev Mode (N : ℕ) := AddChar (ZMod (2*N+1)) ℂ

private def angle {N : ℕ} (χ : Mode N) : ℝ := (χ 1).arg / (2 * Real.pi)

private lemma mode_jump {N : ℕ} (χ : Mode N) (rev : Bool) (d : ℕ) :
    χ (jump rev d) = e (angle χ * jump rev d) := by
  have he : e (angle χ) = χ 1 := by
    rw [e, Real.fourierChar_apply, angle, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    simpa only [χ.norm_apply, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (χ 1)
  have hd : χ d = e (angle χ * d) := by
    rw [mul_comm (angle χ), e_nat_mul, he, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  cases rev <;> simp [jump, AddChar.map_neg_eq_conj, mul_neg, hd]

/-- Index the window `[-N,N]` by residues `x`, translating its center to `N`. -/
private def windowCoeff (N : ℕ) (f : ℤ → ℂ) (χ : Mode N) : ℂ :=
  (∑ x : ZMod (2*N+1), χ (N - x) * f ((x.val : ℤ) - N)) / (↑(2*N+1 : ℕ) : ℂ)

private lemma window_bound (N : ℕ) (f : ℤ → ℂ) (χ : Mode N) (K : ℝ)
    (hf : ∀ u, ‖f u‖ ≤ K) : ‖windowCoeff N f χ‖ ≤ K := by
  rw [windowCoeff, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _x : ZMod (2*N+1), K := norm_sum_le_of_le _ fun x _ => by
      rw [norm_mul, χ.norm_apply, one_mul]
      exact hf _
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_comm]

private lemma window_inversion (N : ℕ) (f : ℤ → ℂ) (u : ℤ) (hu : |u| ≤ N) :
    ∑ χ : Mode N, χ u * windowCoeff N f χ = f u := by
  have := abs_le.mp hu
  have hv := ZMod.val_intCast (n := 2*N+1) (u+N)
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.cast_add, Int.cast_natCast] at hv
  simp only [windowCoeff, ← mul_div_assoc, ← sum_div, mul_sum, ← mul_assoc,
    ← AddChar.map_add_eq_mul, ← add_sub_assoc]
  rw [sum_comm]
  simp only [← sum_mul, AddChar.sum_apply_eq_ite, ZMod.card, sub_eq_zero, ite_mul,
    zero_mul, sum_ite_eq, mem_univ, if_true, hv, add_sub_cancel_right]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))

variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- At displacement `u`, all remaining endpoints still lie in the original window. -/
private lemma stroll_expand (C : b.Coef ι) (D N : ℕ) (g : b.Labels ι → ℤ → ℂ)
    (t : ℤ) (j : ℕ) (rev : Bool) (s : b.Labels ι) (u : ℤ)
    (hu : |u| + ↑(j*D : ℕ) ≤ (N : ℤ)) :
    b.stroll C D j rev g s (t+u) =
      ∑ m : b.Labels ι × Mode N, m.2 u * windowCoeff N (fun v => g m.1 (t+v)) m.2 *
        b.walk C D (angle m.2) j rev (b.vac m.1) s (t+u : ℤ) := by
  induction j generalizing rev s u with
  | zero =>
    rw [stroll, Fintype.sum_prod_type, sum_eq_single s]
    · simpa only [walk, vac, if_true, mul_one] using
        (window_inversion N (fun v => g s (t+v)) u (by simpa using hu)).symm
    · intro z _ hz
      simp [walk, vac, Ne.symm hz]
    · simp
  | succ j ih =>
    rw [stroll, shop]
    simp only [walk, hop, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have hu' : |u + jump rev d| + ↑(j*D : ℕ) ≤ (N : ℤ) := by
      rw [Nat.succ_mul] at hu
      have := mem_range.mp hd
      have hj : |jump rev d| = d := by cases rev <;> simp [jump]
      have := abs_add_le u (jump rev d)
      omega
    rw [add_assoc, ih (!rev) z _ hu', mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [Int.cast_add, AddChar.map_add_eq_mul, mode_jump, add_assoc]
    ac_rfl

/-- The coefficients may depend on the observation point, but the modes are fixed. -/
private lemma sq_mix {α : Type} [Fintype α] (R : ℕ) (f : α → b.Labels ι → ℤ → ℂ)
    (a : α → ℤ → ℂ) (K M : ℝ) (ha : ∀ i t, ‖a i t‖ ≤ K) (hf : ∀ i, b.sq R (f i) ≤ M) :
    b.sq R (fun s t => ∑ i, a i t * f i s t) ≤ ((Fintype.card α : ℝ)^2 * K^2) * M := by
  calc
    _ ≤ (Fintype.card α : ℝ) * K^2 * ∑ i, b.sq R (f i) := by
      unfold sq
      conv_rhs => rw [sum_comm, mul_sum]
      refine sum_le_sum fun s _ => ?_
      conv_rhs => rw [sum_comm, mul_sum]
      refine sum_le_sum fun t _ => (cs_card univ (fun i => a i t * f i s t)).trans ?_
      rw [card_univ, mul_assoc, mul_sum _ _ (K^2)]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
      rw [norm_mul, mul_pow]
      gcongr
      exact ha i t
    _ ≤ (Fintype.card α : ℝ) * K^2 * ∑ _i : α, M :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hf i) (by positivity)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

theorem reach (C : b.Coef ι) (D R j : ℕ) (rev : Bool) (g : b.Labels ι → ℤ → ℂ)
    (K M : ℝ) (hg : ∀ s t, ‖g s t‖ ≤ K)
    (hM : ∀ (θ : ℝ) (z : b.Labels ι), (∑ s, ∑ t ∈ Icc (-(R:ℤ)) R,
      ‖b.walk C D θ j rev (b.vac z) s t‖^2) ≤ M) :
    b.sq R (b.stroll C D j rev g) ≤ (((Fintype.card (b.Labels ι) : ℝ) * (2*j*D+1))^2 * K^2) * M := by
  let A := b.Labels ι × Mode (j*D)
  let a : A → ℤ → ℂ := fun m t => windowCoeff (j*D) (fun v => g m.1 (t+v)) m.2
  let f : A → b.Labels ι → ℤ → ℂ := fun m s t => b.walk C D (angle m.2) j rev (b.vac m.1) s t
  have heq : b.stroll C D j rev g = fun s t => ∑ m, a m t * f m s t := by
    funext s t
    simpa only [add_zero, Int.cast_zero, AddChar.map_zero_eq_one, one_mul] using
      b.stroll_expand C D (j*D) g t j rev s 0 (by simp)
  have hc : (Fintype.card A : ℝ) = (Fintype.card (b.Labels ι) : ℝ) * (2*j*D+1) := by
    simp [A, Mode, Fintype.card_prod, ZMod.card, mul_assoc]
  rw [heq, ← hc]
  exact b.sq_mix R f a K M (fun m t => window_bound _ (fun v => g m.1 (t+v)) m.2 K
    (fun v => hg _ _)) (fun m => hM (angle m.2) m.1)

end E821.Band
