import Submission.TRData

/-! # A negative eigenvalue from a non-tiny deficit -/
noncomputable section
namespace E773.TR
open Filter

theorem neg_eigen [Scale] {A : Mat} {W : Weights} {c : ℝ} {f x : Fam}
    (ha : Kernel W c f A) (hx : Ltwo x) (hd : ¬ Tiny (Deficit W c x f)) :
    ∃ (g : Fam) (μ : ℕ → ℝ), Eigen A g μ := by
  rw [ha.diag hx.1] at hd
  have hdpos := tiny_zero.lt_pos hd (val_nonneg fun _ => le_max_right _ _)
  obtain ⟨_, _, he⟩ := ha
  -- Keep the Rayleigh bound when choosing normalized eigenvectors pointwise.
  have h : ∀ᶠ i in U, ∃ (g : Fn) (μ : ℝ), Supported (N i) g ∧
      Minimize.normSq (bs (N i)) (N i) g = 1 ∧ μ < 0 ∧
      max (-(pair (op A x) x i).re) 0 ≤ -μ * Minimize.normSq (bs (N i)) (N i) (x i) ∧
      ∀ j ∈ bs (N i), Minimize.applyKernel (bs (N i)) (N i) (A i) g j = (μ : ℂ) * g j := by
    filter_upwards [N_pos, he, vlt.mp hdpos] with i hn hA hi
    have hneg : (pair (op A x) x i).re < 0 :=
      neg_pos.mp ((lt_max_iff.mp hi).resolve_right (lt_irrefl _))
    have hne : pair (op A x) x i ≠ 0 := fun e => hneg.ne (congrArg Complex.re e)
    have hsq : 0 < Minimize.normSq (bs (N i)) (N i) (x i) :=
      pos_of_mul_pos_right ((pow_pos (norm_pos_iff.mpr hne) 2).trans_le
        (Minimize.norm_inn_sq_le (bs (N i)) (N i) (op A x i) (x i)))
        (Minimize.normSq_nat_nonneg _ _ _)
    obtain ⟨g, μ, hg, hμ, hle, hEig, hs⟩ := Minimize.exists_negative_eigenfunction
      (s := bs (N i)) (A := A i) (x := x i) (Nat.cast_pos.mpr hn)
      (fun j hj k hk => (hA.1 j hj k hk).2) hneg
    refine ⟨g, μ, hs, hg, hμ, ?_, hEig⟩
    rw [max_eq_left (neg_pos.mpr hneg).le, neg_mul]
    exact neg_le_neg ((le_div_iff₀ hsq).mp hle)
  obtain ⟨g, hg⟩ := ev_ex.mp h
  obtain ⟨μ, hμ⟩ := ev_ex.mp hg
  simp only [eventually_and] at hμ
  obtain ⟨hs, hu, hn, hle, hEig⟩ := hμ
  -- A tiny eigenvalue times the mild squared norm could only give a tiny deficit.
  exact ⟨g, μ, hs, veq.mpr hu, vlt.mpr hn,
    fun ht => hd ((ht.neg.mul hx.2).mono hdpos.le (vle.mpr hle)), hEig⟩

end E773.TR
