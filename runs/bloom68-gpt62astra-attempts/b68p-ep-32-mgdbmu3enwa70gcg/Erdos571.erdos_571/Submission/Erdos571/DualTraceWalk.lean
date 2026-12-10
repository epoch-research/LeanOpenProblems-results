import Submission.Erdos571.DualInputs

/-! Walk square sums and propagation of the small last trace ratio. -/
namespace E571Work.Dual
open Matrix Finset
noncomputable section
open scoped Classical
variable {V M : Type} [Fintype V] (H : Host V M)

lemma adjM_isSymm : (adjM H).IsSymm := H.G.isSymm_adjMatrix

lemma adjM_sum_sq (j : ℕ) : (∑ x, ∑ y, (((adjM H)^j) x y)^2) = W H j := by
  rw [W, two_mul, pow_add, Matrix.trace]
  apply sum_congr rfl; intro x _
  simp only [Matrix.diag_apply, Matrix.mul_apply, sq]
  apply sum_congr rfl; intro y _
  rw [((adjM_isSymm H).pow j).apply x y]

/-- The walk square sum, including length zero and the empty graph. -/
theorem μ_sum_sq (hf : WalkFormula H) (j : ℕ) :
    (∑ x, ∑ y, μ H j x y ^ 2) = W H j := by
  simp_rw [hf j]; exact adjM_sum_sq H j

@[simp] lemma W_zero : W H 0 = nV V := by simp [W, nV]

/-- Ordinary (unnormalized) adjacency as a symmetric walk kernel. -/
def adjKernel (hd : ∀ x, 0 < H.G.degree x) : Theta.Kernel V where
  A := adjM H
  symm := adjM_isSymm H
  nonneg x y := by simp only [adjM, SimpleGraph.adjMatrix_apply]; split <;> norm_num
  loopless x := by simp [adjM]
  hasStep x := by
    obtain ⟨y,hy⟩ := (H.G.degree_pos_iff_exists_adj x).mp (hd x)
    exact ⟨y, by simp [adjM,hy]⟩

lemma adjKernel_W (hd : ∀ x, 0 < H.G.degree x) (j : ℕ) :
    (adjKernel H hd).W j = W H j := by
  simp only [Theta.Kernel.W, Theta.Kernel.ret, Theta.Kernel.P, adjKernel,
    W, two_mul, Matrix.trace, Matrix.diag_apply]

/-- A small last ratio controls every earlier even trace. No separate sign
assumptions on `R` or `D` are needed: the ratio forces `0 < R*D`. -/
theorem W_le_of_last_ratio [Nonempty V] (hd : ∀ x, 0 < H.G.degree x)
    {R D : ℝ} {k : ℕ} (hk : 0 < k) (h : W H k ≤ R * D * W H (k-1))
    {j : ℕ} (hj : j ≤ k) : W H j ≤ nV V * (R*D)^j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_sub_one] at h
  have hp (t : ℕ) : 0 < W H t := by rw [← adjKernel_W H hd]; exact (adjKernel H hd).W_pos t
  have hc (t : ℕ) : W H (t+1)^2 ≤ W H t * W H (t+2) := by
    simpa only [adjKernel_W] using (adjKernel H hd).W_logConvex t
  have hr := (div_le_iff₀ (hp a)).mpr h
  have hRD := (div_pos (hp (a+1)) (hp a)).le.trans hr
  have hm := Theta.ratio_mono hp hc
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep := (div_le_iff₀ (hp j)).mp ((hm (show j ≤ a by omega)).trans hr)
    calc W H (j+1) ≤ R*D*W H j := hstep
         _ ≤ R*D*(nV V * (R*D)^j) := mul_le_mul_of_nonneg_left (ih (by omega)) hRD
         _ = _ := by rw [pow_succ]; ring

end
end E571Work.Dual
