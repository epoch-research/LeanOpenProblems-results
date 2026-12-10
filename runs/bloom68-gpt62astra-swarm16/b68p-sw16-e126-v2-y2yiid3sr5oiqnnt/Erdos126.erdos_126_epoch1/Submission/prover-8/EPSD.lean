import Submission.EVal
import Submission.ELevel

/-! The truncated signed valuation kernel is a sum of signed residue-class levels. -/

namespace E126

private theorem count_le_levels {n M : ℕ} (h : n ≤ M) :
    (∑ i ∈ Finset.Icc 1 M, if i ≤ n then (1:ℝ) else 0) = n := by
  rw [Finset.sum_boole]
  have : (Finset.Icc 1 M).filter (· ≤ n) = Finset.Icc 1 n := by
    ext
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  simp [this]

/-- For pairwise bounded reduced sum and difference valuations, the signed energy
on the off-diagonal can be negative by at most the diagonal cost of all levels. -/
theorem sum_W_ge (B : Finset ℕ) {p M : ℕ} (hp:p.Prime) (hB:∀ b∈B,0<b)
    (hM : ∀ a∈B, ∀ b∈B, a≠b → wp p a b ≤ M ∧ wm p a b ≤ M) :
    - (B.card:ℝ) * M * L p ≤ ∑ z ∈ B.offDiag, W p z.1 z.2 := by
  classical
  let f (i : ℕ) (z : ℕ × ℕ) : ℝ :=
    (if i ≤ wm p z.1 z.2 then 1 else 0) - (if i ≤ wp p z.1 z.2 then 1 else 0)
  have hi (i : ℕ) (hi : i ∈ Finset.Icc 1 M) :
      -(B.card:ℝ) ≤ ∑ z ∈ B.offDiag, f i z := by
    have hpos : 0 < i := (Finset.mem_Icc.mp hi).1
    let g (b : ℕ) : ℕ × ZMod (p^i) := (vp p b, unitPart p b)
    let t (u : ℕ × ZMod (p^i)) : ℕ × ZMod (p^i) := (u.1, -u.2)
    have ht : Function.Involutive t := fun u => by simp [t]
    apply (level_offdiag B g t ht).trans_eq
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hz
    simp only [f, g, t, Prod.mk.injEq, wp_iff hp (hB _ ha) (hB _ hb) hpos,
      wm_iff hp (hB _ ha) (hB _ hb) hab hpos]
  have htotal := Finset.sum_le_sum hi
  have heq (z) (hz : z ∈ B.offDiag) :
      (∑ i ∈ Finset.Icc 1 M, f i z) = (wm p z.1 z.2 : ℝ) - (wp p z.1 z.2 : ℝ) := by
    obtain ⟨ha,hb,hab⟩ := Finset.mem_offDiag.mp hz
    obtain ⟨hb1,hb2⟩ := hM _ ha _ hb hab
    simp only [f, Finset.sum_sub_distrib, count_le_levels hb1, count_le_levels hb2]
  rw [Finset.sum_comm, Finset.sum_congr rfl heq] at htotal
  have hn : 0 ≤ L p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  simpa [W, ← Finset.sum_mul, mul_comm (M:ℝ)] using mul_le_mul_of_nonneg_right htotal hn

end E126
