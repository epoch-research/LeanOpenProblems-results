import Submission.PortLaw
import Submission.PortDet
import Submission.PortRoot

/-!
# Iteration of the port construction

The determinant can be made arbitrarily close to one at *every* finite stage.
First choose the length of the outer cycle, then spend just enough of the
determinant budget on the device used inside each block.  The column sum, in
contrast, increases by one half each time.
-/

namespace Erdos1.Port

open scoped BigOperators Matrix Topology
open Filter

section Reindex

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {R : Matrix ι ι ℚ} (e : ι ≃ κ)

private theorem reindex_output (z : κ → ℤ) (i : ι) :
    (R.reindex e e *ᵥ fun j => (z j : ℚ)) (e i) =
      (R *ᵥ fun a => (z (e a) : ℚ)) i := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

private theorem reindex_admissible (h : Admissible R) : Admissible (R.reindex e e) := by
  intro z hz
  have hzero := h (fun a => z (e a)) (fun a => by
    rw [← reindex_output e]
    exact hz _)
  funext j
  simpa using congrFun hzero (e.symm j)

private theorem reindex_hasPort {p : ι} (h : HasPort R p) : HasPort (R.reindex e e) (e p) := by
  intro z hsz hother
  rw [reindex_output e, ← e.sum_comp (fun i => (z i : ℚ))]
  refine h _ (by rwa [e.sum_comp]) (fun i hi => ?_)
  rw [← reindex_output e]
  exact hother _ (fun he => hi (e.injective he))

private theorem reindex_colSum {s : ℚ} (h : ColSum R s) : ColSum (R.reindex e e) s := by
  intro j
  change (∑ i, R (e.symm i) (e.symm j)) = s
  rw [e.symm.sum_comp (fun a => R a (e.symm j))]
  exact h _

end Reindex

private theorem det_budget {a U : ℚ} (h : a < U) (g : ℕ) :
    ∃ W : ℚ, 1 < W ∧ W ^ g * a < U := by
  have ht : Tendsto (fun x : ℚ => x ^ g * a) (𝓝[>] 1) (𝓝 a) := by
    simpa only [one_pow, one_mul] using
      (((continuousAt_pow (1 : ℚ) g).tendsto.mul_const a).mono_left nhdsWithin_le_nhds)
  have hpos : ∀ᶠ x in 𝓝[>] (1 : ℚ), 1 < x := self_mem_nhdsWithin
  exact (hpos.and (ht.eventually_lt_const h)).exists

/-- A device of depth `k` with column sum `1 + k/2` and determinant below any
prescribed `U > 1`. -/
theorem exists_device (k : ℕ) (U : ℚ) (hU : 1 < U) :
    ∃ (d : ℕ) (_ : 2 ≤ d) (R : Matrix (Fin d) (Fin d) ℚ) (p : Fin d),
      HasPort R p ∧ Admissible R ∧ ColSum R (1 + (k : ℚ)/2) ∧ 0 < R.det ∧ R.det < U := by
  induction k generalizing U with
  | zero =>
    refine ⟨2, le_rfl, 1, 0, ?_, ?_, ?_, by simp, by simpa using hU⟩
    · intro z _ h
      have h1 := h 1 (by decide)
      rw [Matrix.one_mulVec] at h1 ⊢
      have hz : z 1 < 1 := by exact_mod_cast h1
      have hz' : (z 1 : ℚ) ≤ 0 := by exact_mod_cast (show z 1 ≤ 0 by omega)
      simpa [Fin.sum_univ_two] using hz'
    · intro z h
      funext i
      have h' := abs_lt.mp (h i)
      simp only [Matrix.one_mulVec] at h'
      have h₁ : -1 < z i := by exact_mod_cast h'.1
      have h₂ : z i < 1 := by exact_mod_cast h'.2
      exact (show z i = 0 by omega)
    · intro j
      simp [Matrix.one_apply]
  | succ k ih =>
    let s : ℚ := 1 + (k : ℚ) / 2
    let c : ℚ := 1/2
    have hc : 0 < c := by norm_num [c]
    have hc' : c ≤ 1 := by norm_num [c]
    have hs : 0 < s := by dsimp [s]; positivity
    have hcs : c/s < 1 := (div_lt_one hs).mpr (by dsimp [s,c]; linarith [Nat.cast_nonneg (α := ℚ) k])
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hU) hcs
    let g := 2 * n + 1
    have hodd : Odd g := ⟨n, rfl⟩
    have hg : 0 < g := hodd.pos
    let _ : NeZero g := ⟨hg.ne'⟩
    have hfact : 1 + (c/s)^g < U := by
      have hpow := pow_le_pow_of_le_one (div_nonneg hc.le hs.le) hcs.le (show n ≤ g by dsimp [g]; omega)
      linarith
    obtain ⟨W, hW, hbudget⟩ := det_budget hfact g
    obtain ⟨d, hd, R, p, hP, hA, hcol, hpos, hlt⟩ := ih W hW
    change ColSum R s at hcol
    let Y := portMatrix (g := g) R p c
    let e : Fin g × Fin d ≃ Fin (g*d) := finProdFinEquiv
    have hdet : Y.det = R.det ^ g * (1+(c/s)^g) := port_det hpos.ne' hcol hs.ne' hodd
    have hfacpos : 0 < 1 + (c/s)^g := by positivity
    have hY : 0 < Y.det := by rw [hdet]; positivity
    have hYU : Y.det < U := by
      rw [hdet]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hlt.le _) hfacpos.le).trans_lt hbudget
    refine ⟨g*d, by nlinarith, Y.reindex e e, e (0,p), ?_, ?_, ?_, ?_, ?_⟩
    · exact reindex_hasPort e (port_hasPort hP hc hc')
    · exact reindex_admissible e (port_admissible hP hA hc hc' hodd)
    · have hsc : 1 + ((k+1 : ℕ) : ℚ)/2 = s + c := by push_cast; dsimp [s,c]; ring
      rw [hsc]
      exact reindex_colSum e (port_colSum hcol)
    · rwa [Matrix.det_reindex_self]
    · rwa [Matrix.det_reindex_self]

/-- There are cube-admissible codimension-one rational lattices with all signed
maximal minors equal up to sign and arbitrarily small in absolute value. -/
theorem exists_small_rect (u : ℚ) (hu : 0 < u) :
    ∃ (d : ℕ) (_ : 0 < d) (B : Matrix (Fin (d+1)) (Fin d) ℚ) (b : ℚ),
      RectAdmissible B ∧ 0 < b ∧ b < u ∧
        (∀ i : Fin (d+1), |(B.submatrix i.succAbove id).det| = b) ∧
        (∀ j, (∑ i, B i j) = 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / u)
  have hk' : (4 : ℚ) < (k : ℚ) * u := (div_lt_iff₀ hu).mp hk
  obtain ⟨d, hd, R, p, _, hA, hcol, hpos, hlt⟩ := exists_device k 2 (by norm_num)
  cases d with
  | zero => omega
  | succ d =>
    let s : ℚ := 1 + (k : ℚ) / 2
    have hs : 0 < s := by dsimp [s]; positivity
    refine ⟨d, by omega, rootMatrix R, R.det/s, rootMatrix_admissible hA, div_pos hpos hs, ?_,
      rootMatrix_minor_abs hcol hs hpos, ?_⟩
    · apply (div_lt_iff₀ hs).mpr
      dsimp [s]
      nlinarith
    · intro j
      simp only [rootMatrix_apply, Finset.sum_sub_distrib, hcol, sub_self]

end Erdos1.Port
