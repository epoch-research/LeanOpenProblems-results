import Submission.Compose
import Submission.Stage
import Submission.ExtractAnchor
import Submission.RowOfAnchor
import Submission.DyadicPack

/-!
# Iterating the odd-block substitution

The within-block split preserves the determinant, and each odd cyclic block
adds a factor tending to one. The sum of all output coordinates, meanwhile,
is multiplied by `3/2`. Thus the signed minor of the packing can shrink by a
fixed factor at every level. We realize the resulting small minors by a
separated integral row and expand into binary digits.
-/
namespace CyclicPack
namespace Stage
open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def enlarge (s : Stage I) (k : ℕ) : Stage (I × Fin (2*k+1)) where
  a := (s.a, Fin.last _)
  A := composeMat s.A k
  h := (3/2 : ℚ)*s.h
  hpos := mul_pos (by norm_num) s.hpos
  det_ne := by
    rw [composeMat_det]
    exact mul_ne_zero (by positivity) s.det_ne
  columnSum := composeMat_cols s.A k s.a s.h s.columnSum
  short := s.shortLift k _ (fun v i j => composeMat_act s.A k v i j)

lemma density_enlarge (s : Stage I) (k : ℕ) :
    (enlarge s k).density = s.density * ((1+(1/2:ℚ)^(2*k+1))^Fintype.card I / (3/2)) := by
  simp only [density, enlarge, composeMat_det, abs_mul]
  rw [abs_of_pos (by positivity : 0 < (1+(1/2:ℚ)^(2*k+1))^Fintype.card I)]
  ring
end Stage

private theorem approximatingStages (m : ℕ) :
    ∃ (I : Type) (f : Fintype I) (e : DecidableEq I) (s : @Stage I f e),
      @Stage.density I f e s ≤ (3/4:ℚ)^m := by
  induction m with
  | zero => exact ⟨Fin 1,inferInstance,inferInstance,Stage.base,by simp⟩
  | succ m ih =>
    obtain ⟨I,f,e,s,hs⟩ := ih
    letI : Fintype I := f
    letI : DecidableEq I := e
    obtain ⟨k,_,hk⟩ := exists_cycle_shrink (Fintype.card I)
    refine ⟨I × Fin (2*k+1),inferInstance,inferInstance,s.enlarge k,?_⟩
    rw [Stage.density_enlarge, pow_succ (3/4:ℚ) m]
    exact mul_le_mul hs hk (by positivity) (by positivity)

/-- Counterexamples to the uniform exponential lower bound. -/
theorem exist_counterexamples (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∃ A : Finset ℕ, N ≠ 0 ∧
      (A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective) ∧
      (N : ℝ) ≤ C * 2^A.card := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hC (by norm_num : (3/4:ℝ)<1)
  obtain ⟨I,f,e,s,hs⟩ := approximatingStages m
  letI : Fintype I := f
  letI : DecidableEq I := e
  obtain ⟨d,S,hdet,hcol,⟨L,hL⟩,hsep⟩ := extractAnchor s.a s.A s.h s.det_ne s.columnSum s.short
  have hh : ((|S.det|/s.h : ℚ) : ℝ)<C := by
    rw [hdet]
    change (s.density : ℝ) < C
    have hh' : (s.density : ℝ) ≤ ((((3/4:ℚ)^m):ℚ):ℝ) := Rat.cast_le.mpr hs
    push_cast at hh'
    exact hh'.trans_lt hm
  obtain ⟨l,hl,a,ha,hw⟩ := row_of_anchor S s.h s.hpos hcol L hL hsep C hh
  exact dyadicPack (Nat.succ_pos d) hl a (by simpa using ha) hw
end CyclicPack
