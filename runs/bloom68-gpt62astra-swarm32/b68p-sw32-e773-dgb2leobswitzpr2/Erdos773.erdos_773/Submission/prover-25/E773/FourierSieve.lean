import Submission.E773.TorsionKernel
import Submission.E773.GramSieve

/-! # Finite-grid large sieve for square-sum correlation extraction

Only the small common denominator scale is needed. Full periods cancel in each off-diagonal
Gram entry. This avoids any real spacing, trigonometric kernel estimates, or analytic asymptotics.
-/

namespace E773
noncomputable section
open scoped BigOperators ComplexConjugate

/-- Box-normalized integral-frequency Fourier coefficient. -/
def hat (N : ℕ) (F : CF) (x : T) : ℂ :=
  (∑ n ∈ box N, F n * e ((-n) • x)) / (N : ℂ)

open Classical in
/-- All circle points of positive order at most `R`. -/
def fareyGrid (R : ℕ) : Finset T := (Finset.Icc 1 R).biUnion torsionGrid

theorem mem_fareyGrid_iff {R : ℕ} {v : T} :
    v ∈ fareyGrid R ↔ ∃ q : ℕ, 0 < q ∧ q ≤ R ∧ v ∈ torsionGrid q := by
  simp [fareyGrid, Nat.lt_iff_add_one_le, and_assoc]

theorem card_fareyGrid_le (R : ℕ) : (fareyGrid R).card ≤ R^2 := by
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 R, (torsionGrid q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.Icc 1 R, R := Finset.sum_le_sum fun q hq =>
      (card_torsionGrid_le q).trans (Finset.mem_Icc.mp hq).2
    _ = R^2 := by simp [sq]

private theorem sieve_entry (s u v : T) (n : ℤ) :
    conj (e ((-n) • (s+u))) * e ((-n) • (s+v)) = e (n • (u-v)) := by
  rw [← TorsionKernel.e_neg, ← TorsionKernel.e_add, neg_zsmul, neg_neg,
    neg_zsmul, ← sub_eq_add_neg, ← zsmul_sub, add_sub_add_left_eq_sub]

theorem sum_hat_farey_sq_le (N R : ℕ) (hN : 0 < N) (hR : R^4 ≤ N) (F : CF) (s : T) :
    (∑ v ∈ fareyGrid R, ‖hat N F (s+v)‖^2) ≤
      4 * (∑ n ∈ box N, ‖F n‖^2)/(N:ℝ) := by
  let S := fareyGrid R
  let A (n : ℤ) (v : T) := e ((-n) • (s+v))
  have hker (u : T) (hu : u ∈ S) (v : T) (hv : v ∈ S) (hne : u ≠ v) :
      ‖∑ n ∈ box N, conj (A n u) * A n v‖ ≤ (R:ℝ)^2 := by
    obtain ⟨p,hp,hpR,hu⟩ := mem_fareyGrid_iff.mp hu
    obtain ⟨q,hq,hqR,hv⟩ := mem_fareyGrid_iff.mp hv
    simp only [A, sieve_entry]
    apply (norm_sum_box_e_sub_le N hp hq hu hv hne).trans
    exact_mod_cast (Nat.mul_le_mul hpR hqR).trans_eq (sq R).symm
  have hb := gramSieve (box N) S A (sq_nonneg (R:ℝ))
    (fun n _ v _ => (TorsionKernel.norm_e ((-n) • (s+v))).le) hker F
  have hpos : (0:ℝ) < N := by exact_mod_cast hN
  have hcard : ((box N).card:ℝ) ≤ 3 * (N:ℝ) := by
    have : (box N).card ≤ 3*N := by simp [box, Int.card_Icc]; omega
    exact_mod_cast this
  have hsize : ↑S.card * (R:ℝ)^2 ≤ (N:ℝ) := by
    exact_mod_cast (calc
      S.card * R^2 ≤ R^2 * R^2 := Nat.mul_le_mul_right _ (card_fareyGrid_le R)
      _ = R^4 := by ring
      _ ≤ N := hR)
  have hfac : ((box N).card:ℝ) + S.card * (R:ℝ)^2 ≤ 4*N := by linarith
  have hval := hb.trans (mul_le_mul_of_nonneg_right hfac (by positivity))
  dsimp only [hat]
  simp_rw [norm_div, Complex.norm_natCast, div_pow, ← Finset.sum_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hpos) hpos).2
  nlinarith [mul_le_mul_of_nonneg_right hval hpos.le]

end
end E773
