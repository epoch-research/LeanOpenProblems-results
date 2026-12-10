import Submission.Book17.Twins
/-! # Quantitative extraction of Hamming balls of the predicted fiber size -/
noncomputable section
open Finset
open scoped BigOperators
namespace Erdos713.BookStability
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Sum of absolute wing deviations in one row. -/
def rowDev (s : V → Finset V) (w : V → V → ℝ) (i : V) := ∑ x ∈ s i, |w i x-1|

theorem row_error (s p : V → Finset V) (hs : IsSymmRow s) (b : ℝ) (hb : 0 < b) (i : V) :
    |partM s p i - b*drow s i| ≤ b * rowDev s (wingW s p b) i := by
  rw [partM_wing s p hs b hb, ← mul_sub, abs_mul, abs_of_pos hb]
  apply mul_le_mul_of_nonneg_left _ hb.le
  have hr := abs_sum_le_sum_abs (fun x => wingW s p b i x - 1) (s i)
  simpa [sum_sub_distrib, drow, rowDev] using hr

private theorem squareExpansion (s : V → Finset V) (D : ℝ) :
    (∑ i, (drow s i-D)^2) = (∑ i, (drow s i)^2) - (2*D)*(mass s) + (Fintype.card V : ℝ)*D^2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_const, nsmul_eq_mul]
  simp_rw [show ∀ i, 2*drow s i*D = (2*D)*drow s i by intro; ring, ← mul_sum]
  rfl

/-- Normalize the error scale by `t`. Typical degree and wing-square concentration, together
with few wedges failing the partner inclusion, force near saturation of the `c*(d-c)` bound.
The estimate does not require a maximum-degree hypothesis. -/
theorem row_bounds (s p : V → Finset V) (hs : IsSymmRow s) (b D t : ℝ)
    (hb : 0 < b) (hD : 0 < D) (hDD : D^2 = b*(Fintype.card V : ℝ)) (ht : 0 < t) (ht' : t ≤ 1/10)
    (hlo : (1-t)*(Fintype.card V : ℝ)*D ≤ mass s) (hhi : mass s ≤ (1+t)*(Fintype.card V : ℝ)*D)
    (hdeg : (∑ i, (drow s i - D)^2) ≤ t^2*(Fintype.card V : ℝ)*D^2)
    (hedge : total s (fun i x => (wingW s p b i x-1)^2) ≤ t^2*(Fintype.card V : ℝ)*D)
    (hwedge : total s (fun i x => drow s i * (wingW s p b i x-1)^2) ≤ t^2*(Fintype.card V : ℝ)*D^2)
    (hbad : total s (badW s p) ≤ t*(Fintype.card V : ℝ)*D^2) :
    (∑ i, rowDev s (wingW s p b) i) ≤ 2*t*(Fintype.card V : ℝ)*D ∧
    (∑ i, partDef s p i) ≤ 13*t*b*(Fintype.card V : ℝ)*D^2 := by
  classical
  let n : ℝ := Fintype.card V
  let w := wingW s p b
  change D^2 = b*n at hDD
  change mass s ≤ (1+t)*n*D at hhi
  change (1-t)*n*D ≤ mass s at hlo
  change (∑ i, (drow s i-D)^2) ≤ t^2*n*D^2 at hdeg
  change total s (fun i x => (w i x-1)^2) ≤ t^2*n*D at hedge
  change total s (fun i x => drow s i*(w i x-1)^2) ≤ t^2*n*D^2 at hwedge
  change total s (badW s p) ≤ t*n*D^2 at hbad
  have hn : 0 < n := by by_contra! hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le hc, sq_pos_of_pos hD]
  have ht1 : t ≤ 1 := by linarith
  have hD2 := sq_pos_of_pos hD
  have hsmall : t^2*n*D^2 ≤ t*n*D^2 := by gcongr; nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hsqup : ∑ i, (drow s i)^2 ≤ (1+3*t)*n*D^2 := by
    rw [squareExpansion s D] at hdeg
    nlinarith [mul_le_mul_of_nonneg_left hhi (show 0 ≤ 2*D by positivity)]
  have hsqlo : (1-2*t)*n*D^2 ≤ ∑ i, (drow s i)^2 := by
    have hh := sum_nonneg (s:=univ) (f:=fun i => (drow s i-D)^2) fun i _ => sq_nonneg _
    rw [squareExpansion s D] at hh
    nlinarith [mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2*D by positivity)]
  have hwingL1 : total s (fun i x => |w i x-1|) ≤ 2*t*n*D := by
    have h := total_mono (s:=s) (f:=fun i x => (2*t)*|w i x-1|) (g:=fun i x => (w i x-1)^2+t^2)
        (fun i x _ => by nlinarith [sq_abs (w i x-1), sq_nonneg (|w i x-1|-t)])
    simp only [total_smul, total_add, total_const] at h
    apply le_of_mul_le_mul_left (a:=2*t) _ (by positivity)
    have hm : mass s ≤ 2*n*D := hhi.trans <| by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg t), mul_nonneg (mul_nonneg (sq_nonneg t) hn.le) hD.le]
  have heq : total s (fun i _x => drow s i) = ∑ i, (drow s i)^2 := by simp [drow,total,sq]
  have hwingWL1 : total s (fun i x => drow s i * |w i x-1|) ≤ 3*t*n*D^2 := by
    have h := total_mono (s:=s) (f:=fun i x => (2*t)*(drow s i * |w i x-1|))
        (g:=fun i x => drow s i*(w i x-1)^2 + t^2 * drow s i) (fun i x _ => by
        have hh : (2*t)*|w i x-1| ≤ (w i x-1)^2+t^2 := by nlinarith [sq_abs (w i x-1), sq_nonneg (|w i x-1|-t)]
        nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ drow s i by dsimp [drow]; positivity)])
    rw [total_smul, total_add, total_smul, heq] at h
    have hmx : ∑ i, (drow s i)^2 ≤ 4*n*D^2 := hsqup.trans <| by gcongr; linarith
    apply le_of_mul_le_mul_left (a:=2*t) _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hmx (sq_nonneg t), mul_nonneg (mul_nonneg (sq_nonneg t) hn.le) hD2.le]
  have hpartsq : (1-6*t)*b*n*D^2 ≤ partSq s p := by
    have hL : (1-3*t)*n*D^2 ≤ (∑ i, (drow s i)^2) - total s (badW s p) := by linarith
    have hh := good_mass_energy s p hs
    change _ ≤ n^2 * partSq s p at hh
    apply le_of_mul_le_mul_left (a:=n^2) _ (by positivity)
    apply le_trans _ hh
    apply le_trans _ ((sq_le_sq₀ (mul_nonneg (mul_nonneg (show 0 ≤ 1-3*t by linarith) hn.le) hD2.le) (by linarith [mul_nonneg (mul_nonneg (show 0 ≤ 1-3*t by linarith) hn.le) hD2.le])).mpr hL)
    calc n^2 * ((1-6*t)*b*n*D^2) = (1-6*t)*(n*D^2)^2 := by rw [hDD]; ring
         _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (3*t)) (sq_nonneg (n*D^2))]
  have hfinal (i) : drow s i * partM s p i ≤ b*(drow s i)^2 + b*(drow s i*rowDev s w i) := by
    have he := (abs_le.mp (row_error s p hs b hb i)).2
    change _ ≤ b*rowDev s w i at he
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ drow s i by dsimp [drow]; positivity)]
  have hce := sum_le_sum (s:=univ) (fun i _ => hfinal i)
  simp only [sum_add_distrib, ← mul_sum] at hce
  have hW2 : ∑ i, drow s i * rowDev s w i ≤ 3*t*n*D^2 := by simpa only [total,rowDev,←mul_sum] using hwingWL1
  have hdefeq : (∑ i, partDef s p i) = (∑ i, drow s i*partM s p i) - partSq s p := by
    simp only [partDef, partM, partSq, total, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro z _
    ring
  refine ⟨hwingL1, ?_⟩
  rw [hdefeq]
  nlinarith [mul_le_mul_of_nonneg_left hsqup hb.le, mul_le_mul_of_nonneg_left hW2 hb.le,
      mul_nonneg (mul_nonneg (mul_nonneg ht.le hb.le) hn.le) hD2.le]

end Erdos713.BookStability
