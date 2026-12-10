import Submission.Proof.ClassSmooth126

/-! # Discrete partial summation and a reciprocal first-derivative test

The inverse chord is differenced *before* taking its norm: the resulting price is
proportional to the change in the inverse step, not the length of the dyad.
-/
namespace Erdos970.Research.Short127
open Finset ClassSmooth126
noncomputable section

/-- Abel's inequality with explicit endpoint and first-difference bounds. -/
theorem abel {n : ℕ} (w f : ℕ → ℂ) {U V B : ℝ} (hV : 0≤V) (hB : 0≤B)
    (w0 : ‖w (n-1)‖ ≤ U) (dw : ∀ i < n-1, ‖w (i+1)-w i‖ ≤ V)
    (hf : ∀ j ≤ n, ‖∑ i ∈ range j, f i‖ ≤ B) :
    ‖∑ i ∈ range n, w i * f i‖ ≤ (U+n*V)*B := by
  have e := sum_range_by_parts w f n; simp only [smul_eq_mul] at e
  rw [e]; apply (norm_sub_le ..).trans
  have ht : ‖∑ i ∈ range (n-1), (w (i+1)-w i) * (∑ t ∈ range (i+1), f t)‖ ≤ n*(V*B) := calc
    _ ≤ ∑ _i ∈ range (n-1), V*B := norm_sum_le_of_le _ fun i hi => by
      rw [norm_mul]; exact mul_le_mul (dw i (mem_range.mp hi)) (hf _ (by have := mem_range.mp hi; omega)) (norm_nonneg _) hV
    _ ≤ _ := by simp only [sum_const,card_range,nsmul_eq_mul]; gcongr; exact Nat.sub_le ..
  rw [norm_mul,add_mul]; exact add_le_add (mul_le_mul w0 (hf n le_rfl) (norm_nonneg _) ((norm_nonneg _).trans w0)) (ht.trans_eq (by ring))

private theorem delta_prefix (z : ℕ → ℂ) (n : ℕ) : ∑ i ∈ range n, (z (i+1)-z i) = z n-z 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; abel

/-- The inverse geometric denominator is Lipschitz in the inverse real step on the
nonaliased half circle. The steps can have either sign. -/
theorem inverse_chord {t u : ℝ} (ht : t≠0) (hu : u≠0) (h : 2*|t|≤1) (h' : 2*|u|≤1) :
    ‖(wave t-1)⁻¹-(wave u-1)⁻¹‖ ≤ |t⁻¹-u⁻¹| := by
  have ct := chord t h; have cu := chord u h'
  have tp : 0<‖wave t-1‖ := (by positivity : 0<4*|t|).trans_le ct
  have up : 0<‖wave u-1‖ := (by positivity : 0<4*|u|).trans_le cu
  rw [show (wave t-1)⁻¹-(wave u-1)⁻¹ = (wave u-wave t)/((wave t-1)*(wave u-1)) by field_simp [(norm_pos_iff.mp tp),(norm_pos_iff.mp up)]; ring,
    norm_div,norm_mul,show t⁻¹-u⁻¹ = (u-t)/(t*u) by field_simp,abs_div,abs_mul,div_le_div_iff₀ (mul_pos tp up) (by positivity)]
  have w := wave_sub_le u t
  calc _ ≤ (2*Real.pi*|u-t|)*(|t| *|u|) := by gcongr
       _ ≤ |u-t| *((4*|t|)*(4*|u|)) := by have e := mul_le_mul_of_nonneg_right (show 2*Real.pi ≤ 16 by linarith [Real.pi_lt_four]) (mul_nonneg (abs_nonneg (u-t)) (mul_nonneg (abs_nonneg t) (abs_nonneg u))); linarith only [e]
       _ ≤ _ := by gcongr

/-- Every prefix of the integer dyad: cancellation `O(P²/|A|)` in `e(A/v)`.
`2|A|≤P²` is the explicit anti-alias hypothesis. -/
theorem reciprocal_prefix {P n : ℕ} (pp : 0<P) (hn : n≤P) {A : ℝ} (ha : A≠0)
    (half : 2*|A| ≤ (P:ℝ)^2) :
    ‖∑ i ∈ range n, wave (A/((P:ℝ)+i))‖ ≤ 24*(P:ℝ)^2/|A| := by
  let x := fun i : ℕ => (P:ℝ)+i
  let z := fun i : ℕ => wave (A/x i)
  let t := fun i : ℕ => -A/(x i*(x i+1))
  let b := fun i : ℕ => (wave (t i)-1)⁻¹
  have po : (1:ℝ)≤P := by exact_mod_cast pp
  have xp (i) : 0<x i := by dsimp [x]; positivity
  have xs (i) : x (i+1)=x i+1 := by simp [x,add_assoc]
  have xx (i) : 0<x i+1 := by linarith [xp i]
  have tn (i) : t i ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) (by positivity)
  have th (i) : 2*|t i| ≤ 1 := by
    dsimp [t]; rw [abs_div,abs_neg,abs_of_pos (mul_pos (xp i) (by positivity)),mul_div_assoc',div_le_one (by positivity)]
    apply half.trans; dsimp [x]; rw [sq]; gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
  have zn (i) : wave (t i)-1 ≠ 0 := norm_pos_iff.mp ((mul_pos (by norm_num) (abs_pos.mpr (tn i)) : 0<4*|t i|).trans_le (chord _ (th i)))
  have ze (i) : b i*(z (i+1)-z i)=z i := by
    have eqn : A/x (i+1) = t i + A/x i := by rw [xs]; dsimp [t]; field_simp [(xp i).ne',(xx i).ne']; ring
    dsimp only [z,b]; rw [eqn,wave_add,← sub_one_mul,inv_mul_cancel_left₀ (zn i)]
  have xb {i : ℕ} (hi : i≤P) : x i≤2*P := by dsimp [x]; linarith [(Nat.cast_le.mpr hi : (i:ℝ)≤P)]
  have invt (i) : (t i)⁻¹ = -(x i*(x i+1))/A := by dsimp [t]; field_simp
  have b0 {i : ℕ} (hi : i≤P) : ‖b i‖ ≤ 6*(P:ℝ)^2/|A| := calc
    _ ≤ |(t i)⁻¹| := by
      rw [abs_inv,norm_inv]; apply inv_anti₀ (abs_pos.mpr (tn _)); linarith [chord (t i) (th i),abs_nonneg (t i)]
    _ ≤ _ := by rw [invt,abs_div,abs_neg,abs_of_pos (mul_pos (xp _) (by positivity))]; apply div_le_div_of_nonneg_right _ (abs_nonneg A); nlinarith [mul_le_mul (xb hi) (show x i+1 ≤ 3*P by linarith [xb hi]) (xx i).le (by positivity : (0:ℝ)≤2*P)]
  have db {i : ℕ} (hi : i≤P) : ‖b (i+1)-b i‖ ≤ 6*P/|A| := calc
    _ ≤ |(t (i+1))⁻¹-(t i)⁻¹| := inverse_chord (tn _) (tn _) (th _) (th _)
    _ = (2*x i+2)/|A| := by rw [invt,invt,xs,← sub_div,show -((x i+1)*(x i+1+1))- -(x i*(x i+1))= -(2*x i+2) by ring,abs_div,abs_neg,abs_of_pos (by positivity)]
    _ ≤ _ := by gcongr; linarith [xb hi]
  have sum := abel (n:=n) b (fun i => z (i+1)-z i) (by positivity : 0≤6*(P:ℝ)/|A|) (by norm_num : (0:ℝ)≤2)
    (b0 (by omega)) (fun i hi => db (by omega)) (fun j _ => by rw [delta_prefix]; exact (norm_sub_le ..).trans_eq (by simp [z]; norm_num))
  simp_rw [ze] at sum
  apply sum.trans; calc _ ≤ (6*(P:ℝ)^2/|A|+P*(6*P/|A|))*2 := by gcongr
                        _ = _ := by ring

end
end Erdos970.Research.Short127
