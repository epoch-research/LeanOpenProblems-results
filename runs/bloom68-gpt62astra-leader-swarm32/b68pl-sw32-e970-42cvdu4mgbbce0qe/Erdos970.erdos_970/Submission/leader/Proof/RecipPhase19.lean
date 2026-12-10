import FormalConjecturesUtil
import Submission.Proof.JointCapture13

/-! # Oscillation of a reciprocal phase on progressions

The logarithmic-height regime needs no second-derivative estimate. One
Taylor term and weighted telescoping suffice for every subinterval. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Complex Finset
open scoped ComplexConjugate
namespace Erdos970.RecipPhase19
noncomputable section

def E (t : ℝ) := Complex.exp ((t:ℂ)*I)

@[simp] lemma norm_E (t : ℝ) : ‖E t‖ = 1 := norm_exp_ofReal_mul_I _

lemma E_add (s t : ℝ) : E (s+t) = E s * E t := by
  simp only [E,ofReal_add,add_mul,exp_add]

lemma E_sub (s t : ℝ) : E (s-t) = E s * conj (E t) := by
  rw [sub_eq_add_neg,E_add]
  congr 1
  rw [E,E,← exp_conj]
  simp

/-- Telescope a slowly varying real weight against bounded complex
differences, without any logarithmic loss. -/
lemma telescope (F : ℕ → ℂ) (w : ℕ → ℝ) (hw : Monotone w) (h0 : 0 ≤ w 0)
    (hf : ∀ i, ‖F i‖≤1) (N : ℕ) :
    ‖∑ i ∈ range N, (w i:ℂ)*(F (i+1)-F i)‖ ≤ 2*w N := by
  have hpos (i) : 0 ≤ w i := h0.trans (hw (Nat.zero_le i))
  have h (i) : (w i:ℂ)*(F (i+1)-F i) = ((w (i+1):ℂ)*F (i+1) - (w i:ℂ)*F i) -
      (((w (i+1)-w i : ℝ):ℂ)*F (i+1)) := by push_cast; ring
  simp_rw [h, Finset.sum_sub_distrib]
  rw [show (∑ i ∈ range N, (w (i+1):ℂ)*F (i+1)) - (∑ i ∈ range N, (w i:ℂ)*F i) =
      (w N:ℂ)*F N - (w 0:ℂ)*F 0 by rw [← sum_sub_distrib]; exact sum_range_sub (fun i ↦ (w i:ℂ)*F i) _]
  calc
    _ ≤ ‖(w N:ℂ)*F N‖+‖(w 0:ℂ)*F 0‖ + ∑ i ∈ range N, ‖((w (i+1)-w i:ℝ):ℂ)*F (i+1)‖ :=
      (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) (norm_sum_le ..))
    _ ≤ w N + w 0 + ∑ i ∈ range N,(w (i+1)-w i) := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (hpos _),
        abs_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ _)))]
      apply add_le_add (add_le_add (mul_le_of_le_one_right (hpos _) (hf _)) (mul_le_of_le_one_right h0 (hf _)))
      apply sum_le_sum
      exact fun i _ ↦ mul_le_of_le_one_right (sub_nonneg.mpr (hw (Nat.le_succ _))) (hf _)
    _ = _ := by rw [sum_range_sub]; ring

/-- Explicit first-difference cancellation. `Z` can have either sign. If
`a+d*N ≍ a`, the bound is `O(a²/(|Z|d) + |Z|/a)`, uniformly in `N`. -/
lemma recip_sum {a d Z : ℝ} (ha : 0<a) (hd : 0<d) (hz : Z ≠ 0)
    (hsmall : |Z| *d ≤ a^2) (N : ℕ) :
    ‖∑ i ∈ range N, E (Z/(a+d*i))‖ ≤
      2*(a+d*N)*(a+d*(N+1))/(|Z| *d) + |Z|/a := by
  let X (i : ℕ) := a+d*i
  let F (i : ℕ) := E (Z/X i)
  let w (i : ℕ) := X i * X (i+1)
  have hx (i) : 0 < X i := by dsimp [X]; positivity
  have hx' (i) : X (i+1) = X i + d := by simp [X]; ring
  have hxm : Monotone X := by intro i j h; dsimp [X]; gcongr
  have hwa (i) : 0 < w i := mul_pos (hx i) (hx _)
  have hwm : Monotone w := fun i j h ↦ mul_le_mul (hxm h) (hxm (Nat.succ_le_succ h)) (hx _).le (hx _).le
  have hww (i) : a^2 ≤ w i := by
    have hx0 : X 0=a := by simp [X]
    rw [pow_two, ← hx0]
    exact mul_le_mul (hxm (Nat.zero_le i)) (hxm (Nat.zero_le _)) (hx _).le (hx _).le
  let D (i : ℕ) := Z/X (i+1)-Z/X i
  let G (i : ℕ) := |Z|/X i
  have hDelta (i) : w i*D i = -(Z*d) := by
    dsimp [w,D]
    field_simp [(hx i).ne', (hx (i+1)).ne']; rw [hx']; ring
  have hcoef (i) : (w i:ℂ)*(D i:ℂ) = -((Z:ℂ)*d) := by exact_mod_cast hDelta i
  have habsD (i) : |D i| = |Z| *d/w i := by
    have := congrArg abs (hDelta i)
    rw [abs_mul,abs_of_pos (hwa _),abs_neg,abs_mul,abs_of_pos hd] at this
    exact (eq_div_iff (hwa i).ne').2 (by linarith)
  have hlim (i) : |D i| ≤ 1 := by rw [habsD,div_le_one (hwa _)]; exact hsmall.trans (hww i)
  have sumD (i) : |D i| = G i-G (i+1) := by
    rw [habsD]; dsimp [G,w]
    field_simp [(hx _).ne']; rw [hx']; ring
  have hnorm (i) : ‖(D i:ℂ)*I‖ = |D i| := by simp
  have herr (i) : ‖(w i:ℂ)*(F (i+1)-F i) + ((Z:ℂ)*d)*I*F i‖ ≤ |Z| *d*|D i| := by
    have he : F (i+1) = F i * E (D i) := by dsimp [F,D]; rw [← E_add]; congr 1; ring
    have he' : (w i:ℂ)*(F (i+1)-F i) + ((Z:ℂ)*d)*I*F i =
        (w i:ℂ)*F i*(E (D i)-1-(D i:ℂ)*I) := by
      rw [he,show (Z:ℂ)*d = -((w i:ℂ)*(D i:ℂ)) by rw [hcoef,neg_neg]]; ring
    rw [he',norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hwa _).le,norm_E, mul_one]
    calc
      _ ≤ w i* |D i|^2 := mul_le_mul_of_nonneg_left (by
        simpa [hnorm,E] using norm_exp_sub_one_sub_id_le (x:=(D i:ℂ)*I) (by simpa [hnorm] using hlim i)) (hwa _).le
      _ = _ := by rw [pow_two,← mul_assoc,habsD]; field_simp [(hwa _).ne']
  have ht := telescope F w hwm (hwa _).le (fun i ↦ by simp [F]) N
  have hh : ‖∑ i ∈ range N, ((w i:ℂ)*(F (i+1)-F i) + ((Z:ℂ)*d)*I*F i)‖ ≤ |Z| *d*(G 0-G N) := by
    refine (norm_sum_le ..).trans ((sum_le_sum fun i _ ↦ herr i).trans_eq ?_)
    simp_rw [sumD,← mul_sum,Finset.sum_range_sub']
  rw [sum_add_distrib,← mul_sum] at hh
  have hf' := norm_sub_le ((∑ i ∈ range N,(w i:ℂ)*(F (i+1)-F i)) + ((Z:ℂ)*d)*I*∑ i ∈ range N, F i)
    (∑ i ∈ range N,(w i:ℂ)*(F (i+1)-F i))
  rw [add_sub_cancel_left, norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_of_nonneg hd.le, norm_I, mul_one] at hf'
  change ‖∑ i ∈ range N, F i‖ ≤ _
  have hgN : 0 ≤ G N := div_nonneg (abs_nonneg _) (hx _).le
  have hg0 : G 0 = |Z|/a := by simp [G,X]
  have hwN : w N = (a+d*N)*(a+d*(N+1)) := by simp [w,X]
  rw [hg0] at hh
  have hzd := mul_pos (abs_pos.mpr hz) hd
  rw [div_add' _ _ _ hzd.ne']
  apply (le_div_iff₀ hzd).2
  rw [hwN] at ht
  nlinarith [mul_nonneg hzd.le hgN]

/-- Schur--Cauchy estimate with the full pairwise row-correlation matrix.
`b` is arbitrary, so in particular it can carry the Möbius weights. -/
lemma bilinear_sq {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (v : ι → κ → ℂ) :
    ‖∑ n ∈ T, b n * ∑ m ∈ S, a m * v m n‖ ^ 2 ≤
      (∑ n ∈ T, ‖b n‖ ^ 2) * (∑ i ∈ S, ∑ j ∈ S, (‖a i‖*‖a j‖)*‖∑ n ∈ T, conj (v i n)*v j n‖) := by
  let f (n) := ∑ m ∈ S, a m*v m n
  have hex : ((∑ n ∈ T, ‖f n‖^2:ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (conj (a i)*a j)*(∑ n ∈ T,conj (v i n)*v j n) := by
    push_cast
    simp_rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    rw [show (∑ n ∈ T, conj (f n)*f n) =
      ∑ n ∈ T, ∑ i ∈ S, ∑ j ∈ S, ((conj (a i)*a j)*(conj (v i n)*v j n)) by
      simp only [f,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]; congr 1; ext n; rw [Finset.sum_comm];
      congr 1; ext i; congr 1; ext j; ring]
    rw [Finset.sum_comm]
    congr 1
    ext i
    rw [Finset.sum_comm]
    simp only [mul_sum]
  have he := congrArg norm hex
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)] at he
  have hT : ‖∑ n ∈ T,b n*f n‖ ≤ ∑ n ∈ T, ‖b n‖*‖f n‖ := by simpa only [norm_mul] using norm_sum_le T (fun n ↦ b n*f n)
  calc
    _ ≤ (∑ n ∈ T, ‖b n‖*‖f n‖)^2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hT
    _ ≤ _ := T.sum_mul_sq_le_sq_mul_sq _ _
    _ ≤ _ := by
      gcongr
      rw [he]
      apply (norm_sum_le ..).trans (sum_le_sum ?_)
      intro i _
      simpa only [norm_mul,norm_conj] using norm_sum_le S (fun j ↦ (conj (a i)*a j)*(∑ n ∈ T,conj (v i n)*v j n))

/-- With phases `E(u_m/(a+d n))`, any near pairs may be priced trivially.
Larger reciprocal differences can instead be priced by the one-dimensional
estimate; no derivative tests on the row weights are required. -/
lemma bilinear_recip {ι : Type*} (S : Finset ι) (u : ι → ℝ) (A : ι → ℂ) (B : ℕ → ℂ)
    {a d : ℝ} (ha : 0<a) (hd : 0<d) (N : ℕ) {cost : ι → ι → ℝ}
    (hc : ∀ i ∈ S, ∀ j ∈ S, (N:ℝ) ≤ cost i j ∨
      (u j-u i ≠ 0 ∧ |u j-u i| *d ≤ a^2 ∧
        2*(a+d*N)*(a+d*(N+1))/(|u j-u i| *d) + |u j-u i|/a ≤ cost i j)) :
    ‖∑ n ∈ range N, B n*∑ m ∈ S, A m*E (u m/(a+d*n))‖ ^ 2 ≤
      (∑ n ∈ range N, ‖B n‖^2) * (∑ i ∈ S, ∑ j ∈ S, (‖A i‖*‖A j‖)*cost i j) := by
  refine (bilinear_sq S (range N) A B (fun i n ↦ E (u i/(a+d*n)))).trans ?_
  gcongr with i hi j hj
  simp_rw [mul_comm (conj _),← E_sub,← sub_div]
  rcases hc i hi j hj with h | ⟨h0,h1,h2⟩
  · refine (norm_sum_le ..).trans ?_
    simpa using h
  · exact (recip_sum ha hd h0 h1 N).trans h2

end
end Erdos970.RecipPhase19
