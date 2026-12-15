import Submission.Batch
import Submission.Survey

/-! Restricting the dyadic Type II estimate to the hyperbolic strip `zone`. -/
namespace E821.Frame
open Finset Real
variable {a : Frame} {N M : ℕ} {D : Finset ℕ}

private lemma small_coord {α : ℕ → ℝ} (ha : a.Small N α) {f : ℕ → ℂ}
    (hf : ∀ n ∈ a.pool N, ‖f n‖ ≤ 1) {p : ℂ → ℝ} (hp : ∀ z, |p z| ≤ ‖z‖) :
    a.Small N (fun n => p (f n) * α n) := by
  intro n hn
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((hp _).trans (hf n hn))).trans (ha n hn)

/-- Each of the four coordinate products is a real Type II sum. -/
private lemma batch_bil (hD : a.Arrange D) (s : a.Tile N M)
    (α β : ℕ → ℝ) (ha : a.Small N α) (hb : a.Small M β) :
    Bil (a.pool N) (a.pool M) (fun n m => ↑(α n * β m * a.delta D (n*m)))
      ((2:ℝ)^2 * ((a.X:ℝ) / a.K^245)) := by
  intro f g hf hg
  have h (p q : ℂ → ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) (hq : ∀ z, |q z| ≤ ‖z‖) :
      |∑ n ∈ a.pool N, ∑ m ∈ a.pool M,
        p (f n) * q (g m) * (α n * β m * a.delta D (n*m))| ≤ (a.X:ℝ) / a.K^245 := by
    refine le_trans ?_ (dyadicII hD s _ _ (small_coord ha hf hp) (small_coord hb hg hq))
    unfold batch
    refine le_of_eq (congrArg abs (sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_))
    ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add,
    sub_mul, add_mul, sum_sub_distrib, sum_add_distrib]
  have hr := Complex.abs_re_le_norm
  have hi := Complex.abs_im_le_norm
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  refine (add_le_add (add_le_add (h _ _ hr hr) (h _ _ hi hi))
    (add_le_add (h _ _ hr hi) (h _ _ hi hr))).trans_eq ?_
  ring

private lemma pool_rank (s : a.Tile N M) (n : ℕ) (hn : n ∈ a.pool N) : n < 2^a.K := by
  have hN : N ≤ a.X := (Nat.le_mul_of_pos_right _ (dyads_pos s.m)).trans s.hi
  calc
    n < 2*N := (mem_Ico.mp (a.pool_dy _ hn)).2
    _ ≤ 2*a.X := Nat.mul_le_mul_left _ hN
    _ < a.X^2 := by
      rw [sq]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) a.xbig) a.xpos
    _ ≤ a.X^8 := Nat.pow_le_pow_right a.xpos (by decide)
    _ ≤ _ := a.logSize

/-- Dyadic Type II with the two product cutoffs imposed by integer ranks. -/
theorem hyper (hD : a.Arrange D) (s : a.Tile N M) (α β : ℕ → ℝ)
    (ha : a.Small N α) (hb : a.Small M β) :
    |∑ n ∈ a.pool N, ∑ m ∈ a.pool M,
      if n*m ∈ a.zone then α n * β m * a.delta D (n*m) else 0| ≤ (a.X:ℝ) / a.K^230 := by
  have hq {x : ℕ} (hx : x ≤ a.X) (d : ℕ) : (x-1)/d < 2^a.K :=
    ((Nat.div_le_self ..).trans ((Nat.sub_le ..).trans hx)).trans_lt a.xk
  have hu := (batch_bil hD s α β ha hb).cut a.K a.kbig id (fun m => (a.X-1)/m)
    (pool_rank s) (fun m _ => hq le_rfl m)
  have h := hu.cut_lt a.K a.kbig (fun n => (a.X/16-1)/n) id
    (fun n _ => hq (Nat.div_le_self ..) n) (pool_rank s.swap)
    (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  simp only [one_mul, id_eq, ← ite_and] at h
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine Eq.trans_le (congrArg (‖·‖) ?_) (h.trans ?_)
  · simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
    refine sum_congr rfl fun n hn => sum_congr rfl fun m hm => ?_
    have he : n*m ∈ a.zone ↔ (a.X/16-1)/n < m ∧ n ≤ (a.X-1)/m := by
      rw [zone, mem_Ico, Nat.div_lt_iff_lt_mul (a.pool_rough hn).1,
        Nat.le_div_iff_mul_le (a.pool_rough hm).1, Nat.mul_comm m n]
      have := a.xbig
      omega
    simp only [he]
  · have hk := a.kr
    have hx := a.xpos
    grow [a.k2]

end E821.Frame
