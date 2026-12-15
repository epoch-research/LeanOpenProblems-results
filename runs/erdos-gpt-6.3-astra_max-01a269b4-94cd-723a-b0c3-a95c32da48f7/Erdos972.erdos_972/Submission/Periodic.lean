import Submission.LogSlope

/-! An elementary Fejér kernel on the logarithmic circle. -/
noncomputable section
namespace Erdos972.Spectral.Circle
open Finset Real
variable {m n k : ℕ} {x y h : ℝ}

def hat (n k : ℕ) := (↑(n-k:ℕ):ℝ)

def kernel (n : ℕ) (x : ℝ) := n + ∑ k ∈ Icc 1 n, 2*hat n k * cos (k*x)

private lemma step (n : ℕ) (x : ℝ) :
    (1-cos x)*(1+∑ k ∈ Icc 1 n, 2*cos (k*x)) = cos (n*x)-cos ((n+1)*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1), ← add_assoc,mul_add,ih,Nat.cast_succ]
    let y := (n+1:ℝ)*x
    rw [show (n:ℝ)*x=y-x by unfold y; ring,show ((n:ℝ)+1+1)*x=y+x by unfold y; ring,
      cos_add,cos_sub]
    unfold y; ring

lemma identity (n : ℕ) (x : ℝ) : (1-cos x)*kernel n x = 1 - cos (n*x) := by
  induction n with
  | zero => simp [kernel]
  | succ n ih =>
    have he : kernel (n+1) x = kernel n x + (1+∑ k ∈ Icc 1 n, 2*cos (k*x)) := by
      unfold kernel
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.cast_succ,
        show hat (n+1) (n+1) = 0 by simp [hat],mul_zero,zero_mul,add_zero,
        add_add_add_comm (n:ℝ) (∑ k ∈ Icc 1 n, 2*hat n k*cos (k*x)), ← sum_add_distrib]
      refine congrArg (_ + ·) (sum_congr rfl fun k hk => ?_)
      have hh : hat (n+1) k = hat n k + 1 := by
        rw [hat,hat,show n+1-k=n-k+1 by have := mem_Icc.mp hk; omega]
        simp
      rw [hh]; ring
    rw [he,mul_add,ih,step,Nat.cast_succ]; ring

lemma nonneg (n : ℕ) (x : ℝ) : 0 ≤ kernel n x := by
  obtain h|h := (cos_le_one x).eq_or_lt
  · have hs : sin x = 0 := by nlinarith only [sin_sq_add_cos_sq x,congrArg (·^2) h]
    have he (k : ℕ) : cos (k*x) = 1 := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,cos_add,h,hs,ih];ring
    exact add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun k _ => by rw [he];unfold hat;positivity)
  exact nonneg_of_mul_nonneg_right ((identity n x).symm ▸ sub_nonneg.mpr (cos_le_one _))
    (sub_pos.mpr h)

private lemma shift (x y : ℝ) : 1 - cos (x+y) ≤ 2*(1-cos x)+2*(1-cos y) := by
  rw [cos_add]
  nlinarith only [sq_nonneg (sin x-sin y),sq_nonneg (cos x+cos y-2),
    sin_sq_add_cos_sq x,sin_sq_add_cos_sq y]

private lemma order (hh : 0 < h) (hx : h ≤ |x|) (hu : |x| ≤ 2*π-h) : cos x ≤ cos h := by
  rw [← cos_abs]
  obtain hl|hl := le_total |x| π
  · exact cos_le_cos_of_nonneg_of_le_pi hh.le hl hx
  have h' := cos_le_cos_of_nonneg_of_le_pi hh.le
    (show 2*π-|x| ≤ π by linarith) (by linarith : h ≤ 2*π-|x|)
  rwa [← neg_sub,cos_neg,cos_sub_two_pi] at h'

lemma localize (hh : 0 < h) (hm : m * h = π) (hx : h ≤ |x|) (hu : |x| ≤ 2*π-h) (n : ℕ) :
    kernel n x ≤ kernel m x + 4*kernel m (x+h) := by
  have h₁ := order hh hx hu
  have h₂ := cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ) ≤ 0)
    (show h ≤ π by linarith) hh
  rw [cos_zero] at h₂
  have h₃ := mul_le_mul_of_nonneg_right (show 1-cos (x+h) ≤ 4*(1-cos x) by
    linarith [shift x h]) (nonneg m (x+h))
  rw [identity,mul_add (m:ℝ),hm,cos_add_pi] at h₃
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (h₁.trans_lt h₂))
  rw [mul_add,identity,identity]
  linarith only [h₃,neg_one_le_cos (n*x)]

variable {b X M N : ℕ} {ω γ : ℝ}

/-- The weight of the `k`-th positive frequency in the contrast. -/
def defect (M N : ℕ) (ω γ x : ℝ) (k : ℕ) :=
  hat M k * (cos (k*ω*(x-γ)) + 4*cos (k*ω*x)) - hat N k * cos (k*ω*(x-γ))

private lemma pack_sum (b X : ℕ) (h : ℕ → ℝ) (x ω : ℝ) (N : ℕ) :
    (∑ k ∈ Icc 1 N, h k * (energy b X (k*ω) * cos (k*ω*x))) =
    ∑ p ∈ band b X, w p * ∑ q ∈ band b X, w q *
      ∑ k ∈ Icc 1 N, h k * cos (k*(ω*(x+log p-log q))) := by
  simp_rw [phase_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => ?_
  rw [mul_assoc (k:ℝ) ω]; ring

private def sm (b X : ℕ) (x ω : ℝ) (m : ℕ) :=
  ∑ p ∈ band b X, w p * ∑ q ∈ band b X, w q * kernel m (ω*(x+log p-log q))

def weightSum (b X : ℕ) := ∑ p ∈ band b X, w p

private lemma sm_eq (b X : ℕ) (x ω : ℝ) (h : M ≤ N) :
    sm b X x ω M = M * (weightSum b X)^2 +
      ∑ k ∈ Icc 1 N, 2*hat M k * (energy b X (k*ω) * cos (k*ω*x)) := by
  have he : ∀ k ∈ Icc 1 N, k ∉ Icc 1 M → 2*hat M k *
      (energy b X (k*ω) * cos (k*ω*x)) = 0 := by
    intro k hk hn
    have : M ≤ k := by simp only [mem_Icc] at *; omega
    simp [hat,Nat.sub_eq_zero_of_le this]
  rw [← sum_subset (Icc_subset_Icc le_rfl h) he,pack_sum b X (fun k => 2*hat M k)]
  unfold sm kernel weightSum
  simp only [mul_add,sum_add_distrib]
  rw [sq, ← sum_mul, ← sum_mul]; ring

/-- No prime input in this finite band produces a prime output. -/
def miss (b X : ℕ) (x : ℝ) : Prop :=
  ∀ p ∈ band b X, ¬ Nat.Prime ⌊exp x * p⌋₊

/-- A bad slope forces a deficit in a logarithmic trigonometric polynomial. -/
theorem bad_sum {L : ℝ} (hx : miss b X x) (hb : 1 ≤ b) (hX : 0 < X) (h₀ : 0 ≤ x)
    (hL : x+log b+2 ≤ L) (hw : 0 < ω) (hw' : ω * L = 2*π)
    (hg : 0 < γ) (hg' : 2*γ*((b:ℝ)*X+1) ≤ 1) (hm : M*(ω*γ)=π) (hn : M ≤ N) :
    (N-5*(M:ℝ)) * (weightSum b X)^2 ≤
      2 * ∑ k ∈ Icc 1 N, defect M N ω γ x k * energy b X (k*ω) := by
  have hy : γ ≤ 1 := by nlinarith only [hg',hg,mul_nonneg hg.le (show 0 ≤ (b:ℝ)*X by positivity)]
  have hh (p : ℕ) (hp : p ∈ band b X) : log X ≤ log p ∧ log p ≤ log b + log X := by
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := mem_band.mp hp
    rw [← log_mul (by positivity) (by positivity)]
    exact ⟨log_le_log (by positivity) (by exact_mod_cast h₁),
      log_le_log (by exact_mod_cast h₃.pos) (by exact_mod_cast h₂)⟩
  have h (p : ℕ) (hp : p ∈ band b X) (q : ℕ) (hq : q ∈ band b X) :
      kernel N (ω*(x-γ+log p-log q)) ≤ kernel M (ω*(x-γ+log p-log q)) +
        4*kernel M (ω*(x+log p-log q)) := by
    obtain ⟨_,hp₁⟩ := mem_band.mp hp
    obtain ⟨⟨_,hq'⟩,hq₁⟩ := mem_band.mp hq
    have h₁ : γ ≤ |x-γ+log p-log q| := by
      by_contra! he
      have he' := floor_of_close hp₁.pos hq₁.pos ((mul_le_mul_of_nonneg_left
        (add_le_add_left (by exact_mod_cast hq' : (q:ℝ) ≤ b*(X:ℝ)) 1) (by positivity : 0 ≤ 2*γ)).trans hg') he
      exact hx p hp (he'.symm ▸ hq₁)
    have h₂ : |x-γ+log p-log q| ≤ L-γ := by
      rw [abs_le]
      constructor <;> linarith only [hh p hp,hh q hq,hL,h₀,hy]
    rw [show ω*(x+log p-log q) = ω*(x-γ+log p-log q)+ω*γ by ring]
    apply localize (by positivity) hm
    · rw [abs_mul,abs_of_pos hw]; gcongr
    · rw [abs_mul,abs_of_pos hw,← hw',← mul_sub]; gcongr
  have h₁ : sm b X (x-γ) ω N ≤ sm b X (x-γ) ω M + 4*sm b X x ω M := by
    unfold sm
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    rw [mul_left_comm 4,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (w_nonneg _)
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [mul_left_comm 4,← mul_add]
    exact mul_le_mul_of_nonneg_left (h p hp q hq) (w_nonneg _)
  rw [sm_eq _ _ _ _ (le_refl N),sm_eq _ _ _ _ hn,sm_eq _ _ _ _ hn] at h₁
  have he (k : ℕ) : 2 * (defect M N ω γ x k * energy b X (k*ω)) =
      2*hat M k * (energy b X (k*ω) * cos (k*ω*(x-γ))) +
      4 * (2*hat M k * (energy b X (k*ω) * cos (k*ω*x))) -
      2*hat N k * (energy b X (k*ω) * cos (k*ω*(x-γ))) := by unfold defect; ring
  rw [mul_sum]
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum _ _ (4:ℝ)]
  linarith only [h₁]

lemma defect_le (M N k : ℕ) (ω γ x : ℝ) :
    defect M N ω γ x k ≤ N + 5*(M:ℝ) := by
  have hh (M : ℕ) : 0 ≤ hat M k ∧ hat M k ≤ M :=
    ⟨by unfold hat; positivity,by unfold hat; exact_mod_cast Nat.sub_le M k⟩
  unfold defect
  linarith only [(hh M).2,(hh N).2,mul_le_mul_of_nonneg_left (cos_le_one (k*ω*x)) (hh M).1,
    mul_le_mul_of_nonneg_left (cos_le_one (k*ω*(x-γ))) (hh M).1,
    mul_le_mul_of_nonneg_left (neg_one_le_cos (k*ω*(x-γ))) (hh N).1]

lemma low_defect (hn : 10*M ≤ N) (hsmall : |k*ω*(x-γ)| ≤ 1/2) : defect M N ω γ x k ≤ 0 := by
  have hl : 1/2 ≤ cos (k*ω*(x-γ)) := by
    have h := abs_cos_sub_cos_le (k*ω*(x-γ)) 0
    rw [cos_zero,sub_zero] at h
    linarith only [(abs_le.mp (h.trans hsmall)).1]
  have hs : 10*hat M k ≤ hat N k := by unfold hat; exact_mod_cast (by omega : 10*(M-k) ≤ N-k)
  have hh (M : ℕ) : 0 ≤ hat M k := by unfold hat; positivity
  unfold defect
  linarith only [hs,mul_le_mul_of_nonneg_left (cos_le_one (k*ω*x)) (hh M),
    mul_le_mul_of_nonneg_left (cos_le_one (k*ω*(x-γ))) (hh M),mul_le_mul_of_nonneg_left hl (hh N)]

end Erdos972.Spectral.Circle
