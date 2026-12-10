import Mathlib

/-! # Even return moments of a symmetric walk kernel

Cauchy--Schwarz on two rows of powers gives log-convexity both locally and
in trace. Thus pinching two cyclic slots is no worse than pinching slots at
distance two. No assumption of regularity, or choice of eigenbasis, is needed.
-/

namespace E571Work.Theta
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

structure Kernel (V : Type*) where
  A : Matrix V V ℝ
  symm : A.IsSymm
  nonneg : ∀ x y, 0 ≤ A x y
  loopless : ∀ x, A x x = 0
  hasStep : ∀ x, ∃ y, 0 < A x y

namespace Kernel
variable (K : Kernel V)

noncomputable abbrev P (n : ℕ) : Matrix V V ℝ := K.A ^ n

lemma flip (n : ℕ) (x y : V) : K.P n x y = K.P n y x := (K.symm.pow n).apply y x

lemma expand (i j : ℕ) (x y : V) :
    ∑ z, K.P i x z * K.P j z y = K.P (i+j) x y := by
  unfold P; rw [pow_add]; rfl

lemma pow_nonneg (n : ℕ) (x y : V) : 0 ≤ K.P n x y := by
  induction n generalizing x with
  | zero => simp [P, Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [show n+1 = 1+n by omega, ← K.expand]; simp only [P, pow_one]
    exact sum_nonneg fun z _ ↦ mul_nonneg (K.nonneg x z) (ih z)

noncomputable def ret (i : ℕ) (x : V) := K.P (i+i) x x
noncomputable def W (i : ℕ) := ∑ x, K.ret i x
noncomputable def pinch (k : ℕ) := ∑ x, K.ret 1 x * K.ret (k-1) x

lemma row_sq (i : ℕ) (x : V) : ∑ y, (K.P i x y)^2 = K.ret i x := by
  unfold ret; rw [← K.expand]; apply sum_congr rfl; intro y _
  rw [sq, K.flip i y x]

lemma cs_row (i j : ℕ) (x : V) :
    (K.P (i+j) x x)^2 ≤ K.ret i x * K.ret j x := by
  rw [← K.expand, ← K.row_sq, ← K.row_sq]
  simpa only [K.flip j x _] using
    sum_mul_sq_le_sq_mul_sq univ (K.P i x) (K.P j x)

lemma ret_logConvex (i : ℕ) (x : V) :
    K.ret (i+1) x ^ 2 ≤ K.ret i x * K.ret (i+2) x := by
  simpa only [ret, show i + (i+2) = (i+1)+(i+1) by omega] using K.cs_row i (i+2) x

lemma ret_pos (i : ℕ) (x : V) : 0 < K.ret i x := by
  obtain ⟨y, hy⟩ := K.hasStep x
  have h₁ : 0 < K.ret 1 x := by
    rw [← K.row_sq]
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨y, mem_univ _, by simpa [P] using sq_pos_of_pos hy⟩
  refine Nat.twoStepInduction (motive := fun n ↦ 0 < K.ret n x) ?_ h₁ ?_ i
  · simp [ret, P]
  · intro n hn hn'; have h := K.ret_logConvex n x
    exact pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hn') h) hn.le

lemma W_pos [Nonempty V] (i : ℕ) : 0 < K.W i := sum_pos (fun x _ ↦ K.ret_pos i x) univ_nonempty

lemma W_logConvex (i : ℕ) : K.W (i+1)^2 ≤ K.W i * K.W (i+2) :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun x _ ↦ (K.ret_pos i x).le)
    (fun x _ ↦ (K.ret_pos (i+2) x).le) (fun x _ ↦ K.ret_logConvex i x)

end Kernel

/-- Ratios of a strictly positive log-convex sequence are increasing. -/
lemma ratio_mono {s : ℕ → ℝ} (hp : ∀ n, 0 < s n)
    (hc : ∀ n, s (n+1)^2 ≤ s n * s (n+2)) : Monotone (fun n ↦ s (n+1) / s n) := by
  apply monotone_nat_of_le_succ; intro n
  exact (div_le_div_iff₀ (hp _) (hp _)).mpr (by simpa [sq, mul_comm] using hc n)

private lemma product_ends {s : ℕ → ℝ} (hp : ∀ n, 0 < s n)
    (hm : Monotone (fun n ↦ s (n+1) / s n)) (i j : ℕ) :
    s (i+1) * s (j+1) ≤ s 1 * s (i+j+1) := by
  wlog hij : i ≤ j generalizing i j
  · simpa only [mul_comm (s (j+1)) _, Nat.add_comm j i] using this j i (by omega)
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have h := (div_le_div_iff₀ (hp (i+1)) (hp (j+1))).mp (hm (show i+1 ≤ j+1 by omega))
    apply h.trans
    simpa only [show i.succ+j+1 = i+(j+1)+1 by omega, mul_comm (s (j+1+1)) _] using ih (j+1) (by omega)

namespace Kernel
variable (K : Kernel V)

lemma even_pinch {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (x : V) :
    K.ret i x * K.ret j x ≤ K.ret 1 x * K.ret (i+j-1) x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [show i.succ+j.succ-1 = i+j+1 by omega]
  exact product_ends (s := fun n ↦ K.ret n x) (K.ret_pos · x)
    (ratio_mono (K.ret_pos · x) (K.ret_logConvex · x)) i j

/-- A clash at cyclic distance `m` with complementary distance `n`.
Distance one costs zero since the kernel has zero diagonal. -/
lemma cyclic_pinch {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hs : m+n = k+k) (x : V) :
    K.P m x x * K.P n x x ≤ K.ret 1 x * K.ret (k-1) x := by
  have hR := mul_nonneg (K.ret_pos 1 x).le (K.ret_pos (k-1) x).le
  by_cases h1 : m = 1 ∨ n = 1
  · rcases h1 with rfl|rfl <;> simpa [P, K.loopless] using hR
  let i := m / 2; let j := n / 2
  have hi : 0 < i := by dsimp [i]; omega
  have hj : 0 < j := by dsimp [j]; omega
  by_cases he : m % 2 = 0
  · have h := K.even_pinch hi hj x
    simpa only [ret, show i+i = m by dsimp [i]; omega,
      show j+j = n by dsimp [j]; omega, show i+j-1 = k-1 by dsimp [i,j]; omega] using h
  · have hmi : m = i+(i+1) := by dsimp [i]; omega
    have hnj : n = j+(j+1) := by dsimp [j]; omega
    have hij : i+j = k-1 := by dsimp [i,j]; omega
    have hA := K.cs_row i (i+1) x
    have hB := K.cs_row j (j+1) x
    rw [← hmi] at hA; rw [← hnj] at hB
    have hC := K.even_pinch hi (Nat.succ_pos j) x
    have hD := K.even_pinch (Nat.succ_pos i) hj x
    rw [show i+(j+1)-1 = k-1 by omega] at hC
    rw [show i+1+j-1 = k-1 by omega] at hD
    apply le_of_sq_le_sq _ hR
    calc
      _ ≤ (K.ret i x * K.ret (i+1) x) * (K.ret j x * K.ret (j+1) x) := by
        rw [mul_pow]; exact mul_le_mul hA hB (sq_nonneg _) (mul_nonneg (K.ret_pos _ _).le (K.ret_pos _ _).le)
      _ = (K.ret i x * K.ret (j+1) x) * (K.ret (i+1) x * K.ret j x) := by ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul hC hD (mul_nonneg (K.ret_pos _ _).le (K.ret_pos _ _).le) hR

lemma sum_sq_P (i : ℕ) : ∑ e : V × V, (K.P i e.1 e.2)^2 = K.W i := by
  rw [Fintype.sum_prod_type]; simp only [K.row_sq, W]

/-- Any nonzero fixed vector witnesses `1 ≤ tr(A^(2k))` by Cauchy--Schwarz. -/
lemma one_le_W_of_fixed (v : V → ℝ) (hv : ∃ x, v x ≠ 0) (h : K.A *ᵥ v = v) (k : ℕ) :
    1 ≤ K.W k := by
  have hk : K.P k *ᵥ v = v := by
    induction k with
    | zero => simp [P]
    | succ k ih => rw [P, pow_succ, ← mulVec_mulVec, h]; exact ih
  have hl (x : V) : v x ^ 2 ≤ K.ret k x * ∑ y, v y ^ 2 := by
    have hx : ∑ y, K.P k x y * v y = v x := congrFun hk x
    rw [← K.row_sq, ← hx]; simpa only [hx] using sum_mul_sq_le_sq_mul_sq univ (K.P k x) v
  have hs := sum_le_sum (s := univ) (fun x _ ↦ hl x)
  rw [← sum_mul] at hs
  have hp : 0 < ∑ y, v y^2 := by
    obtain ⟨x,hx⟩ := hv
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨x, mem_univ _, sq_pos_of_ne_zero hx⟩
  exact le_of_mul_le_mul_right (by simpa only [one_mul, W] using hs : 1 * _ ≤ K.W k * _) hp

end Kernel
end E571Work.Theta
