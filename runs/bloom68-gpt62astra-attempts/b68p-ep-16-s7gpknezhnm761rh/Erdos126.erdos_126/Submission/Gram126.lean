import Submission.Base126

/-! A Gram mass bound for the signed mixed-node kernels. -/

namespace Erdos126

private noncomputable def quad (A : Finset ℕ) (x : ℕ → ℝ) (M : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ A, x a * x b * M a b

private theorem sum_pairs_sum (A T : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ t ∈ T, f t a b) = ∑ t ∈ T, ∑ a ∈ A, ∑ b ∈ A, f t a b := by
  calc
    _ = ∑ a ∈ A, ∑ t ∈ T, ∑ b ∈ A, f t a b :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem quad_sum (A T : Finset ℕ) (x : ℕ → ℝ) (M : ℕ → ℕ → ℕ → ℝ) :
    quad A x (fun a b => ∑ t ∈ T, M t a b) = ∑ t ∈ T, quad A x (M t) := by
  simpa only [quad, Finset.mul_sum] using sum_pairs_sum A T (fun t a b => x a * x b * M t a b)

private theorem quad_scale (A : Finset ℕ) (x : ℕ → ℝ) (c : ℝ) (M : ℕ → ℕ → ℝ) :
    quad A x (fun a b => c * M a b) = c * quad A x M := by
  simp only [quad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

/-- Each active orbit contributes the square of the sum of `x` on that orbit. -/
private theorem shared_quad_nonneg (A : Finset ℕ) (q : ℕ) (x : ℕ → ℝ) :
    0 ≤ quad A x (shared A q) := by
  classical
  let part (r a : ℕ) : ℝ := if active A q a ∧ orbit q a = r then x a else 0
  have hab (a b : ℕ) (ha : a ∈ A) : x a * x b * shared A q a b =
      ∑ r ∈ A.image (orbit q), part r a * part r b := by
    rw [Finset.sum_eq_single_of_mem (orbit q a) (Finset.mem_image_of_mem _ ha)]
    · by_cases he : orbit q a = orbit q b
      · by_cases h₁ : active A q a <;> by_cases h₂ : active A q b <;>
          simp [part, shared, together, h₁, h₂, he]
      · simp [part, shared, together, he, Ne.symm he]
    · intro r _ hne
      simp [part, Ne.symm hne]
  calc
    0 ≤ ∑ r ∈ A.image (orbit q), (∑ a ∈ A, part r a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ r ∈ A.image (orbit q), ∑ a ∈ A, ∑ b ∈ A, part r a * part r b := by
      simp only [sq, Finset.sum_mul_sum]
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ r ∈ A.image (orbit q), part r a * part r b :=
      (sum_pairs_sum A _ _).symm
    _ = quad A x (shared A q) :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => (hab a b ha).symm

private theorem quad_kernel (A : Finset ℕ) (x : ℕ → ℝ) (p : ℕ) :
    quad A x (kernel A p) = quad A (fun a => x a * sgn p a) (weight A p) := by
  unfold quad kernel
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem kernel_quad_nonneg (A : Finset ℕ) {p : ℕ} (hp : p.Prime) (x : ℕ → ℝ) :
    0 ≤ quad A x (kernel A p) := by
  rw [quad_kernel]
  unfold weight
  rw [quad_scale, quad_sum]
  exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))
    (Finset.sum_nonneg fun k _ => shared_quad_nonneg A (p ^ k) _)

private theorem sgn_mul_self (p a : ℕ) : sgn p a * sgn p a = 1 := by
  dsimp [sgn]
  split <;> norm_num

/-- Adding the all-ones test to a sign test gives a nonpositive contribution off
    the diagonal and exactly twice the diagonal contribution. -/
private theorem quad_le_two_trace (A : Finset ℕ) (K : ℕ → ℕ → ℝ) (x : ℕ → ℝ)
    (hx : ∀ a ∈ A, x a * x a = 1)
    (hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → K a b ≤ 0) (hones : 0 ≤ quad A (fun _ => 1) K) :
    quad A x K ≤ 2 * ∑ a ∈ A, K a a := by
  have point (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) :
      x a * x b * K a b + K a b ≤ if a = b then 2 * K a a else 0 := by
    by_cases h : a = b
    · subst b
      simp [hx a ha, two_mul]
    · rw [if_neg h, ← add_one_mul]
      apply mul_nonpos_of_nonneg_of_nonpos _ (hoff a ha b hb h)
      nlinarith only [sq_nonneg (x a + x b), hx a ha, hx b hb]
  calc
    quad A x K ≤ quad A x K + quad A (fun _ => 1) K := le_add_of_nonneg_right hones
    _ = ∑ a ∈ A, ∑ b ∈ A, (x a * x b * K a b + K a b) := by
      simp only [quad, one_mul, Finset.sum_add_distrib]
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, (if a = b then 2 * K a a else 0) :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => point a ha b hb
    _ = 2 * ∑ a ∈ A, K a a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a ha => by simp [ha]

/-- The total unsigned mass is at most `2 * S.card` times the total diagonal mass. -/
theorem gram_mass_le {A S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hK : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (∑ p ∈ S, kernel A p a b) ≤ 0) :
    (∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, weight A p a b) ≤
      2 * (S.card : ℝ) * (∑ a ∈ A, ∑ p ∈ S, weight A p a a) := by
  let K (a b : ℕ) := ∑ p ∈ S, kernel A p a b
  have hsum (x : ℕ → ℝ) : quad A x K = ∑ p ∈ S, quad A x (kernel A p) :=
    quad_sum A S x (kernel A)
  have hpos (x : ℕ → ℝ) (p : ℕ) (hp : p ∈ S) : 0 ≤ quad A x (kernel A p) :=
    kernel_quad_nonneg A (hS p hp) x
  have hones : 0 ≤ quad A (fun _ => 1) K := by
    rw [hsum]
    exact Finset.sum_nonneg (hpos _)
  have bound (p : ℕ) (hp : p ∈ S) :
      (∑ a ∈ A, ∑ b ∈ A, weight A p a b) ≤ 2 * ∑ a ∈ A, K a a := by
    calc
      _ = quad A (sgn p) (kernel A p) := by
        rw [quad_kernel]
        simp only [quad, sgn_mul_self, one_mul]
      _ ≤ quad A (sgn p) K := by
        rw [hsum]
        exact Finset.single_le_sum (hpos _) hp
      _ ≤ 2 * ∑ a ∈ A, K a a :=
        quad_le_two_trace A K (sgn p) (fun a _ => sgn_mul_self p a) hK hones
  calc
    _ = ∑ p ∈ S, ∑ a ∈ A, ∑ b ∈ A, weight A p a b := sum_pairs_sum A S (weight A)
    _ ≤ ∑ _p ∈ S, (2 * ∑ a ∈ A, K a a) := Finset.sum_le_sum bound
    _ = _ := by
      simp only [K, kernel, sgn_mul_self, one_mul, Finset.sum_const, nsmul_eq_mul]
      ring

end Erdos126
