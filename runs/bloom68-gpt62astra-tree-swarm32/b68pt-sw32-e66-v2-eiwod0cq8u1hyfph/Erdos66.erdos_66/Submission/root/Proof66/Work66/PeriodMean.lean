import FormalConjecturesUtil

/-! Turning periodic means into weighted counts on a subinterval, with an explicit end error. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.Period
open Finset

/-- Sum over a consecutive `len` positions, beginning at `s`. -/
def sumFrom (f : ℕ → ℝ) (s len : ℕ) : ℝ := ∑ i ∈ range len, f (s+i)

@[simp] lemma sumFrom_zero (f : ℕ → ℝ) (s : ℕ) : sumFrom f s 0 = 0 := by simp [sumFrom]

lemma sumFrom_add (f : ℕ → ℝ) (s a b : ℕ) : sumFrom f s (a+b) = sumFrom f s a + sumFrom f (s+a) b := by
  simp [sumFrom, sum_range_add, Nat.add_assoc]

lemma sumFrom_succ (f : ℕ → ℝ) (s k : ℕ) : sumFrom f s (k+1) = sumFrom f s k + f (s+k) := by
  simp [sumFrom, sum_range_succ]

lemma sumFrom_nonneg {f : ℕ → ℝ} (h : ∀ x, 0 ≤ f x) (s l : ℕ) : 0 ≤ sumFrom f s l :=
  sum_nonneg fun _ _ => h _

lemma sumFrom_mono_len {f : ℕ → ℝ} (h : ∀ x, 0 ≤ f x) (s : ℕ) {l m : ℕ} (hl : l ≤ m) :
    sumFrom f s l ≤ sumFrom f s m := by
  rw [← Nat.add_sub_of_le hl]; rw [sumFrom_add]; exact le_add_of_nonneg_right (sumFrom_nonneg h _ _)

/-- Every full block of a periodic function has the same sum, irrespective of its starting index. -/
lemma sumFrom_periodic {f : ℕ → ℝ} {P : ℕ} (hf : Function.Periodic f P) (s : ℕ) :
    sumFrom f s P = sumFrom f 0 P := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h₁ := sumFrom_add f s 1 P
    have h₂ := sumFrom_succ f s P
    rw [Nat.one_add] at h₁
    rw [h₂] at h₁
    simp [sumFrom, hf s] at h₁
    rw [← ih]
    -- On shifting a block its new end equals the removed first point.
    simpa only [sumFrom] using (by linarith : (∑ i ∈ range P, f (s+1+i)) = ∑ i ∈ range P, f (s+i))

private lemma full_upper {f w : ℕ → ℝ} {P s : ℕ} (hP : 0 < P) (hf : ∀ x, 0 ≤ f x)
    (K L : ℝ) (hw : ∀ x, 0≤w x) (hK : 0≤K) (hU : sumFrom f s P ≤ L*P)
    (hclose : ∀ x < P, ∀ y < P, w (s+x) ≤ K*w (s+y)) :
    sumFrom (fun x => f x*w x) s P ≤ K*L*sumFrom w s P := by
  have hh (i : ℕ) (hi : i<P) : sumFrom (fun x => f x*w x) s P ≤ (L*P)*(K*w (s+i)) := by
    calc
      _ ≤ ∑ j ∈ range P, f (s+j) * (K*w (s+i)) := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hclose _ (mem_range.mp hj) _ hi) (hf _)
      _ = sumFrom f s P * (K*w (s+i)) := by rw [sumFrom, sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hU (mul_nonneg hK (hw _))
  have H := sum_le_sum (s := range P) (fun i hi => hh i (mem_range.mp hi))
  simp only [sum_const, card_range, nsmul_eq_mul] at H
  simp only [← mul_assoc, ← mul_sum] at H
  apply (mul_le_mul_iff_right₀ (show 0 < (P:ℝ) by exact_mod_cast hP)).mp
  convert H using 1 <;> dsimp [sumFrom] <;> ring

private lemma full_lower {f w : ℕ → ℝ} {P s : ℕ} (hP : 0 < P) (hf : ∀ x, 0 ≤ f x)
    (K L : ℝ) (hw : ∀ x, 0≤w x) (hK : 0≤K) (hL : L*P ≤ sumFrom f s P)
    (hclose : ∀ x < P, ∀ y < P, K*w (s+x) ≤ w (s+y)) :
    K*L*sumFrom w s P ≤ sumFrom (fun x => f x*w x) s P := by
  have hh (i : ℕ) (hi : i<P) : (L*P)*(K*w (s+i)) ≤ sumFrom (fun x => f x*w x) s P := by
    calc
      _ ≤ sumFrom f s P * (K*w (s+i)) := mul_le_mul_of_nonneg_right hL (mul_nonneg hK (hw _))
      _ = ∑ j ∈ range P, f (s+j) * (K*w (s+i)) := by rw [sumFrom, sum_mul]
      _ ≤ _ := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hclose _ hi _ (mem_range.mp hj)) (hf _)
  have H := sum_le_sum (s := range P) (fun i hi => hh i (mem_range.mp hi))
  simp only [sum_const, card_range, nsmul_eq_mul] at H
  simp only [← mul_assoc, ← mul_sum] at H
  apply (mul_le_mul_iff_right₀ (show 0 < (P:ℝ) by exact_mod_cast hP)).mp
  convert H using 1 <;> dsimp [sumFrom] <;> ring

/-- Interval restriction of a nonnegative periodic weight of approximately constant mean.
    The comparison weight `w` need only vary by the factors `l,u` on distances below `P`.
    The absolute loss comes from one incomplete period. -/
lemma periodic_weight_bounds {f w : ℕ → ℝ} {P s n : ℕ} {ρₗ ρᵤ l u U : ℝ}
    (hP : 0 < P) (hf : ∀ x, 0 ≤ f x) (hper : Function.Periodic f P)
    (hw : ∀ x, 0 ≤ w x) (hl : 0 ≤ l) (hu : 0 ≤ u) (hρₗ : 0 ≤ ρₗ) (hρᵤ : 0 ≤ ρᵤ)
    (hU : 0 ≤ U) (hbound : ∀ x ∈ Ico s (s+n), w x ≤ U)
    (hmeanₗ : ρₗ * P ≤ sumFrom f 0 P) (hmeanᵤ : sumFrom f 0 P ≤ ρᵤ * P)
    (hclose : ∀ x ∈ Ico s (s+n), ∀ y ∈ Ico s (s+n), x < y+P → y < x+P →
      l * w x ≤ w y ∧ w x ≤ u * w y) :
    l * ρₗ * (sumFrom w s n - P*U) ≤ sumFrom (fun x => f x * w x) s n ∧
    sumFrom (fun x => f x * w x) s n ≤ u * ρᵤ * sumFrom w s n + U*ρᵤ*P := by
  let v : ℕ → ℝ := fun x => f x * w x
  have hpiece (j : ℕ) (hj : s ≤ j) (hj' : j+P ≤ s+n) :
      l * ρₗ * sumFrom w j P ≤ sumFrom v j P ∧ sumFrom v j P ≤ u * ρᵤ * sumFrom w j P := by
    have hnear (x : ℕ) (hx : x < P) (y : ℕ) (hy : y < P) :
        l * w (j+x) ≤ w (j+y) ∧ w (j+x) ≤ u * w (j+y) := by
      exact hclose _ (mem_Ico.mpr ⟨by omega, by omega⟩) _ (mem_Ico.mpr ⟨by omega, by omega⟩) (by omega) (by omega)
    constructor
    · exact full_lower hP hf _ _ hw hl (by rwa [sumFrom_periodic hper]) fun x hx y hy => (hnear x hx y hy).1
    · exact full_upper hP hf _ _ hw hu (by rwa [sumFrom_periodic hper]) fun x hx y hy => (hnear x hx y hy).2
  have hfull (q : ℕ) (hq : q*P≤n) :
      l * ρₗ * sumFrom w s (q*P) ≤ sumFrom v s (q*P) ∧
      sumFrom v s (q*P) ≤ u * ρᵤ * sumFrom w s (q*P) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul] at hq ⊢
      exact (by
        have H := ih (by omega)
        have Hpiece := hpiece (s+q*P) (by omega) (by omega)
        simp only [sumFrom_add,mul_add]
        exact ⟨add_le_add H.1 Hpiece.1,add_le_add H.2 Hpiece.2⟩)
  let m := n/P*P
  let r := n%P
  have e : m+r=n := by dsimp [m,r]; exact Nat.div_add_mod' n P
  have hm : m ≤ n := by omega
  have hr : r ≤ P := le_of_lt (Nat.mod_lt _ hP)
  have H := hfull (n/P) hm
  change l * ρₗ * sumFrom w s m ≤ sumFrom v s m ∧ sumFrom v s m ≤ u * ρᵤ * sumFrom w s m at H
  have hsub (i : ℕ) (hi : i < r) : s+m+i ∈ Ico s (s+n) := mem_Ico.mpr ⟨by omega,by omega⟩
  have W : sumFrom w (s+m) r ≤ (P:ℝ)*U := calc
    _ ≤ ∑ _ ∈ range r, U := sum_le_sum fun i hi => hbound _ (hsub _ (mem_range.mp hi))
    _ = (r:ℝ)*U := by simp
    _ ≤ _ := by gcongr
  have V : sumFrom v (s+m) r ≤ U*ρᵤ*(P:ℝ) := calc
    _ ≤ ∑ i ∈ range r, f (s+m+i)*U := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hbound _ (hsub _ (mem_range.mp hi))) (hf _)
    _ = sumFrom f (s+m) r * U := by rw [sumFrom,sum_mul]
    _ ≤ sumFrom f (s+m) P * U := mul_le_mul_of_nonneg_right (sumFrom_mono_len hf _ hr) hU
    _ ≤ _ := by rw [sumFrom_periodic hper]; nlinarith [mul_le_mul_of_nonneg_right hmeanᵤ hU]
  change l * ρₗ * (sumFrom w s n - P*U) ≤ sumFrom v s n ∧ sumFrom v s n ≤ _
  rw [← e, sumFrom_add, sumFrom_add]
  have hsub' := mul_le_mul_of_nonneg_left W (mul_nonneg hl hρₗ)
  have hposv := sumFrom_nonneg (f := v) (fun x => mul_nonneg (hf x) (hw x)) (s+m) r
  have hposw := mul_nonneg (mul_nonneg hu hρᵤ) (sumFrom_nonneg hw (s+m) r)
  constructor <;> nlinarith [H.1,H.2]

end Erdos66.Period
