import Submission.Basic
/-! Product averaging on finite spaces. -/
noncomputable section
namespace E821
open Finset
open scoped ComplexConjugate

/-- A probability weight on a finite set. -/
structure Law (α : Type) [Fintype α] where
  w : α → ℝ
  pos : ∀ x, 0 ≤ w x
  one : ∑ x, w x = 1

namespace Law
variable {α β : Type} [Fintype α] [Fintype β] (p : Law α)

def r (f : α → ℝ) : ℝ := ∑ x, p.w x * f x
def c (f : α → ℂ) : ℂ := ∑ x, (p.w x : ℂ) * f x
def ms (f : α → ℂ) : ℝ := p.r fun x => ‖f x‖ ^ 2
def dot (f g : α → ℂ) : ℂ := p.c fun x => conj (f x) * g x

lemma le_one (x : α) : p.w x ≤ 1 :=
  (single_le_sum (s := univ) (f := p.w) (fun y _ => p.pos y) (mem_univ x)).trans_eq p.one
lemma mono {f g : α → ℝ} (h : ∀ x, f x ≤ g x) : p.r f ≤ p.r g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.pos x)
lemma nonneg {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.r f :=
  sum_nonneg fun x _ => mul_nonneg (p.pos x) (h x)
lemma ms_nonneg (f : α → ℂ) : 0 ≤ p.ms f := p.nonneg fun _ => sq_nonneg _
lemma norm_c (f : α → ℂ) : ‖p.c f‖ ≤ p.r fun x => ‖f x‖ := by
  apply (norm_sum_le _ _).trans_eq
  exact sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.pos i)]
lemma mcs (f g : α → ℂ) : ‖p.c (fun x => f x * g x)‖^2 ≤ p.ms f * p.ms g := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (p.norm_c _) 2).trans ?_
  have e := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (p.w x) * ‖f x‖)
    (fun x => Real.sqrt (p.w x) * ‖g x‖)
  simpa only [ms, r, mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _), ← sq, mul_pow,
    Real.sq_sqrt (p.pos _), norm_mul] using e
@[simp] lemma r_const (x : ℝ) : p.r (fun _ => x) = x := by rw [r, ← sum_mul, p.one, one_mul]
@[simp] lemma c_const (x : ℂ) : p.c (fun _ => x) = x := by
  rw [c, ← sum_mul, ← Complex.ofReal_sum, p.one, Complex.ofReal_one, one_mul]
lemma cs (f : α → ℂ) : ‖p.c f‖^2 ≤ p.ms f := by
  simpa [ms] using p.mcs f (fun _ => 1)
lemma r_add (f g : α → ℝ) : p.r (fun x => f x + g x) = p.r f + p.r g := by simp [r, mul_add, sum_add_distrib]
lemma c_add (f g : α → ℂ) : p.c (fun x => f x + g x) = p.c f + p.c g := by simp [c, mul_add, sum_add_distrib]
lemma c_sub (f g : α → ℂ) : p.c (fun x => f x - g x) = p.c f - p.c g := by simp [c, mul_sub, sum_sub_distrib]
lemma c_mul (z : ℂ) (f : α → ℂ) : p.c (fun x => z * f x) = z * p.c f := by simp [c, mul_sum, mul_left_comm]
lemma c_mul' (f : α → ℂ) (z : ℂ) : p.c (fun x => f x * z) = p.c f * z := by simp [c, sum_mul, mul_assoc]
lemma r_mul (z : ℝ) (f : α → ℝ) : p.r (fun x => z * f x) = z * p.r f := by simp [r, mul_sum, mul_left_comm]
lemma r_mul' (f : α → ℝ) (z : ℝ) : p.r (fun x => f x * z) = p.r f * z := by simp [r, sum_mul, mul_assoc]
lemma c_conj (f : α → ℂ) : p.c (fun x => conj (f x)) = conj (p.c f) := by simp [c]
lemma c_sum {ι : Type} (s : Finset ι) (f : α → ι → ℂ) :
    p.c (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, p.c (fun x => f x i) := by
  simp only [c, mul_sum]; rw [sum_comm]
lemma r_sum {ι : Type} (s : Finset ι) (f : α → ι → ℝ) :
    p.r (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, p.r (fun x => f x i) := by
  simp only [r, mul_sum]; rw [sum_comm]
lemma c_comm (q : Law β) (f : α → β → ℂ) :
    p.c (fun x => q.c (f x)) = q.c (fun y => p.c (fun x => f x y)) := by
  simp only [c, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
lemma r_comm (q : Law β) (f : α → β → ℝ) :
    p.r (fun x => q.r (f x)) = q.r (fun y => p.r (fun x => f x y)) := by
  simp only [r, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
@[simp] lemma dot_self (f : α → ℂ) : p.dot f f = (p.ms f : ℂ) := by
  simp [dot, c, ms, r, Complex.conj_mul']
lemma dot_cs (f g : α → ℂ) : ‖p.dot f g‖^2 ≤ p.ms f * p.ms g := by
  simpa [dot, ms] using p.mcs (fun x => conj (f x)) g

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]

def pi (q : ∀ i, Law (X i)) : Law (∀ i, X i) where
  w x := ∏ i, (q i).w (x i)
  pos x := prod_nonneg fun i _ => (q i).pos _
  one := by rw [← Fintype.prod_sum]; simp [Law.one]

def iid (ι : Type) [Fintype ι] [DecidableEq ι] : Law (ι → α) := pi (fun _ => p)

/-- Keep `x` outside the mask, read `y` inside the mask. -/
def put (S : Finset ι) (x y : ∀ i, X i) : ∀ i, X i := fun i => if i ∈ S then y i else x i

def P (p : Law (∀ i, X i)) (S : Finset ι) (f : (∀ i, X i) → ℂ) (x : ∀ i, X i) : ℂ :=
  p.c (fun y => f (put S x y))

omit [Fintype ι] [∀ i, Fintype (X i)] in
lemma put_twice (S : Finset ι) (x y z : ∀ i, X i) : put S (put S x y) z = put S x z := by
  funext i; simp [put]; split <;> simp_all
lemma P_put (p : Law (∀ i, X i)) (S : Finset ι) (f : (∀ i, X i) → ℂ) (x y : ∀ i, X i) :
    p.P S f (put S x y) = p.P S f x := by simp [P, put_twice]

end Law
end E821
