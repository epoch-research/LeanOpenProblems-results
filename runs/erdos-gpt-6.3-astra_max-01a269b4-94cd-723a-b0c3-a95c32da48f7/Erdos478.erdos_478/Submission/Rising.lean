import Submission.Lifts

/-!
# Homogeneous rising factorials

`rise n v a = (v+a) · ... · (v+na)`. Its divided differences will permit
evaluating a normalized factorial ratio on a fibre at infinity.
-/

namespace Erdos478
noncomputable section
open Finset Polynomial
variable {K : Type*} [Field K]

/-- Homogeneous rising factorial starting with `v + a`. -/
def rise (n : ℕ) (v a : K) : K := ∏ j ∈ range n, (v + (j + 1 : K) * a)

@[simp] lemma rise_zero (v a : K) : rise 0 v a = 1 := by simp [rise]

lemma rise_succ (n : ℕ) (v a : K) :
    rise (n+1) v a = rise n v a * (v + (n + 1 : K) * a) := prod_range_succ _ n

@[simp] lemma rise_zero_step (n : ℕ) (v : K) : rise n v 0 = v^n := by simp [rise]

lemma rise_scale (n : ℕ) (a v : K) : rise n (a*v) a = a^n * rise n v 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [rise_succ, ih, rise_succ n v, pow_succ]; ring

lemma rise_count {n : ℕ} (hn : 0 < n) (c : K) (S : Finset K)
    (h : ∀ y ∈ S, rise n y 1 = c) : #S ≤ n := by
  let p : K[X] := (∏ j ∈ range n, (X + C (j + 1 : K))) - C c
  have hp : p.natDegree = n := by
    unfold p
    rw [natDegree_sub_C, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, Finset.sum_const, card_range, smul_eq_mul, Nat.mul_one]
  have hp' : p ≠ 0 := by intro h0; simp [h0] at hp; omega
  rw [← hp]
  apply card_le_degree_of_subset_roots
  intro y hy
  rw [mem_roots hp']
  simpa [IsRoot, p, eval_prod, rise, sub_eq_zero] using h y hy

/-- Divided difference of `rise n` with respect to the starting point. -/
def dq : ℕ → K → K → K → K
  | 0, _, _, _ => 0
  | n+1, v, w, a => dq n v w a * (v + (n+1:K)*a) + rise n w a

lemma rise_sub (n : ℕ) (v w a : K) :
    rise n v a - rise n w a = (v - w) * dq n v w a := by
  induction n with
  | zero => simp [dq]
  | succ n ih =>
    rw [rise_succ, rise_succ, dq]
    linear_combination (v + (n+1:K)*a) * ih

lemma pow_sub (n : ℕ) (v w : K) : v^n - w^n = (v-w) * dq n v w 0 := by
  simpa using rise_sub n v w 0

lemma dq_mul (n : ℕ) (v : K) : dq n v v 0 * v = (n:K)*v^n := by
  induction n with
  | zero => simp [dq]
  | succ n ih =>
    rw [dq, rise_zero_step, Nat.cast_succ, pow_succ]
    linear_combination v * ih

@[simp] lemma dq_one (n : ℕ) : dq n (1:K) 1 0 = n := by simpa using dq_mul n (1:K)

/-- The result of dividing `rise n (v + c*a) a - v^n` by `a`. -/
def dr : ℕ → K → K → K → K
  | 0, _, _, _ => 0
  | n+1, v, c, a => dr n v c a * (v + (c+n+1)*a) + (c+n+1)*v^n

lemma rise_dr (n : ℕ) (v c a : K) :
    rise n (v + c*a) a = v^n + a * dr n v c a := by
  induction n with
  | zero => simp [dr]
  | succ n ih => rw [rise_succ, ih, dr, pow_succ]; ring

lemma dr_lead (n : ℕ) (v c : K) :
    2 * dr n v c 0 * v = (n:K) * (2*c+n+1) * v^n := by
  induction n with
  | zero => simp [dr]
  | succ n ih =>
    rw [dr, Nat.cast_succ, pow_succ]
    linear_combination v * ih

lemma dr_one (n : ℕ) (c : K) : 2 * dr n 1 c 0 = (n:K) * (2*c+n+1) := by
  simpa using dr_lead n 1 c

lemma deg_rise (n m : ℕ) (c : K) : Deg (fun t => rise n (1 + c * t^m) (t^m)) (n*m) := by
  induction n with
  | zero => simpa using (Deg.const (K := K) 1)
  | succ n ih =>
    simp only [rise_succ, Nat.succ_mul]
    exact ih.mul (((Deg.const 1).mono (Nat.zero_le m)).add
      (by simpa using (Deg.const c).mul (Deg.power K m)) |>.add
      (by simpa using (Deg.const (n+1:K)).mul (Deg.power K m)))

namespace Act
variable {α ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R : K → α → Prop} {e : K → α → ι → K} {u v a : K → α → K} {m : ℕ}

lemma rise (n : ℕ) (hu : Act R e u m) (ha : Act R e a m) :
    Act R e (fun t x => Erdos478.rise n (u t x) (a t x)) (n*m) := by
  induction n with
  | zero => simpa using (const (R := R) (e := e) 1)
  | succ n ih =>
    simp only [rise_succ, Nat.succ_mul]
    exact ih.mul (hu.add (const_mul _ ha))

lemma dq (n : ℕ) (hu : Act R e u m) (hv : Act R e v m) (ha : Act R e a m) :
    Act R e (fun t x => Erdos478.dq n (u t x) (v t x) (a t x)) (n*m) := by
  induction n with
  | zero => simpa [Erdos478.dq] using (const (R := R) (e := e) 0)
  | succ n ih =>
    simp only [Erdos478.dq, Nat.succ_mul]
    exact (ih.mul (hu.add (const_mul _ ha))).add ((rise n hv ha).mono (by omega))

lemma dr (n : ℕ) (c : K) (hu : Act R e u m) (ha : Act R e a m) :
    Act R e (fun t x => Erdos478.dr n (u t x) c (a t x)) (n*m) := by
  induction n with
  | zero => simpa [Erdos478.dr] using (const (R := R) (e := e) 0)
  | succ n ih =>
    simp only [Erdos478.dr, Nat.succ_mul]
    exact (ih.mul (hu.add (const_mul _ ha))).add ((const_mul _ (hu.pow n)).mono (by omega))

end Act
end
end Erdos478
