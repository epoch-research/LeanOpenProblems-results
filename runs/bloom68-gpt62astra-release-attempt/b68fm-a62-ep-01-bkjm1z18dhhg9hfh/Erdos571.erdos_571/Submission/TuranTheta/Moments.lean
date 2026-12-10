import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Elementary matrix moments over the naturals. `Z k` is the trace of the
`2*k`-th adjacency power. The interpolation here uses only Cauchy--Schwarz. -/
namespace TuranTheta
open Finset SimpleGraph Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev W (k : ℕ) (x y : V) := {p : G.Walk x y // p.length = k}
abbrev w (k : ℕ) (x y : V) := Fintype.card (W G k x y)

def Z (k : ℕ) := ∑ xy : V × V, w G k xy.1 xy.2 ^ 2

lemma w_pow (k : ℕ) (x y : V) : w G k x y = (G.adjMatrix ℕ ^ k) x y :=
  (adjMatrix_pow_apply_eq_card_walk k x y).symm
lemma w_symm (k : ℕ) (x y : V) : w G k x y = w G k y x := by
  simp only [w_pow]; exact (G.isSymm_adjMatrix.pow k).apply y x
lemma w_add (a b : ℕ) (x y : V) : w G (a+b) x y = ∑ z, w G a x z * w G b z y := by
  simp only [w_pow, pow_add, Matrix.mul_apply]
lemma Z_across (a b : ℕ) : ∑ xy : V × V, w G a xy.1 xy.2 * w G b xy.1 xy.2 =
    ∑ x, w G (a+b) x x := by
  rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro x _
  rw [w_add]; exact sum_congr rfl fun y _ ↦ by rw [w_symm G b y x]
lemma Z_zero : Z G 0 = Fintype.card V := by
  rw [Z, Fintype.sum_prod_type]; simp [w_pow, Matrix.one_apply]
lemma Z_convex (a : ℕ) : Z G (a+1) ^ 2 ≤ Z G a * Z G (a+2) := by
  have h : Z G (a+1) = ∑ xy : V × V, w G a xy.1 xy.2 * w G (a+2) xy.1 xy.2 := by
    simp only [Z, sq, Z_across, show a+1+(a+1) = a+(a+2) by omega]
  rw [h]; exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- A small last ratio bounds the whole log-convex moment sequence up to that order. -/
lemma backward_moment {f : ℕ → ℕ} (hc : ∀ a, f (a+1)^2 ≤ f a * f (a+2)) (R a : ℕ)
    (h : f (a+1) ≤ R * f a) : f (a+1) ≤ f 0 * R^(a+1) := by
  induction a with
  | zero => simpa [mul_comm] using h
  | succ a ih =>
    by_cases hz : f (a+1) = 0
    · simpa [hz] using h.trans (show R*f (a+1) ≤ f 0*R^(a+1+1) by simp [hz])
    have hh := (hc a).trans (Nat.mul_le_mul_left (f a) h)
    rw [sq, ← mul_assoc] at hh
    have h' := Nat.le_of_mul_le_mul_right hh (Nat.pos_of_ne_zero hz)
    calc f (a+2) ≤ R * f (a+1) := h
      _ ≤ R * (f 0 * R^(a+1)) := Nat.mul_le_mul_left _ (ih (by simpa [mul_comm] using h'))
      _ = _ := by rw [pow_succ R (a+1)]; ac_rfl

def rows (k : ℕ) (x : V) := ∑ y, w G k x y

def total (k : ℕ) := ∑ x, ∑ y, w G k x y

lemma total_across (a b : ℕ) : ∑ x, rows G a x * rows G b x = total G (a+b) := by
  simp only [total, w_add]; conv_rhs => enter [2,x]; rw [sum_comm]
  rw [sum_comm (f := fun x z ↦ ∑ y, w G a x z * w G b z y)]
  apply sum_congr rfl; intro z _; rw [rows, sum_mul]; simp only [rows, mul_sum]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [w_symm G a x z]

lemma total_convex (a : ℕ) : total G (2*(a+1)) ^ 2 ≤ total G (2*a) * total G (2*(a+2)) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (rows G a) (rows G (a+2))
  simp only [sq (rows G _ _), total_across] at h
  convert h using 2 <;> congr 2 <;> omega

lemma total_zero : total G 0 = Fintype.card V := by simp [total, w_pow, Matrix.one_apply]
lemma rows_one (x : V) : rows G 1 x = G.degree x := by
  rw [← G.card_neighborSet_eq_degree x]; simp [rows, w_pow, adjMatrix_apply, Fintype.card_subtype, mem_neighborSet]

lemma forward_moment {f : ℕ → ℕ} (hc : ∀ a, f (a+1)^2 ≤ f a * f (a+2)) {d : ℕ}
    (h : f 0 * d ≤ f 1) : ∀ a, f 0 * d^a ≤ f a := by
  have step : ∀ a, f a * d ≤ f (a+1) := by
    intro a; induction a with
    | zero => exact h
    | succ a ih =>
      by_cases ha : f a = 0
      · have := hc a; simp [ha] at this; simp [this]
      have hmul := (Nat.mul_le_mul_right (f (a+1)) ih).trans (by simpa only [sq] using hc a)
      rw [mul_assoc, mul_comm d] at hmul
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pos_of_ne_zero ha)
  intro a; induction a with
  | zero => simp
  | succ a ih => rw [pow_succ, ← mul_assoc]; exact (Nat.mul_le_mul_right _ ih).trans (step a)

/-- The trace is at least the `2*k`-th power of any natural lower bound on the
average degree. No minimum-degree or regularity hypothesis. -/
lemma avg_pow_le_Z {d : ℕ} (hn : 0 < Fintype.card V)
    (hd : Fintype.card V * d ≤ ∑ x, G.degree x) (k : ℕ) : (d^2)^k ≤ Z G k := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x ↦ G.degree x)
  rw [card_univ] at hcs
  have h₂ := (Nat.pow_le_pow_left hd 2).trans hcs
  rw [mul_pow, sq (Fintype.card V), mul_assoc] at h₂
  have h1 : Fintype.card V * d^2 ≤ total G (1+1) := by
    rw [← total_across]; simpa only [rows_one, ← sq] using Nat.le_of_mul_le_mul_left h₂ hn
  have hlow := forward_moment (f := fun a ↦ total G (2*a)) (total_convex G)
    (d := d^2) (by simpa only [mul_zero, mul_one, total_zero] using h1) k
  have hup : total G (2*k) ≤ Fintype.card V * Z G k := by
    rw [two_mul, ← total_across, Z, Fintype.sum_prod_type, mul_sum]
    apply sum_le_sum; intro x _; simpa only [rows, ← sq, card_univ, Nat.cast_id] using
      sq_sum_le_card_mul_sum_sq (s := univ) (f := w G k x)
  exact Nat.le_of_mul_le_mul_left (by simpa only [mul_zero, total_zero] using hlow.trans hup) hn

end TuranTheta
