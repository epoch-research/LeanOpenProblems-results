import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! # Moment bounds for closed walks

Only Cauchy--Schwarz for finite sums is needed. Locally, two loops meeting at a
vertex cost at most its degree times the number of loops two steps shorter.
Globally, log-convexity lets a bound on the last moment ratio control *all*
earlier ratios. All counts and inequalities in this file are integral.
-/

namespace Erdos571.Theta
open Finset SimpleGraph Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of walks of length `j` with the given ends. -/
abbrev walks (j : ℕ) (x y : V) : ℕ := (G.adjMatrix ℕ ^ j) x y

/-- Local even moment. -/
def moment (j : ℕ) (x : V) := walks G (2*j) x x

/-- The trace of the even power. -/
def total (j : ℕ) := ∑ x, moment G j x

lemma walks_symm (j : ℕ) (x y : V) : walks G j x y = walks G j y x :=
  ((G.isSymm_adjMatrix (α := ℕ)).pow j).apply y x

lemma walks_add (i j : ℕ) (x y : V) : walks G (i+j) x y = ∑ z, walks G i x z * walks G j z y := by
  simp only [walks, pow_add, Matrix.mul_apply]

lemma walks_diag (i j : ℕ) (x : V) : walks G (i+j) x x = ∑ z, walks G i x z * walks G j x z := by
  rw [walks_add]; exact sum_congr rfl fun z _ ↦ by rw [walks_symm G j z x]

lemma moment_eq (i : ℕ) (x : V) : moment G i x = ∑ z, walks G i x z ^ 2 := by
  simp only [moment,two_mul,walks_diag,pow_two]

@[simp] lemma moment_zero (x : V) : moment G 0 x = 1 := by simp [moment,walks]
@[simp] lemma moment_one (x : V) : moment G 1 x = G.degree x := by
  simpa [moment,walks,pow_two] using G.adjMatrix_mul_self_apply_self (α := ℕ) x

lemma walks_cs (a b : ℕ) (x : V) : walks G (a+b) x x ^ 2 ≤ moment G a x * moment G b x := by
  simpa only [walks_diag, moment_eq] using sum_mul_sq_le_sq_mul_sq univ (walks G a x) (walks G b x)

lemma moment_convex (j : ℕ) (x : V) : moment G (j+1) x ^ 2 ≤ moment G j x * moment G (j+2) x := by
  simpa only [moment,show j+(j+2) = 2*(j+1) by omega] using walks_cs G j (j+2) x

lemma total_convex (j : ℕ) : total G (j+1) ^ 2 ≤ total G j * total G (j+2) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ Nat.zero_le _)
  exact fun x _ ↦ moment_convex G j x

lemma walks_row_lower {d : ℕ} (hd : ∀ x, d ≤ G.degree x) (j : ℕ) (x : V) :
    d ^ j ≤ ∑ y, walks G j x y := by
  induction j generalizing x with
  | zero => simp [walks, Matrix.one_apply]
  | succ j ih =>
    simp only [walks,pow_succ',adjMatrix_mul_apply]
    rw [sum_comm]
    calc
      d * d^j ≤ (G.neighborFinset x).card * d^j := Nat.mul_le_mul_right _ (by simpa using hd x)
      _ = ∑ _ ∈ G.neighborFinset x, d^j := by simp
      _ ≤ _ := sum_le_sum fun y _ ↦ ih y

lemma row_lower_sq {d : ℕ} (hd : ∀ x, d ≤ G.degree x) (j : ℕ) (x : V) :
    (d^j)^2 ≤ Fintype.card V * moment G j x := by
  exact (Nat.pow_le_pow_left (walks_row_lower G hd j x) 2).trans (by
    simpa only [moment_eq, card_univ,Nat.cast_id] using sq_sum_le_card_mul_sum_sq (s := univ) (f := walks G j x))

lemma total_lower [Nonempty V] {d : ℕ} (hd : ∀ x, d ≤ G.degree x) (j : ℕ) :
    (d^j)^2 ≤ total G j := by
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V))
  simpa only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_sum, total] using
    sum_le_sum (s := univ) (fun x _ ↦ row_lower_sq G hd j x)

lemma moment_pos (hd : ∀ x, 1 ≤ G.degree x) (j : ℕ) (x : V) : 0 < moment G j x := by
  have h := row_lower_sq G hd j x
  by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h

/-- For positive log-convex sequences the successive ratios are nondecreasing,
written without fractions. -/
private lemma shift {s : ℕ → ℕ} (hp : ∀ i, 0 < s i)
    (hc : ∀ i, s (i+1)^2 ≤ s i * s (i+2)) {a b : ℕ} (h : a ≤ b) :
    s (a+1) * s b ≤ s a * s (b+1) := by
  induction b, h using Nat.le_induction with
  | base => exact (Nat.mul_comm ..).le
  | succ b _ ih =>
    apply Nat.le_of_mul_le_mul_right _ (hp b)
    calc
      _ = (s (a+1)*s b) * s (b+1) := by ring
      _ ≤ (s a*s (b+1))*s (b+1) := Nat.mul_le_mul_right _ ih
      _ = s a * s (b+1)^2 := by ring
      _ ≤ s a * (s b * s (b+2)) := Nat.mul_le_mul_left _ (hc b)
      _ = _ := by ring

private lemma two_moments {s : ℕ → ℕ} (hp : ∀ i, 0 < s i)
    (hc : ∀ i, s (i+1)^2 ≤ s i * s (i+2)) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    s a * s b ≤ s 1 * s (a+b-1) := by
  have aux (i j : ℕ) (h : i+1 ≤ j) : s (i+1) * s j ≤ s 1 * s (i+j) := by
    induction i generalizing j with
    | zero => simp
    | succ i ih =>
      exact (shift hp hc (by omega : i+1 ≤ j)).trans (by simpa only [Nat.succ_add, Nat.add_succ] using ih (j+1) (by omega))
  rcases le_total a b with hab | hba
  · simpa [Nat.sub_add_cancel ha, show a-1+b = a+b-1 by omega] using aux (a-1) b (by omega)
  · simpa [Nat.sub_add_cancel hb, show b-1+a = a+b-1 by omega,mul_comm (s b) (s a)] using aux (b-1) a (by omega)

/-- One specified collision splits a closed walk into two loops at `x`.
This estimate also covers odd loops and adjacent positions. -/
theorem loop_product (hd : ∀ x, 1 ≤ G.degree x) (x : V) {a b k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hs : a+b = 2*k) :
    walks G a x x * walks G b x x ≤ G.degree x * moment G (k-1) x := by
  have ev {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (he : i+j = k) :
      moment G i x * moment G j x ≤ G.degree x * moment G (k-1) x := by
    simpa only [he,moment_one] using two_moments (fun l ↦ moment_pos G hd l x) (fun l ↦ moment_convex G l x) hi hj
  by_cases ha1 : a = 1
  · simp [ha1,walks]
  by_cases hb1 : b = 1
  · simp [hb1,walks]
  let i := a/2
  let j := b/2
  by_cases h : a%2 = 0
  · have he := ev (i := i) (j := j) (by dsimp [i]; omega) (by dsimp [j]; omega) (by dsimp [i,j]; omega)
    simpa only [moment,show 2*i = a by dsimp [i]; omega,show 2*j = b by dsimp [j]; omega] using he
  · have h₁ : i+j+1 = k := by dsimp [i,j]; omega
    have hi : 0 < i := by dsimp [i]; omega
    have hj : 0 < j := by dsimp [j]; omega
    have h₂ := ev hi (Nat.succ_pos j) (by omega)
    have h₃ := ev (Nat.succ_pos i) hj (by omega)
    have h₄ : walks G a x x ^ 2 ≤ moment G i x * moment G (i+1) x := by
      simpa only [show i+(i+1) = a by dsimp [i]; omega] using walks_cs G i (i+1) x
    have h₅ : walks G b x x ^ 2 ≤ moment G j x * moment G (j+1) x := by
      simpa only [show j+(j+1) = b by dsimp [j]; omega] using walks_cs G j (j+1) x
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    calc
      _ = _ := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul h₄ h₅
      _ = (moment G i x * moment G (j+1) x) * (moment G (i+1) x * moment G j x) := by ring
      _ ≤ _ := Nat.mul_le_mul h₂ h₃
      _ = _ := (pow_two _).symm

/-- If the last ratio is small, log-convexity bounds the entire trace by a
geometric progression. -/
theorem total_le_of_last [Nonempty V] (hd : ∀ x, 1 ≤ G.degree x) {k M : ℕ}
    (hk : 0 < k) (hlast : total G k ≤ M * total G (k-1)) :
    total G k ≤ Fintype.card V * M ^ k := by
  let s := total G
  have hp (i) : 0 < s i := by
    have h : 1 ≤ total G i := by simpa using total_lower G hd i
    exact h
  have step (i : ℕ) (hi : i < k) : s (i+1) ≤ M * s i := by
    have h := shift hp (total_convex G) (by omega : i ≤ k-1)
    rw [Nat.sub_add_cancel hk] at h
    apply Nat.le_of_mul_le_mul_right _ (hp (k-1))
    exact h.trans (by simpa [s, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul_left (s i) hlast)
  have bound (i : ℕ) (hi : i ≤ k) : s i ≤ Fintype.card V * M ^ i := by
    induction i with
    | zero => simp [s,total]
    | succ i ih => exact (step i (by omega)).trans (by simpa [pow_succ,mul_left_comm,mul_assoc,mul_comm] using Nat.mul_le_mul_left M (ih (by omega)))
  exact bound k le_rfl

end Erdos571.Theta
