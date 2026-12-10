import FormalConjecturesUtil

/-! Expansion of a finite transfer-matrix recurrence as a sum over state paths. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Path
open Finset
variable {B K : Type*} [Fintype B] [CommSemiring K]

/-- Append one step to a path, and reindex the resulting sum. -/
theorem sum_snoc {n : ℕ} (g : (Fin (n+1) → B) → K) :
    ∑ z, g z = ∑ z : Fin n → B, ∑ d : B, g (Fin.snoc z d) := by
  classical
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) ↦ B)).sum_comp g, Fintype.sum_prod_type, sum_comm]
  rfl

/-- Given the incoming state `c` and the sequence `z` of post-step states, `inc c z s`
is the state just before step `s`. -/
def inc {n : ℕ} (c : B) (z : Fin n → B) (s : Fin n) : B := Fin.cons (α:=fun _ ↦ B) c z s.castSucc

/-- Terminal-weighted expansion of a finite-state recurrence in a commutative semiring. -/
theorem sum_rec_weight_lt (f : ℕ → B → K) (M : ℕ → B → B → K)
    (n : ℕ) (hf : ∀ k < n, ∀ d, f (k+1) d = ∑ e, f k e * M k e d) (V : B → K) :
    ∑ d, f n d * V d =
      ∑ c, ∑ z : Fin n → B, f 0 c * (∏ s : Fin n, M s (inc c z s) (z s)) * V (Fin.cons (α:=fun _ ↦ B) c z (Fin.last n)) := by
  classical
  induction n generalizing V with
  | zero => simp [Fin.last_zero]
  | succ n ih =>
    calc ∑ d, f (n+1) d * V d = ∑ d, ∑ e, f n e * (M n e d * V d) := by
           simp_rw [hf n (Nat.lt_succ_self n), sum_mul, mul_assoc]
      _ = ∑ e, f n e * (∑ d, M n e d * V d) := by rw [sum_comm]; simp_rw [mul_sum]
      _ = ∑ c, ∑ z : Fin n → B, f 0 c * (∏ s : Fin n, M s (inc c z s) (z s)) *
            (∑ d, M n (Fin.cons (α:=fun _ ↦ B) c z (Fin.last n)) d * V d) := ih (fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)) _
      _ = _ := by
        apply sum_congr rfl
        intro c _
        rw [sum_snoc (n:=n)]
        simp [inc, Fin.prod_univ_castSucc, Fin.cons_snoc_eq_snoc_cons, mul_sum, mul_assoc]

/-- Unbounded recurrence version. -/
theorem sum_rec_weight (f : ℕ → B → K) (M : ℕ → B → B → K)
    (hf : ∀ n d, f (n+1) d = ∑ e, f n e * M n e d) (n : ℕ) (V : B → K) :
    ∑ d, f n d * V d =
      ∑ c, ∑ z : Fin n → B, f 0 c * (∏ s : Fin n, M s (inc c z s) (z s)) *
        V (Fin.cons (α:=fun _ ↦ B) c z (Fin.last n)) :=
  sum_rec_weight_lt f M n (fun k _ ↦ hf k) V

/-- Expansion of the row sum (free terminal state). -/
theorem sum_rec (f : ℕ → B → K) (M : ℕ → B → B → K)
    (hf : ∀ n d, f (n+1) d = ∑ e, f n e * M n e d) (n : ℕ) :
    ∑ d, f n d = ∑ c, ∑ z : Fin n → B, f 0 c * ∏ s : Fin n, M s (inc c z s) (z s) := by
  simpa using sum_rec_weight f M hf n (fun _ ↦ 1)

end E66.Path
