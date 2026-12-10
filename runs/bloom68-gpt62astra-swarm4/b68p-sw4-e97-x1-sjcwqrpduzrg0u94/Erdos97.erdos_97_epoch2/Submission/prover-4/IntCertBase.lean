import Submission.CorePoly

/-! # Integer certificate for the 337-dimensional Newton box: sparse dot products

`value l e` is the coefficient of row `e` in the sparse column `l`, adding
entries if the row occurs more than once. Thus the dense-to-sparse identity
requires neither a `Nodup` side condition nor a trusted sparsity pattern.
-/

namespace E97Core
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem fI_bound : ∀ e : Row, |fI e| * 2^500 ≤ D*K^2 := by decide +kernel
theorem centerI_bound : ∀ r : Row, |centerI r| < K := by decide +kernel

namespace IntCert

def value : List (Row × ℤ) → Row → ℤ
  | [], _ => 0
  | p :: l, e => (if e = p.1 then p.2 else 0) + value l e

def dot (b : Row → ℤ) : List (Row × ℤ) → ℤ
  | [] => 0
  | p :: l => b p.1 * p.2 + dot b l

theorem sum_value (b : Row → ℤ) (l : List (Row × ℤ)) :
    (∑ e : Row, b e * value l e) = dot b l := by
  induction l with
  | nil => simp [value, dot]
  | cons p l ih => simp [value, dot, mul_add, Finset.sum_add_distrib, ih, mul_ite]

/-- A 16-wide table keeps the list spines traversed by kernel reduction short. -/
def fetch {α : Type} (t : Array (Array α)) (i : ℕ) (d : α) : α :=
  ((t.toList[i/16]?).getD #[]).toList[i%16]?.getD d

theorem value_zero (l : List (Row × ℤ)) (e : Row) (h : e ∉ l.map Prod.fst) : value l e = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hn : e ≠ p.1 ∧ e ∉ l.map Prod.fst := by simpa only [List.map_cons, List.mem_cons,
      not_or] using h
    simp [value, hn.1, ih hn.2]

/-- These four slots contain the support of `jI e`. Including `iy 0` is harmless. -/
def slots (e : Row) : List Row := [ix (ei e), iy (ei e), ix (ej e), iy (ej e)]

theorem jI_zero (e a : Row) (h : a ∉ slots e) : jI e a = 0 := by
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [jI, h.1, h.2.1, h.2.2.1, h.2.2.2]

end IntCert
end E97Core
