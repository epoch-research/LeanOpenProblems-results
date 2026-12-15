import Mathlib

/-!
# Separator recursion arithmetic for Erdős 184

This file formalizes only the arithmetic used in the separator/peeling
recursion of `HierarchyRouter184Research.md`. It does not formalize the graph
splits, the bipartite partition theorem, the router, or Erdős 184. In
particular it does not import or use either unfinished theorem in Spec.lean.

A `Trace k n mass splits separators` is an abstract finite recursion whose
initial order is `n`. A peel charges the deleted vertices, a split with a
separator of order `p < k` duplicates those `p` vertices, and every leaf
charges its order. The construction permits arbitrary leaves, so it covers
both small leaves and exceptional cores. The proved conclusions are the
exact identity `mass = n + separators`, the split-potential bound, and the
combined linear bound `mass ≤ k * n` for `k ≥ 1`.
-/

namespace Erdos184.HierarchyPotential

/-- A separator split consumes at least one unit of `max (n-k) 0`. -/
theorem separator_potential_drop (k p a b : ℕ)
    (hp : p < k) (ha : 0 < a) (hb : 0 < b) (hbig : k < a + b + p) :
    (a + p - k) + (b + p - k) + 1 ≤ (a + b + p - k) := by
  omega

/-- Peeling vertices never increases the same truncated potential. -/
theorem peel_potential_monotone (n a k : ℕ) :
    (n - a) - k ≤ n - k := by
  omega

/-- Finite abstract separator/peeling recursion, with combined charged mass. -/
inductive Trace (k : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  /-- A terminal graph contributes all its vertices to the leaf mass. -/
  | leaf (n : ℕ) : Trace k n n 0 0
  /-- Deleting `a` vertices charges `a` and keeps the remaining recursion. -/
  | peel {n a m s q : ℕ} (ha : a ≤ n) (tail : Trace k (n - a) m s q) :
      Trace k n (a + m) s q
  /-- The two children overlap exactly on a separator of order `p`. -/
  | split {a b p m₁ m₂ s₁ s₂ q₁ q₂ : ℕ}
      (ha : 0 < a) (hb : 0 < b) (hp : p < k) (hbig : k < a + b + p)
      (left : Trace k (a + p) m₁ s₁ q₁)
      (right : Trace k (b + p) m₂ s₂ q₂) :
      Trace k (a + b + p) (m₁ + m₂) (s₁ + s₂ + 1) (q₁ + q₂ + p)

/-- The peeled mass plus all terminal orders equals initial order plus
all duplicated separator orders. -/
theorem trace_mass_identity {k n m s q : ℕ} (h : Trace k n m s q) :
    m = n + q := by
  induction h with
  | leaf n => simp
  | peel ha tail ih => omega
  | split ha hb hp hbig left right ih₁ ih₂ => omega

/-- Every split consumes at least one unit of initial potential. -/
theorem trace_split_bound {k n m s q : ℕ} (h : Trace k n m s q) :
    s ≤ n - k := by
  induction h with
  | leaf n => omega
  | peel ha tail ih => omega
  | @split a b p m₁ m₂ s₁ s₂ q₁ q₂ ha hb hp hbig left right ih₁ ih₂ =>
      have hdrop := separator_potential_drop k p a b hp ha hb hbig
      omega

/-- The total separator order is at most `(k-1)` times the split count. -/
theorem trace_separator_bound {k n m s q : ℕ} (h : Trace k n m s q) :
    q ≤ (k - 1) * s := by
  induction h with
  | leaf n => simp
  | peel ha tail ih => exact ih
  | @split a b p m₁ m₂ s₁ s₂ q₁ q₂ ha hb hp hbig left right ih₁ ih₂ =>
      have hp' : p ≤ k - 1 := by omega
      calc
        q₁ + q₂ + p ≤ (k - 1) * s₁ + (k - 1) * s₂ + (k - 1) :=
          Nat.add_le_add (Nat.add_le_add ih₁ ih₂) hp'
        _ = (k - 1) * (s₁ + s₂ + 1) := by ring

/-- Sharp aggregate mass expression in terms of initial potential. -/
theorem trace_mass_bound {k n m s q : ℕ} (h : Trace k n m s q) :
    m ≤ n + (k - 1) * (n - k) := by
  have hm := trace_mass_identity h
  have hs := trace_split_bound h
  have hq := trace_separator_bound h
  calc
    m = n + q := hm
    _ ≤ n + (k - 1) * s := Nat.add_le_add_left hq n
    _ ≤ n + (k - 1) * (n - k) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (k - 1) hs) n

/-- All peeled and leaf vertex mass is at most `k` times the original order. -/
theorem trace_mass_bound_linear {k n m s q : ℕ} (hk : 1 ≤ k)
    (h : Trace k n m s q) : m ≤ k * n := by
  have hmul : (k - 1) * (n - k) ≤ (k - 1) * n :=
    Nat.mul_le_mul_left (k - 1) (Nat.sub_le n k)
  have hk' : (k - 1) + 1 = k := Nat.sub_add_cancel hk
  calc
    m ≤ n + (k - 1) * (n - k) := trace_mass_bound h
    _ ≤ n + (k - 1) * n := Nat.add_le_add_left hmul n
    _ = ((k - 1) + 1) * n := by ring
    _ = k * n := by rw [hk']

end Erdos184.HierarchyPotential
