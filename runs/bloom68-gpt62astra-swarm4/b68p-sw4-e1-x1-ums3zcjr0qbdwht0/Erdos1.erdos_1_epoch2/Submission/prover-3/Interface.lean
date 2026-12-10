import FormalConjecturesUtil
namespace E1
/-- DAG states `0,…,n-1`; primary always `i+1` (so n=reject), alternative `alt i` is another later state, n (reject), or n+1 (accept). Last alternative must be n+1. `q` is rejection probability. -/
structure Graph (H : ℕ) where
  n : ℕ
  hn : 0 < n
  alt : ℕ → ℕ
  h_alt : ∀ i < n, i + 1 < alt i ∧ alt i ≤ n + 1
  lvl : ℕ → ℤ
  h : ℕ → ℤ
  start : lvl 0 = 0
  small : ∀ i < n, |h i| ≤ 1
  pri : ∀ i, i + 1 < n → lvl (i+1) = lvl i + h i
  side : ∀ i < n, alt i < n → lvl (alt i) = lvl i - h i
  good : ∀ i < n, alt i = n+1 → (H : ℤ) ≤ |lvl i - h i|
  q : ℕ → ℚ
  q_rej : q n = 1
  q_acc : q (n+1) = 0
  recur : ∀ i < n, 2 * q i = q (i+1) + q (alt i)
  q0 : q 0 ≤ 3 / 4

/-- Inner alias block; rogue plus n DAG digits, raw residues `u`, additive integer drift digits `h`. Sign pattern may be 0 or long drift. -/
structure Inner (H : ℕ) where
  m : ℕ
  D : ℕ
  hD : 0 < D
  gain : 8 * D ≤ 7 * 2^m
  u : Fin m → ℤ
  h : Fin m → ℤ
  ub : ∀ i, |u i| ≤ 2 * (D : ℤ)
  hb : ∀ i, |h i| ≤ 1
  large_of_dvd : ∀ δ : Fin m → ℤ, (∀ i, |δ i| ≤ 1) →
    (D : ℤ) ∣ ∑ i, δ i * u i → (∀ i, δ i = 0) ∨ (H : ℤ) ≤ |∑ i, δ i * h i|
end E1
