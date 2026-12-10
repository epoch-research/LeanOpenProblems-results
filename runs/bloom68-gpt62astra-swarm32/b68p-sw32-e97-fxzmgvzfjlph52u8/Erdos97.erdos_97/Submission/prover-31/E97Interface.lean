import FormalConjecturesUtil

/-! # Data for the four-distance counterexample

`Seed` prescribes incidences between pairs of indices. Perturbing the incidences
produces a `Model` with a different fill point for each outgoing edge; lifting
the model exactly to circles gives a `Factor`. The four distinct scales in
`FourFactors` preserve strict radial supports for products of sites. -/

namespace E97D

abbrev E97Label (n : ℕ) := Sum (Fin n) (Fin n × Fin 4)
abbrev anc {n : ℕ} (i : Fin n) : E97Label n := Sum.inl i
abbrev fil {n : ℕ} (i : Fin n) (s : Fin 4) : E97Label n := Sum.inr (i,s)

structure Seed (n : ℕ) where
  X : Fin n → ℝ
  g : Fin n → ℝ
  dst : Fin n → Fin 4 → Fin n
  Xinj : Function.Injective X
  dstinj : ∀ i, Function.Injective (dst i)
  no_loop : ∀ i s, dst i s ≠ i
  eq_polar : ∀ i s, g (dst i s) + g i = -(X (dst i s) * X i)

structure Model (n : ℕ) where
  c : ℝ
  hc : 0 < c
  x : E97Label n → ℝ
  H : E97Label n → ℝ
  V : Fin n → ℝ
  dst : Fin n → Fin 4 → Fin n
  support : ∀ a b, a ≠ b → |H b - H a| < (x b - x a)^2 / 2
  direct : ∀ i s, H (fil i s) = V i + (c / (2*(1+c))) * (x (fil i s) - x (anc i))^2
  inverse : ∀ i s, H (fil i s) = H (anc (dst i s)) - (1 / (2*(1+c))) * (x (fil i s) - x (anc (dst i s)))^2
  transv : ∀ i s, (c * (x (fil i s) - x (anc i)) + (x (fil i s) - x (anc (dst i s)))) ≠ 0

structure Factor (n : ℕ) (c : ℝ) (dst : Fin n → Fin 4 → Fin n) (eps : ℝ) where
  z : E97Label n → ℂ
  znear : ∀ a, ‖z a - 1‖ < eps
  zne : ∀ a, z a ≠ 0
  support : ∀ a b, a ≠ b → ((z b) / (z a)).re < 1
  R : Fin n → ℝ
  Rpos : ∀ i, 0 < R i
  direct : ∀ i s, ‖z (fil i s) + (c:ℂ) * z (anc i)‖ = R i
  inverse : ∀ i s, ‖z (fil i s) + (c:ℂ) * z (anc (dst i s))‖ = (1+c) * ‖z (fil i s)‖

structure FourFactors (n : ℕ) (c : ℝ) (dst : Fin n → Fin 4 → Fin n) where
  f : Fin 4 → Factor n c dst 1
  support : ∀ a b : Fin 4 → E97Label n, a ≠ b →
    (((∏ j, (f j).z (b j)) / (∏ j, (f j).z (a j)) : ℂ)).re < 1
  crosspos : ∀ a b : Fin 4 → E97Label n,
    0 < (((∏ j, (f j).z (b j)) / (∏ j, (f j).z (a j)) : ℂ)).re

end E97D
