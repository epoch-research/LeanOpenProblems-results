import Submission.StarWire.RectBasic
import Submission.WireNumerics

/-! # Certificate at the interface between the rank and matching arguments

A box counts arms completely inside disjoint shores of the ordinary host. Its final
rank thresholds are in target, source order, so `lowArms` takes `s` first. -/

namespace Erdos713.WireCheap

open WireRect WireNumerics

/-- A certified arm-rich rectangle. `base` can be chosen in advance, independently of
host order (to absorb a fixed fraction in the later degree bin). -/
structure Supply {n : ℕ} (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) (base : ℝ) where
  disj : Disjoint A B
  F : Box
  Q : ℝ
  r : ℝ
  s : ℝ
  x : ℝ
  y : ℝ
  Ueq : F.U = A.card
  Veq : F.V = B.card
  dx : ∀ u ∈ A, (deg G.Adj B u : ℝ) ≤ F.dx
  dy : ∀ v ∈ B, (deg (tr G.Adj) A v : ℝ) ≤ F.dy
  many : F.P ≤ (lowArms G.Adj A B s r : ℝ)
  Qge : base ≤ Q
  Q16 : 16 ≤ Q
  Qhi : Q ≤ (n : ℝ) ^ (0.001 : ℝ)
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  cert : Cert F n Q r s x y

end Erdos713.WireCheap
