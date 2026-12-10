import Submission.Erdos713.RouteGood
import Submission.Erdos713.MatesAfterTraces
import Submission.Erdos713.LinkSupport

/-! # Finite analytic data for a simultaneous routed copy -/

namespace E713

namespace NativeSpec
open Pattern

abbrev len (t : ℕ) := (8*t)/5 + 1
abbrev cores (F : Pattern) (k : ℕ) := Fintype.card (Core F k)
abbrev roles (F : Pattern) := Fintype.card F.Role
abbrev u (k : ℕ) := 4*k
abbrev v (k q : ℕ) := k*(4*q)
noncomputable abbrev me (k q J n : ℕ) (C : ℝ) : ℝ := ((v k q : ℝ)*J/n)*C
noncomputable abbrev mm (q J n : ℕ) : ℝ := ((2*q : ℕ) : ℝ)*J/n
abbrev used (F : Pattern) (k t q : ℕ) := PPath.markCap F k q (len t)
end NativeSpec

open Finset PPath NativeSpec RoleMate
open scoped BigOperators Classical

/-- The weights in `raw` have **not** been multiplied by the number of ports and need not be
supported on `Good`. The sole lower mass bound is on their clean part; all upper bounds may be
proved before cleaning. `q` is the common raw book size, for testers and for controller mates. -/
structure NativeData (F : Pattern) (k t : ℕ) {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (ι : V ↪ W) (G : SimpleGraph W) [DecidableRel G.Adj] where
  q : ℕ
  s : ℕ
  K : ℕ
  H : ℕ
  J : ℕ
  D : ℕ
  Δ : ℝ
  p : ℝ
  C : ℝ
  γ : ℝ
  δ : ℝ
  c : ℝ
  m : ℝ
  N : V → Finset W
  ctl : V → W → Finset W
  pin : V → V → Finset W
  near : W → Finset V
  raw : V → V → Trace k V → ℝ
  free : LinkFree G s
  qgate : 2*(t+1)+1 + cores F k ≤ q
  qrole : len t + cores F k ≤ q
  Δpos : 0 < Δ
  pnonneg : 0 ≤ p
  Cpos : 0 < C
  γnonneg : 0 ≤ γ
  δpos : 0 < δ
  cnonneg : 0 ≤ c
  mnonneg : 0 ≤ m
  ambN : ∀ x, N x ⊆ G.neighborFinset (ι x)
  deg : ∀ x, ((N x).card : ℝ) ≤ Δ
  ctlWidth : ∀ x z, z ∈ N x → (ctl x z).card ≤ 2*q
  ctlCert : ∀ x z, z ∈ N x → ∃ e : LinkConfig G q (ι x) z, e.supportList ⊆ ctl x z
  pinWidth : ∀ x y, (pin x y).card ≤ 2*q
  nearWidth : ∀ w, (near w).card ≤ J
  dangerWidth : ∀ x, (danger near x).card ≤ D
  light : ∀ x w, x ∉ near w → ((G.neighborFinset (ι x)) ∩ (G.neighborFinset w)).card ≤ H
  wired : ∀ a b r, 0 < raw a b r → Wired ι G a b r
  testerCert : ∀ a b r, 0 < raw a b r → ∀ j (side : Bool),
    ∃ e : LinkConfig G q (ι (locals r (j,.center))) (ι (locals r (j,.wing side))),
      e.supportList ⊆ pin (locals r (j,.center)) (locals r (j,.wing side))
  nonneg : ∀ a b r, 0 ≤ raw a b r
  total : ∀ a b, (∑ r, raw a b r) ≤ C / Fintype.card V
  clean : p ≤ 𝔼 a, 𝔼 b, (Fintype.card V : ℝ)*evMass (raw a b) (Good pin near a b)
  hitCore : ∀ a b z, evMass (raw a b) (fun r ↦ z ∈ coreSet r) ≤ c / Fintype.card V
  hitMark : ∀ a b w, a ∉ near w → b ∉ near w →
    evMass (raw a b) (fun r ↦ w ∈ markSet pin r) ≤ m / Fintype.card V
  gap : γ + (roles F : ℝ)^2 / (Fintype.card V : ℝ) +
      ((F.edgeCount : ℝ)*(roles F : ℝ)*me k q J (Fintype.card V) C +
        (roles F : ℝ)^2*mm q J (Fintype.card V))/δ < (p/C)^((F.leftSize*F.rightSize)*F.edgeCount)
  traceRoom : ((roles F : ℝ) + F.edgeCount*(u k : ℝ))*c + F.edgeCount*(v k q : ℝ)*m +
      (roles F : ℝ)*δ < γ*C
  reserve : used F k t q + roles F*D + cores F k + 2*q ≤ K
  mateRoom : ∀ x, roles F*⌊δ*Δ⌋₊ + used F k t q*(1+2*s*(K+1)) +
      used F k t q*H + cores F k + used F k t q < (N x).card

end E713
