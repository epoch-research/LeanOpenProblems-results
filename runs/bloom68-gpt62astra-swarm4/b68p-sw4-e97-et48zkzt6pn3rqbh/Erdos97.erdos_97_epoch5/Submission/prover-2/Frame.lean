import FormalConjecturesUtil

/-!
# Finite incidence data for the construction

A slot has four different facets (colors). Each carries a pair of weights `(X,H)`:
deleting the missing digit subtracts `a` from `X` and `a²` from `H`. The two gap
conditions ensure strict radial exposure between sites of different types.

A frame indexes sites on two opposite caps. Moving from an omission word to a
full word adds exactly one incident slot-color pair. Its angular contribution
will be chosen so this move has Euclidean length one. The balance identities
control the first derivative of the total angle for each type of word.
-/

namespace E97

structure Palette where
  T : Type
  C : Type
  [ft : Fintype T]
  [fc : Fintype C]
  fac : T → Fin 4 ↪ C
  hole : T
  base : T → Fin 4
  enough : ∀ c : C, ∃ a : Fin 3 → T, Function.Injective a ∧
    ∀ i, a i ≠ hole ∧ fac (a i) (base (a i)) = c
  xt : T → ℝ
  xc : C → ℝ
  ht : T → ℝ
  hc : C → ℝ
  inyt : Function.Injective ht
  inyc : Function.Injective hc
  gapt : ∀ u v, u ≠ v → |ht u - ht v| < 2 * (xt u - xt v)^2
  gapc : ∀ u v, u ≠ v → |hc u - hc v| < 2 * (xc u - xc v)^2
  step : ∀ t i, ht t - hc (fac t i) = (xt t - xc (fac t i))^2

attribute [instance] Palette.ft Palette.fc

structure Frame (A : Palette) where
  P : Type
  Q : Type
  [fp : Fintype P]
  [fq : Fintype Q]
  seed : Q
  c : P → A.C
  t : Q → A.T
  wp : P → Multiset (A.T × A.C)
  wq : Q → Multiset (A.T × A.C)
  D : ℝ
  balP : ∀ p, ((wp p).map (fun e => A.xt e.1 - A.xc e.2)).sum = D - A.xc (c p)
  balQ : ∀ q, ((wq q).map (fun e => A.xt e.1 - A.xc e.2)).sum = D - A.xt (t q)
  nearP : ∀ p, ∃ a : Fin 4 → Q, Function.Injective (t ∘ a) ∧ ∀ i,
    (∃ j, A.fac (t (a i)) j = c p) ∧ wp p = (t (a i), c p) ::ₘ wq (a i)
  nearQ : ∀ q, ∃ a : Fin 4 → P, Function.Injective (c ∘ a) ∧ ∀ i,
    (∃ j, A.fac (t q) j = c (a i)) ∧ wp (a i) = (t q, c (a i)) ::ₘ wq q

attribute [instance] Frame.fp Frame.fq

end E97
