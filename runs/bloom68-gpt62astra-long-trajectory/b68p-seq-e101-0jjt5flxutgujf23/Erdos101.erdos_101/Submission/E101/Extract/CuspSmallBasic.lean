import Mathlib
import Submission.E101.Extract.CuspInfoGap

/-!
# Small-arity two-bank boards

Physical names in each bank are indexed by `Fin N` (unused names are welcome).
Both roles in a bank use this same alphabet: the same wire can be low-slope on
one row and high-slope on another. The two banks need not share wires or use
related enumerations. Coordinates can live in any linearly ordered field;
probabilities and information in `CuspInfo` always live in ℝ.
-/

namespace E101.CuspSmall

open E101.CuspInfo

abbrev Names (ρ : Type*) (N : ℕ) := Bool → ρ → Fin N

structure Bank (ρ K : Type*) (N : ℕ) where
  name : Names ρ N
  offset : Fin N → K
  slope : Fin N → K

variable {ρ K : Type*} {N : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Bank.eval (B : Bank ρ K N) (l : Fin N) (t : K) := B.offset l + B.slope l * t

structure Bank.Fits (B : Bank ρ K N) (s : Finset ρ) (t z : ρ → K) (w : K) : Prop where
  nonneg : 0 ≤ w
  bound : ∀ l, |B.slope l| ≤ w
  incident : ∀ r ∈ s, ∀ i, z r = B.eval (B.name i r) (t r)
  sorted : ∀ r ∈ s, B.slope (B.name false r) < B.slope (B.name true r)

omit [IsStrictOrderedRing K] in
lemma Bank.Fits.mono {B : Bank ρ K N} {s s' : Finset ρ} {t z : ρ → K} {w : K}
    (h : B.Fits s t z w) (hs : s' ⊆ s) : B.Fits s' t z w :=
  ⟨h.nonneg, h.bound, fun r hr => h.incident r (hs hr), fun r hr => h.sorted r (hs hr)⟩

/-- The actual geometric input. Distinct rows have distinct points. Pair
injectivity concerns labels on *rows*, not arbitrary candidate pairs. -/
structure Board (ρ K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (N : ℕ) where
  rows : Finset ρ
  x : ρ → K
  y : ρ → K
  H : Bank ρ K N
  V : Bank ρ K N
  u : K
  v : K
  horizontal : H.Fits rows x y u
  vertical : V.Fits rows y x v
  points : Set.InjOn (joint x y) rows
  injH : Set.InjOn (joint (H.name false) (H.name true)) rows
  injV : Set.InjOn (joint (V.name false) (V.name true)) rows
  cross : ∀ i j, Set.InjOn (joint (H.name i) (V.name j)) rows

/-- Local interface between geometry and the tree. `height` is measured on the
*receiving* bank. Both sending names give the same bit using a single partition
of physical labels, including labels unused on these rows. -/
structure Ordered (K : Type*) [LT K] (s : Finset ρ) (recv send : Names ρ N)
    (T : ρ → Bool) : Prop where
  nonempty : ∀ b, (fiber s T b).Nonempty
  partition : ∃ bit : Fin N → Bool, ∀ i r, r ∈ s → T r = bit (send i r)
  order : ∃ height : Fin N → K,
    (∀ r ∈ fiber s T false, height (recv false r) < height (recv true r)) ∧
    (∀ r ∈ fiber s T true, height (recv true r) < height (recv false r))

end E101.CuspSmall
