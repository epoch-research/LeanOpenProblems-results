import Submission.E66Calendar
import Submission.E66Site

/-! # Local arithmetic and slow bills for ordered rows

The fixed-field grid and the size estimates in this interface mention only the physical
schedule, prime and denominator. In particular no probability, solution counts or graph
certificates are fields. -/
noncomputable section
namespace E66PhysicalPay
open E66Layout E66Calendar Filter

abbrev wrap (P : SitePlan) (b : ℕ) := (1 + 2^b / (P.guard b * P.prime b)) * P.guard b
abbrev slope (P : SitePlan) (e : Link) (i : ℕ) := (P.denom e i : ZMod (P.prime e.bits))

/-- Only indices of physical old links must lie in the private grid. The tagged
coefficients stay the same throughout the entire lifetime of a native bit width. -/
structure Grid (P : SitePlan) where
  pitch : ℕ → ℕ
  axes : ∀ s {w i j}, atom w i j ∈ (P.layout s).links → i < pitch w ∧ j < pitch w
  unit : ∀ e i, slope P e i ≠ 0
  nonopp : ∀ e i j, slope P e i + slope P e j ≠ 0
  moved : ∀ s t w k (x y : Fin k → ℕ) (π : Equiv.Perm (Fin k)) (i j : ℕ),
    i < P.tagMod s → j < P.tagMod t → Function.Injective x → Function.Injective y →
    (∀ v, x v < pitch w ∧ y v < pitch w) → (∃ v, π v ≠ v) → k ≤ pitch w →
    (∀ v, atom w (x v) (y v) ∈ (P.layout s).links) →
    (∀ v, atom w (x v) (y (π v)) ∈ (P.layout t).links) →
    (∏ v, slope P (atom w (x v) (y (π v))) j) ≠ (-1 : ZMod (P.prime w))^k * ∏ v, slope P (atom w (x v) (y v)) i

/-- All caps indexed by ordinary target-dyadic precision, except `tags` indexed by
*round*, which is needed before summing old exposures from different eras. -/
structure Bill where
  m : ℕ → ℕ
  b : ℕ → ℕ
  u : ℕ → ℕ
  p : ℕ → ℕ
  tags : ℕ → ℕ

abbrev Window (k x : ℕ) := 2^(k/4) ≤ x ∧ x < 2^(k+1)

structure AtSite (P : SitePlan) (C : Shape) (f : Bill) (k x : ℕ) : Prop where
  tag : P.tagMod (P.era x) ≤ f.m k
  base : wrap P (C.w (C.roundOf (P.era x))) ≤ f.u k
  out : wrap P (C.w (C.roundOf (P.era x)+1)) ≤ f.u k
  raw : (2*f.u k)^(26*(P.layout (P.era x)).links.card+1) ≤ f.b k
  enough : 12 ≤ (P.layout (P.era x)).links.card
  primes : ∀ e∈(P.layout (P.era x)).links, 2^(e.bits/2) ≤ P.prime e.bits ∧ P.prime e.bits ≤ 2^e.bits

structure Paid (P : SitePlan) (C : Shape) (f : Bill) : Prop where
  tag_pos : ∀ t, 0 < P.tagMod t
  tag_round : ∀ t, P.tagMod t ≤ f.tags (C.roundOf t)
  tag_poly : ∀ᶠ r : ℕ in atTop, f.tags r ≤ r+1
  cost : ∀ᶠ k : ℕ in atTop, (f.m k+1)*(f.b k+1)*((f.u k)^12+1)*(f.p k+1) ≤ k.log2+1
  count : ∀ᶠ k : ℕ in atTop, ∀ r ≤ k.log2, C.count r ≤ f.p k
  sites : ∀ᶠ k : ℕ in atTop, ∀ x, Window k x → AtSite P C f k x

end E66PhysicalPay
