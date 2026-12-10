import FormalConjecturesUtil

/-! Common data for a finite, two-bank unit-distance construction. -/

namespace Erdos97.Counter

abbrev I := Fin 8
abbrev Edge := {p : I × I // p.1 < p.2}
abbrev lo (e : Edge) : I := e.val.1
abbrev hi (e : Edge) : I := e.val.2
abbrev Label := Sum I Edge
abbrev Occ := Label × ℝ

def Incident (i : I) (e : Edge) : Prop := i = lo e ∨ i = hi e

def z (i : I) : ℕ := 1024 ^ i.val

def digit : Label → I → ℕ
  | .inl i, j => if j = i then 1 else 0
  | .inr e, j => if j = lo e ∨ j = hi e then 1 else 0

def S : Label → ℕ
  | .inl i => z i
  | .inr e => z (lo e) + z (hi e)

def Q : Label → ℕ
  | .inl i => (z i)^2
  | .inr e => (z (lo e))^2 + (z (hi e))^2

noncomputable def u : ℝ := 1 / 2^320
noncomputable def err : ℝ := 1 / 2^32
noncomputable def baseRad : Label → ℝ := Sum.elim (fun _ => 3/4) (fun _ => 1/4)
noncomputable def corr : Label → ℝ := Sum.elim (fun _ => -(3/32)) (fun _ => 3/32)
def rich : Label → Bool := Sum.elim (fun _ => true) (fun _ => false)

/-- Base radii and folded polar angles. An edge label is on the opposite bank
from its two vertex labels. -/
structure Seed where
  rad : Label → ℝ
  ang : Label → ℝ
  rad_gt : ∀ l, 6/25 < rad l
  bar : ∀ i e, Incident i e →
    rad (.inr e)^2 + rad (.inl i)^2 + 2 * rad (.inr e) * rad (.inl i) *
      Real.cos (ang (.inr e) - ang (.inl i)) = 1
  apart : ∀ i e, Incident i e → ang (.inr e) ≠ ang (.inl i)
  ang_est : ∀ l, |ang l / u - (S l : ℝ)| < err
  rad_est : ∀ l, |(rad l - baseRad l) / u^2 - corr l * (Q l : ℝ)| < err

/-- Digits of the leading term in a rotated bearing. Odd digits recover
precisely the one or two indices in the active label. -/
def HasDigits (p : Occ) : Prop := ∃ d : I → ℕ,
  (∀ j, d j ≤ 57 ∧ d j % 2 = digit p.1 j) ∧
  |p.2 / u - (↑(∑ j, d j * z j) : ℝ)| < 114 * err

def Fwd (s : Seed) (p q : Occ) : Prop := ∃ i e,
  p.1 = .inl i ∧ q.1 = .inr e ∧ Incident i e ∧
    (q.2 - p.2 = s.ang (.inr e) - s.ang (.inl i) ∨
     q.2 - p.2 = -(s.ang (.inr e) - s.ang (.inl i)))

def Linked (s : Seed) (p q : Occ) : Prop := Fwd s p q ∨ Fwd s q p

structure Stock (s : Seed) where
  pts : Finset Occ
  nonempty : pts.Nonempty
  digits : ∀ p ∈ pts, HasDigits p
  four : ∀ p ∈ pts, ∃ f : Fin 4 → Occ, Function.Injective f ∧
    ∀ i, f i ∈ pts ∧ Linked s p (f i)

end Erdos97.Counter
