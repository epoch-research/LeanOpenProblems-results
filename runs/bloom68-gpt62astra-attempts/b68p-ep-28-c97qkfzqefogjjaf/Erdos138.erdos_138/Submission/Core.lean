import FormalConjecturesUtil

/-! # The quotient hash, digit energy, and coloring tests

Along a single progression, the energy on each fiber of `label` satisfies a
quadratic law in the progression index. A test word assigns a key to each
retained site, and `none` to each omitted site. The three words `small`, `med`,
and `big` use successively more information about an integer: its label alone,
its label and reduced energy, and its label and exact energy.
-/

namespace E138

/-- A reduced weighted hash of the successive quotients. -/
def label (r T b m : ℕ) : ℕ :=
  (∑ i ∈ Finset.range r, b^i * (m / T^i)) % b^r

def energy (r T m : ℕ) : ℕ := ∑ i ∈ Finset.range r, ((m / T^i) % T)^2

def coefBound (k r T : ℕ) := (k+r+T+2)^8

/-- Integer quadratic law on every label fiber, with common curvature. -/
structure Law {k : ℕ} (r T : ℕ) (y e : Fin k → ℕ) where
  h : ℕ
  C : ℕ
  hpos : 0 < h
  hle : h ≤ k
  cpos : 0 < C
  cle : C ≤ (r+1)*(T+1)^2
  B : ℕ → ℤ
  D : ℕ → ℤ
  bbound : ∀ v, (B v).natAbs ≤ coefBound k r T
  dbound : ∀ v, (D v).natAbs ≤ coefBound k r T
  eqn : ∀ i : Fin k, (h : ℤ)^2 * e i = (C : ℤ)*(i.val : ℤ)^2 + B (y i)*i.val + D (y i)

abbrev Word (κ : Type*) (k : ℕ) := Fin k → Option κ

def mass {κ : Type*} {k : ℕ} (w : Word κ k) := (Finset.univ.filter fun i => (w i).isSome).card

def count {κ : Type*} [DecidableEq κ] {k : ℕ} (w : Word κ k) (v : κ) :=
  (Finset.univ.filter fun i => w i = some v).card

def hits {κ : Type*} {k : ℕ} (w : Word κ k) (bit : κ → Bool) (c : Bool) :=
  (Finset.univ.filter fun i => (w i).map bit == some c).card

def freq {k : ℕ} (y : Fin k → ℕ) (v : ℕ) := (Finset.univ.filter fun i => y i = v).card

def small {k : ℕ} (l : ℕ) (y : Fin k → ℕ) : Word ℕ k := fun i =>
  if freq y (y i) ≤ l then some (y i) else none

def med {k : ℕ} (l u : ℕ) (P : ℕ → ℕ) (C : ℕ) (y e : Fin k → ℕ) : Word (ℕ × ℕ) k := fun i =>
  if l < freq y (y i) ∧ freq y (y i) ≤ u ∧ ¬ P (y i) ∣ C then some (y i, e i % P (y i)) else none

def big {k : ℕ} (u : ℕ) (y e : Fin k → ℕ) : Word (ℕ × ℕ) k := fun i =>
  if u < freq y (y i) then some (y i, e i) else none

def residue {k : ℕ} (P : ℕ → ℕ) (C : ℕ) (y e : Fin k → ℕ) : Word (ℕ × ℕ) k := fun i =>
  if ¬ P (y i) ∣ C then some (y i, e i % P (y i)) else none

def exactWord {k : ℕ} (y e : Fin k → ℕ) : Word (ℕ × ℕ) k := fun i => some (y i, e i)

end E138
