import Mathlib

/-!
# Stopped binary flow trees

`k` enters the root. At an internal vertex with input `k`, the variable `s`
chooses the left flow, so the right flow is `k-s`. There is one rational
output (deviation from a fair split) per internal vertex. The last linear
functional also uses the total flow reaching a successful leaf.
-/

namespace Erdos1.TreeFlow
open Matrix

inductive Tree
  | leaf (ok : Bool)
  | fork (left right : Tree)

/-- Index of the internal split variables of a tree. -/
def Tree.I : Tree → Type
  | .leaf _ => Empty
  | .fork l r => Unit ⊕ (l.I ⊕ r.I)

instance instFintypeI : (t : Tree) → Fintype t.I
  | .leaf _ => inferInstanceAs (Fintype Empty)
  | .fork l r => @instFintypeSum _ _ inferInstance
      (@instFintypeSum _ _ (instFintypeI l) (instFintypeI r))

noncomputable instance (t : Tree) : DecidableEq t.I := Classical.decEq _

abbrev Tree.S (t : Tree) := Unit ⊕ t.I

/-- Probability of success under independent fair splits. -/
def Tree.prob : Tree → ℚ
  | .leaf ok => if ok then 1 else 0
  | .fork l r => (l.prob + r.prob) / 2

/-- Deviations from equal splitting at the internal vertices. -/
def Tree.dev : (t : Tree) → ℚ → (t.I → ℚ) → t.I → ℚ
  | .leaf _, _, _, i => nomatch i
  | .fork l r, k, z, i =>
    let s := z (.inl ())
    match i with
    | .inl _ => s - k / 2
    | .inr (.inl j) => l.dev s (fun a => z (.inr (.inl a))) j
    | .inr (.inr j) => r.dev (k-s) (fun a => z (.inr (.inr a))) j

/-- Total signed flow arriving at successful leaves. -/
def Tree.success : (t : Tree) → ℚ → (t.I → ℚ) → ℚ
  | .leaf ok, k, _ => if ok then k else 0
  | .fork l r, k, z =>
    let s := z (.inl ())
    l.success s (fun a => z (.inr (.inl a))) +
      r.success (k-s) (fun a => z (.inr (.inr a)))

/-- Square chart in root/splits coordinates: star output first, then deviations. -/
def Tree.output (t : Tree) (v : t.S → ℚ) : t.S → ℚ :=
  let k := v (.inl ())
  let z := fun i => v (.inr i)
  Sum.elim (fun _ => k - t.success k z / 2) (t.dev k z)

/-- Every nonzero input strictly short in the chart has a specified absolute height. -/
def LocalHeight (t : Tree) (r : ℕ) : Prop :=
  ∀ (k : ℤ) (z : t.I → ℤ), (k ≠ 0 ∨ z ≠ 0) →
    |(k : ℚ) - t.success (k : ℚ) (fun i => (z i : ℚ)) / 2| < 1 →
    (∀ i, |t.dev (k : ℚ) (fun j => (z j : ℚ)) i| < 1) →
    |∑ i, t.dev (k : ℚ) (fun j => (z j : ℚ)) i| = (r : ℚ)

/-- The properties of one local chart used by block gluing. -/
def HasBlock (r : ℕ) : Prop :=
  ∃ (d : ℕ) (B : Matrix (Fin d) (Fin d) ℚ) (a : Fin d → ℚ),
    |B.det| ≤ (3 : ℚ) / 4 ∧ (∀ i, |a i| ≤ 1) ∧
    ∀ z : Fin d → ℤ, z ≠ 0 → (∀ i, |((fun j => (z j : ℚ)) ᵥ* B) i| < 1) →
    |((fun j => (z j : ℚ)) ᵥ* B) ⬝ᵥ a| = (r : ℚ)

end Erdos1.TreeFlow
