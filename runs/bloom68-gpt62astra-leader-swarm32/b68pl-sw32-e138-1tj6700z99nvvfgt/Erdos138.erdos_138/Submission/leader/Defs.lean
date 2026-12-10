import FormalConjecturesUtil
/-! # Common interface for the progression coloring -/
namespace E138

universe u

def word {α : Type u} (k : ℕ) (f : ℕ → α) (a d : ℕ) : Fin k → α :=
  fun t => f (a + t.val * d)

def Balanced {k : ℕ} (w : Fin k → Bool) : Prop :=
  ∀ c : Bool, k ≤ 8 * (Finset.univ.filter (fun t => w t = c)).card

def Near (B m k K R d : ℕ) : Prop :=
  ∀ i : Fin (B+1), ∃ z : ℤ,
    |(K : ℝ) * (d : ℝ) / (R : ℝ)^i.val - (z : ℝ)| ≤ 1 / (10 * (m : ℝ) * (k : ℝ))

abbrev Tag (B m : ℕ) := (Fin (B+1) → Fin m → ℤ) × (Fin m → ℤ)

def checkMod (k : ℕ) : ℕ := 10 * (k+1)^2

noncomputable def chart (m K R n i j : ℕ) : ℤ :=
  ⌊(K : ℝ) * (n : ℝ) / (R : ℝ)^i + (j : ℝ) / (m : ℝ)⌋

noncomputable def dig (m K R n i j : ℕ) : ℤ :=
  chart m K R n i j - (R : ℤ) * chart m K R n (i+1) j

noncomputable def energy (B m K R n j : ℕ) : ℤ :=
  ∑ i : Fin B, (dig m K R n i.val j)^2

noncomputable def tag (B m k K R : ℕ) (q : Fin m → ℕ) (n : ℕ) : Tag B m :=
  (fun i j => chart m K R n i.val j.val % (checkMod k : ℤ),
   fun j => energy B m K R n j.val % (q j : ℤ))

end E138
