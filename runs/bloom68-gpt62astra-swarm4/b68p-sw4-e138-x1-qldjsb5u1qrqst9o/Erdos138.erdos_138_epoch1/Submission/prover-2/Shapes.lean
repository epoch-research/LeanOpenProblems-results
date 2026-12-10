import FormalConjecturesUtil

/-! Basic notation for the finite coloring construction. -/
namespace AP138

def dig (B n i : ℕ) : ℕ := n / B^i % B

def tag (R U m n : ℕ) [NeZero R] : Fin m → Fin R := fun i ↦
  ⟨dig (R*U) n i / U % R, Nat.mod_lt _ (NeZero.pos R)⟩

def energy (B m n : ℕ) : ℕ := ∑ i : Fin m, (dig B n i)^2

def tagWord (k R U m a d : ℕ) [NeZero R] : Fin k → Fin m → Fin R := fun j ↦ tag R U m (a + j.val*d)

def eWord (k B m a d : ℕ) : Fin k → ℕ := fun j ↦ energy B m (a+j.val*d)

noncomputable def row {k : ℕ} {Z : Type*} (w : Fin k → Z) (z : Z) : Finset (Fin k) := by
  classical exact Finset.univ.filter (fun t ↦ w t = z)

@[simp] theorem mem_row {k : ℕ} {Z : Type*} {w : Fin k → Z} {z : Z} {i : Fin k} :
    i ∈ row w z ↔ w i = z := by classical simp [row]

def polyVal (A V : ℤ) (D j : ℕ) : ℤ := A + V*j + D*(j:ℤ)^2

/-- An integer quadratic lists the energies with multiplicity, in a row of a single word. -/
def PolyRow {k : ℕ} {Z : Type*} (w : Fin k → Z) (e : Fin k → ℕ) (z : Z) (D : ℕ) : Prop :=
  ∃ (A V : ℤ) (idx : Fin (row w z).card ≃ ↥(row w z)),
    ∀ j, (e (idx j).val : ℤ) = polyVal A V D j.val

end AP138
