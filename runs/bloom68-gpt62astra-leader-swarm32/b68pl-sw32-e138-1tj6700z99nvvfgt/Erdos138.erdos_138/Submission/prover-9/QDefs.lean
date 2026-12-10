import FormalConjecturesUtil

namespace Erdos138.Q

abbrev Row (m S : ℕ) := Fin m → Fin S

def lab (B m S n : ℕ) (hS : 0 < S) : Row m S := fun i ↦
  ⟨(S*n / B^(i.val+1)) % S, Nat.mod_lt _ hS⟩

def digit (B n i : ℕ) : ℕ := (n / B^i) % B

def energy (B m n : ℕ) : ℕ := ∑ i : Fin m, (digit B n i.val)^2

def wfun {V : Type*} (k : ℕ) (f : ℕ → V) (a d : ℕ) : Fin k → V :=
  fun t ↦ f (a + t.val * d)

def Feasible (N k a d : ℕ) : Prop := a < N ∧ d < N ∧ 0 < d ∧ a+(k-1)*d < N

def RBound (B m : ℕ) : ℕ := m * B^2 + 1

end Erdos138.Q
