import FormalConjecturesUtil

/-! Integer-scaled backward weights for a list of adjacent averaging operations.
The head of the list is the first *forward* operation (the last backward one). -/
namespace ErdosWire

def Adj (j k : ℕ) : Prop := j + 1 = k ∨ k + 1 = j

def Path : List ℕ → Prop
  | [] => True
  | [j] => j = 0
  | j :: k :: L => Adj j k ∧ Path (k :: L)

def Fits (L : List ℕ) (D : ℕ) : Prop := ∀ j ∈ L, j + 1 < D

def mass : List ℕ → ℕ → ℤ
  | [], i => if i = 0 then 1 else 0
  | j :: L, i => if i = j ∨ i = j+1 then mass L j + mass L (j+1) else 2 * mass L i

def coef : (L : List ℕ) → Fin L.length → ℤ
  | [], i => Fin.elim0 i
  | j :: L, i => Fin.cases (mass L j + mass L (j+1)) (fun k => 2 * coef L k) i

noncomputable def den (L : List ℕ) (i : ℕ) : ℝ := (mass L i : ℝ) / (2 : ℝ)^L.length

def charge (L : List ℕ) (l : ℕ) : ℤ := ∑ i ∈ Finset.range l, mass L i

@[simp] theorem den_nil (i : ℕ) : den [] i = if i = 0 then 1 else 0 := by
  simp [den, mass]

theorem den_cons (j : ℕ) (L : List ℕ) (i : ℕ) :
    den (j :: L) i = if i = j ∨ i = j+1 then (den L j + den L (j+1))/2 else den L i := by
  simp only [den, mass, List.length_cons, pow_succ]; split <;> push_cast <;> ring

@[simp] theorem coef_zero (j : ℕ) (L : List ℕ) : coef (j::L) 0 = mass L j + mass L (j+1) := rfl
@[simp] theorem coef_succ (j : ℕ) (L : List ℕ) (i : Fin L.length) : coef (j::L) i.succ = 2 * coef L i := rfl

end ErdosWire
