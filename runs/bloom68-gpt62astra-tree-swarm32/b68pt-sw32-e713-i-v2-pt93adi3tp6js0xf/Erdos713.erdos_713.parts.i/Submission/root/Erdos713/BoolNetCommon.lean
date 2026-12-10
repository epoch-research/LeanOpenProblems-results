import FormalConjecturesUtil

namespace Erdos713.BoolNet
open scoped Classical
universe u

noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card X

noncomputable def miss {X : Type*} [Fintype X] (p : X → Prop) : ℝ :=
  avg fun x => if p x then (0:ℝ) else 1

noncomputable def ham {X : Type*} [Fintype X] (a b : Equiv.Perm X) : ℝ :=
  miss fun x => a x = b x

def Near2 (x err : ℝ) : Prop := ∃ d : ℕ, (1-err)*(2:ℝ)^d ≤ x ∧ x ≤ (1+err)*(2:ℝ)^d

structure PartialLatin (X : Type u) where
  val : X → X → X
  filled : X → X → Prop
  row_inj : ∀ {i j k}, filled i j → filled i k → val i j = val i k → j = k
  col_inj : ∀ {i j k}, filled i j → filled k j → val i j = val k j → i = k
  swap : ∀ {i i' j j'}, filled i j → filled i' j' → filled i j' → filled i' j →
    val i j = val i' j' → val i j' = val i' j

noncomputable def PartialLatin.holes {X : Type*} [Fintype X] (t : PartialLatin X) : ℝ :=
  avg fun i => miss (t.filled i)

structure NormRows (X : Type u) [Fintype X] where
  S : X → Equiv.Perm X
  filled : X → X → Prop
  col_inj : ∀ {i j k}, filled i j → filled k j → S i j = S k j → i = k
  holes : (avg fun i => miss (filled i)) ≤ (1:ℝ)/10^24
  inv_err : (avg fun i => ham (S i * S i) 1) ≤ (1:ℝ)/10^24
  comm_err : (avg fun i => avg fun j => ham (S i * S j) (S j * S i)) ≤ (1:ℝ)/10^24

structure GoodRows (X : Type u) [Fintype X] where
  S : X → Equiv.Perm X
  core : Finset X
  card_core : 999 * Fintype.card X ≤ 1000 * core.card
  sep : ∀ i ∈ core, ∀ j ∈ core, i ≠ j → (998:ℝ)/1000 ≤ ham (S i) (S j)
  inv_err : ∀ i ∈ core, ham (S i * S i) 1 ≤ (1:ℝ)/1000
  lift : ∀ i ∈ core, ∃ D : Finset X, D ⊆ core ∧ 995 * Fintype.card X ≤ 1000 * D.card ∧
    ∃ f : X → X, Set.InjOn f (D : Set X) ∧ ∀ k ∈ D,
      f k ∈ core ∧ ham (S i * S k) (S (f k)) ≤ (1:ℝ)/1000

inductive FPoint | v | h | d | p11 | p12 | p21 | p22 deriving DecidableEq
inductive FLine | inf | r1 | r2 | c1 | c2 | t0 | t1 | t2 deriving DecidableEq

instance : Fintype FPoint := Fintype.ofList [.v,.h,.d,.p11,.p12,.p21,.p22] (by
  intro x; cases x <;> simp)
instance : Fintype FLine := Fintype.ofList [.inf,.r1,.r2,.c1,.c2,.t0,.t1,.t2] (by
  intro x; cases x <;> simp)

@[reducible] def Inc (p : FPoint) : FLine → Prop
  | .inf => p = .v ∨ p = .h ∨ p = .d
  | .r1 => p = .v ∨ p = .p11 ∨ p = .p12
  | .r2 => p = .v ∨ p = .p21 ∨ p = .p22
  | .c1 => p = .h ∨ p = .p11 ∨ p = .p21
  | .c2 => p = .h ∨ p = .p12 ∨ p = .p22
  | .t0 => p = .d ∨ p = .p12 ∨ p = .p21
  | .t1 => p = .d ∨ p = .p11
  | .t2 => p = .d ∨ p = .p22

def HasFailure {X : Type*} (Q : SimpleGraph X) : Prop :=
  ∃ p : FPoint ↪ X, ∃ l : FLine ↪ X, ∀ i j, Inc i j → Q.Adj (p i) (l j)

end Erdos713.BoolNet
