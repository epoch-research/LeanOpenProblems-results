import FormalConjecturesUtil

namespace Trident
open SimpleGraph Finset
open scoped Classical

noncomputable def cn {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) : Finset V :=
  univ.filter fun z => G.Adj x z ∧ G.Adj y z
@[simp] theorem mem_cn {V : Type*} [Fintype V] {G : SimpleGraph V} {x y z : V} :
    z ∈ cn G x y ↔ G.Adj x z ∧ G.Adj y z := by simp [cn]
noncomputable def w {V : Type*} [Fintype V] (G : SimpleGraph V) (x y : V) : ℕ :=
  (cn G x y).card
noncomputable def excess {V : Type*} [Fintype V] (k : ℕ) (G : SimpleGraph V) : ℕ :=
  ∑ x : V, ∑ y : V, if x = y then 0 else w G x y - k

def blow {V : Type*} (k : ℕ) (G : SimpleGraph V) : SimpleGraph (V × Fin k) := G.comap Prod.fst
@[simp] theorem blow_adj {V : Type*} {k : ℕ} {G : SimpleGraph V} {x y : V × Fin k} :
    (blow k G).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

structure Fan (r b p : ℕ) where
  owner : Fin p ↪ Fin r
  leaf : (Fin p × Fin 2) ↪ Fin b
  req : Fin r → Fin b → ℕ

namespace Fan
variable {r b p : ℕ} (T : Fan r b p)

abbrev Point (_ : Fan r b p) := Fin r ⊕ Fin b
abbrev Low := Σ i : Fin r, Σ j : Fin b, Fin (T.req i j)
abbrev Line := Fin p ⊕ T.Low
abbrev Vertex := T.Point ⊕ T.Line

def Inc : T.Point → T.Line → Prop
  | .inl i, .inl z => i = T.owner z
  | .inr j, .inl z => j = T.leaf (z,0) ∨ j = T.leaf (z,1)
  | .inl i, .inr a => i = a.1
  | .inr j, .inr a => j = a.2.1

def graph : SimpleGraph T.Vertex where
  Adj := fun x y => match x, y with
    | .inl i, .inr j | .inr j, .inl i => T.Inc i j
    | _, _ => False
  symm := ⟨by rintro (_|_) (_|_) h <;> exact h⟩
  loopless := ⟨by rintro (_|_) <;> exact id⟩

def Capped (k : ℕ) : Prop := (∀ i j, T.req i j ≤ (k+1)/2) ∧
  ∀ z, T.req (T.owner z) (T.leaf (z,0)) + T.req (T.owner z) (T.leaf (z,1)) ≤ k

/-- A copy written using explicit point and line labels. -/
theorem contains_of_inc {V : Type*} {G : SimpleGraph V} (f : T.Point → V) (g : T.Line → V)
    (hi : Function.Injective (Sum.elim f g)) (ha : ∀ i j, T.Inc i j → G.Adj (f i) (g j)) :
    T.graph ⊑ G := by
  refine ⟨{ toHom := ⟨Sum.elim f g, ?_⟩, injective' := hi }⟩
  rintro (i|j) (i'|j') h
  · exact False.elim h
  · exact ha i j' h
  · exact (ha i' j h).symm
  · exact False.elim h

end Fan
end Trident
