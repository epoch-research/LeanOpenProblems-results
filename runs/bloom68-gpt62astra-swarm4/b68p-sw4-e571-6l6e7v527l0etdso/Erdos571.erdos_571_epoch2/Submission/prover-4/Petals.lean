import Mathlib

/-! A finite rooted graph presented by an enumeration of its edges, and its
clean powers, in which only roots are identified across different petals. -/

open SimpleGraph

namespace Erdos571.Lower

structure Pattern (R A B : Type) where
  left : B → R ⊕ A
  right : B → R ⊕ A
  simple : ∀ i, left i ≠ right i
  distinct : Function.Injective (fun i ↦ s(left i,right i))
  rooted : ∀ i, (∃ a, left i = .inr a) ∨ (∃ a, right i = .inr a)

namespace Pattern

variable {R A B T U : Type}

abbrev V (R A T : Type) := R ⊕ T × A

def petal (t : T) : R ⊕ A ↪ V R A T where
  toFun := Sum.map id (Prod.mk t)
  inj' := by rintro (r|a) (s|b) <;> simp

@[simp] lemma petal_inl (i : T) (r : R) : petal i (.inl r) = (.inl r : V R A T) := rfl
@[simp] lemma petal_inr (i : T) (a : A) : petal i (.inr a) = (.inr (i,a) : V R A T) := rfl

def vertexMap (f : T ↪ U) : V R A T ↪ V R A U where
  toFun := Sum.map id (Prod.map f id)
  inj' := by
    rintro (r|⟨i,a⟩) (s|⟨j,b⟩) <;> simp [f.injective.eq_iff]

@[simp] theorem vertexMap_petal (f : T ↪ U) (i : T) (v : R ⊕ A) :
    vertexMap f (petal i v) = petal (f i) v := by cases v <;> rfl

variable (D : Pattern R A B)

def petalsEdge (i : T × B) : Sym2 (V R A T) := s(petal i.1 (D.left i.2), petal i.1 (D.right i.2))

lemma petalsEdge_inj : Function.Injective (D.petalsEdge (T := T)) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  let π : V R A T → R ⊕ A := Sum.map id Prod.snd
  have hp (t : T) (x : R ⊕ A) : π (petal t x) = x := by cases x <;> rfl
  have hij : i = j := D.distinct (by simpa [petalsEdge, hp] using congrArg (Sym2.map π) h)
  subst j
  suffices hu : u = v by cases hu; rfl
  obtain ⟨a,ha⟩ : ∃ a, (.inr (u,a) : V R A T) ∈ D.petalsEdge (u,i) := by
    rcases D.rooted i with ⟨a,ha⟩|⟨a,ha⟩
    · exact ⟨a, by simp [petalsEdge,ha]⟩
    · exact ⟨a, by simp [petalsEdge,ha]⟩
  rw [h] at ha
  have hu (x : R ⊕ A) (hx : (.inr (u,a) : V R A T) = petal v x) : u = v := by
    cases x <;> simp at hx
    exact hx.1
  exact (Sym2.mem_iff.mp ha).elim (hu _) (hu _)

def power (t : ℕ) : SimpleGraph (V R A (Fin t)) := fromEdgeSet (Set.range D.petalsEdge)

lemma power_adj (t : ℕ) (i : Fin t) (b : B) :
    (D.power t).Adj (petal i (D.left b)) (petal i (D.right b)) := by
  rw [power, fromEdgeSet_adj]
  exact ⟨⟨(i,b),rfl⟩, (petal i).injective.ne (D.simple b)⟩

end Pattern
end Erdos571.Lower
