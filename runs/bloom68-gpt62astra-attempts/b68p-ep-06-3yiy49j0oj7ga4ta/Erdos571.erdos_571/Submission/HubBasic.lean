import Mathlib

/-! Common interfaces for the two-hub path extension. The parameter `m` of a
placement counts the newly inserted vertices on each old edge (path length `m+1`). -/
namespace Hub
open SimpleGraph Finset

structure Diagram (I E : Type) where
  side : I → Bool
  left : E → I
  right : E → I
  left_side : ∀ e, side (left e) = false
  right_side : ∀ e, side (right e) = true
  simple : Function.Injective (fun e => (left e, right e))

variable {I E V : Type}

def Diagram.graph (D : Diagram I E) : SimpleGraph I where
  Adj u v := ∃ e, (u = D.left e ∧ v = D.right e) ∨ (u = D.right e ∧ v = D.left e)
  symm.symm := by rintro u v ⟨e, h|h⟩ <;> exact ⟨e, by tauto⟩
  loopless.irrefl := by
    rintro u ⟨e, h|h⟩ <;> have h₁ := D.left_side e <;> have h₂ := D.right_side e <;> grind

def Diagram.coloring (D : Diagram I E) : D.graph.Coloring Bool :=
  SimpleGraph.Coloring.mk D.side (by rintro u v ⟨e, ⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> simp [D.left_side, D.right_side])

abbrev Seq (V : Type) (j : ℕ) := Fin (j+1) → V

def IsWalk (G : SimpleGraph V) {j : ℕ} (p : Seq V j) : Prop :=
  ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

def slice {j : ℕ} (p : Seq V j) (o l : ℕ) (h : o+l ≤ j) : Seq V l :=
  fun i => p ⟨o + i.val, by omega⟩

def mid {m : ℕ} (p : Seq V (m+1)) (i : Fin m) : V := p i.succ.castSucc

/-- An unlabelled-host realization, with named but interchangeable hubs. -/
structure Placement (G : SimpleGraph V) (D : Diagram I E) (m : ℕ) where
  hub : Bool → V
  branch : I → V
  route : E → Seq V (m+1)
  inj : Function.Injective (Sum.elim hub (Sum.elim branch (fun ei : E × Fin m => mid (route ei.1) ei.2)))
  start_eq : ∀ e, route e 0 = branch (D.left e)
  end_eq : ∀ e, route e (Fin.last _) = branch (D.right e)
  walk : ∀ e, IsWalk G (route e)
  spoke : ∀ i, G.Adj (hub (D.side i)) (branch i)

abbrev Family (V : Type) := (j : ℕ) → Finset (Seq V j)

def Valid (F : Family V) (G : SimpleGraph V) : Prop :=
  ∀ (j : ℕ) (p : Seq V j), p ∈ F j → Function.Injective p ∧ IsWalk G p

def Hered (F : Family V) : Prop :=
  ∀ (j : ℕ) (p : Seq V j), p ∈ F j → ∀ (o l : ℕ) (h : o+l ≤ j), slice p o l h ∈ F l

noncomputable def fiber (F : Family V) (j : ℕ) (u v : V) : Finset (Seq V j) :=
  open Classical in (F j).filter fun p => p 0 = u ∧ p (Fin.last _) = v

def Bounded (F : Family V) (j L : ℕ) : Prop :=
  ∀ l, 0 < l → l < j → ∀ u v, (fiber F l u v).card ≤ L

noncomputable def bad (F : Family V) (j M : ℕ) : Finset (Seq V j) :=
  open Classical in (F j).filter fun p => M < (fiber F j (p 0) (p (Fin.last _))).card

noncomputable def simplePaths [Fintype V] (G : SimpleGraph V) : Family V :=
  open Classical in fun j => univ.filter fun (p : Seq V j) => Function.Injective p ∧ IsWalk G p

end Hub
