import FormalConjecturesUtil

/-! Rooted trees built by joining two rooted trees at a new edge. Families of
sets describe the positions available to the vertices other than the root. -/
namespace ES548

open Finset SimpleGraph
open scoped Classical

/-- Disjoint simultaneous occurrence of two families. -/
def box {V : Type*} (A B : Finset V → Prop) (X : Finset V) : Prop :=
  ∃ I ⊆ X, ∃ J ⊆ X, Disjoint I J ∧ A I ∧ B J

lemma mono_box {V : Type*} (A B : Finset V → Prop) : Monotone (box A B) := by
  intro X Y h
  rintro ⟨I,hI,J,hJ,hd,ha,hb⟩
  exact ⟨I,hI.trans h,J,hJ.trans h,hd,ha,hb⟩

/-- Attach a new root at `u` to a child that can occur at `w`. -/
noncomputable def branch {V : Type*} (G : SimpleGraph V) (A : V → Finset V → Prop)
    (u : V) (X : Finset V) : Prop :=
  ∃ w ∈ X, G.Adj u w ∧ A w ((X.erase w).erase u)

lemma mono_branch {V : Type*} (G : SimpleGraph V) {A : V → Finset V → Prop}
    (hm : ∀ w, Monotone (A w)) (u : V) : Monotone (branch G A u) := by
  intro X Y h
  rintro ⟨w, hw, ha, hb⟩
  refine ⟨w, h hw, ha, hm w ?_ hb⟩
  intro z hz
  obtain ⟨hzu, hz⟩ := mem_erase.mp hz
  obtain ⟨hzw, hz⟩ := mem_erase.mp hz
  exact mem_erase.mpr ⟨hzu, mem_erase.mpr ⟨hzw, h hz⟩⟩

inductive Shape
  | tip
  | join (a b : Shape)

def Shape.edges : Shape → ℕ
  | .tip => 0
  | .join a b => a.edges + b.edges + 1

/-- In a join, keep the left root and attach the right root to it. -/
noncomputable def fits {V : Type*} (G : SimpleGraph V) : Shape → V → Finset V → Prop
  | .tip, _, _ => True
  | .join a b, u, X => box (fits G a u) (branch G (fits G b) u) X

lemma mono_fits {V : Type*} (G : SimpleGraph V) (s : Shape) (u : V) : Monotone (fits G s u) := by
  cases s with
  | tip => exact fun _ _ _ _ => trivial
  | join a b => exact mono_box _ _

end ES548
