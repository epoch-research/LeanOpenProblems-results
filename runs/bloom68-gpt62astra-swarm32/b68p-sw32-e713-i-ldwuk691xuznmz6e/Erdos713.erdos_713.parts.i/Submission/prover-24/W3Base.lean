import Mathlib

/-! # A pure finite formulation of the six-triple two-swap configuration -/
namespace Erdos713.W3
open Finset Fintype
open scoped Classical
variable {X : Type*}

/-- Six triples in the incidence order used by the graph construction. -/
structure Swap (X Y D : Type*) where
  x₀ : X
  x₁ : X
  x₂ : X
  y₀ : Y
  y₁ : Y
  y₂ : Y
  a : D
  d : D
  e : D
  b : D

variable {Y D : Type*} (s : Swap X Y D)

/-- The open swaps, with distinct elements within each sort. -/
def Swap.Proper : Prop :=
  List.Nodup [s.x₀,s.x₁,s.x₂] ∧ List.Nodup [s.y₀,s.y₁,s.y₂] ∧
    List.Nodup [s.a,s.d,s.e,s.b]

/-- A swap is realized by a table of direction-labelled incidences. -/
def Swap.In (T : X → Y → D → Prop) : Prop :=
  T s.x₀ s.y₀ s.a ∧ T s.x₀ s.y₁ s.d ∧ T s.x₁ s.y₀ s.d ∧
    T s.x₁ s.y₂ s.e ∧ T s.x₂ s.y₁ s.e ∧ T s.x₂ s.y₂ s.b

/-- Avoid finite sets of previously used vertices, in each sort. -/
def Swap.Avoid (U : Finset X) (V : Finset Y) (W : Finset D) : Prop :=
  s.x₀ ∉ U ∧ s.x₁ ∉ U ∧ s.x₂ ∉ U ∧ s.y₀ ∉ V ∧ s.y₁ ∉ V ∧ s.y₂ ∉ V ∧
  s.a ∉ W ∧ s.d ∉ W ∧ s.e ∉ W ∧ s.b ∉ W

noncomputable def Swap.xset : Finset X := open Classical in {s.x₀, s.x₁, s.x₂}
noncomputable def Swap.yset : Finset Y := open Classical in {s.y₀, s.y₁, s.y₂}
noncomputable def Swap.dset : Finset D := open Classical in {s.a, s.d, s.e, s.b}

/-- The clean table has `k` open swaps pairwise disjoint off their common axes. -/
def Packed (T : X → Y → D → Prop) (k : ℕ) : Prop :=
  ∃ σ : Fin k → Swap X Y D, (∀ i, (σ i).Proper ∧ (σ i).In T) ∧
    ∀ i j, i ≠ j → Disjoint (σ i).xset (σ j).xset ∧
      Disjoint (σ i).yset (σ j).yset ∧ Disjoint (σ i).dset (σ j).dset

/-- `ok a x` means that a completed partial matching still gives a true table entry. -/
def table (f : X → Equiv.Perm X) (ok : X → X → Prop) (x y a : X) : Prop :=
  ok a x ∧ f a x = y

def Latin (f : X → Equiv.Perm X) (ok : X → X → Prop) :=
  ∀ ⦃x a b⦄, ok a x → ok b x → f a x = f b x → a = b

/-- Count `true` with the classical decider independently of any pointwise instance. -/
noncomputable def cnt [Fintype X] (P : X → Prop) : ℕ :=
  open Classical in (univ.filter P).card

namespace Path

variable (f : X → Equiv.Perm X) (d e x a : X)
-- The intermediate and endpoint coordinates of the two swaps.
abbrev x1 : X := (f d).symm (f a x)
abbrev x2 : X := (f e).symm (f d x)
abbrev y0 : X := f a x
abbrev y1 : X := f d x
abbrev y2 : X := f e ((f d).symm (f a x))
end Path

open Path

/-- Conditions counted by simple permutation marginals. -/
def plain (f : X → Equiv.Perm X) (ok : X → X → Prop) (U V W : Finset X) (d e x a : X) : Prop :=
  a ≠ d ∧ a ≠ e ∧ d ≠ e ∧ ok a x ∧ ok d x ∧ ok e x ∧
  ok d (x1 f d x a) ∧ ok e (x1 f d x a) ∧ ok e (x2 f d e x) ∧
  x ∉ U ∧ x1 f d x a ∉ U ∧ x2 f d e x ∉ U ∧
  y0 f x a ∉ V ∧ y1 f d x ∉ V ∧ y2 f d e x a ∉ V ∧
  a ∉ W ∧ d ∉ W ∧ e ∉ W

/-- The two additional collision exclusions and existence of a good endpoint label. -/
def cross (f : X → Equiv.Perm X) (ok : X → X → Prop) (W : Finset X) (d e x a : X) : Prop :=
  x1 f d x a ≠ x2 f d e x ∧ y2 f d e x a ≠ f d (x2 f d e x) ∧
    ∃ b ∉ W, ok b (x2 f d e x) ∧ f b (x2 f d e x) = y2 f d e x a

variable [Fintype X]
def violation (f : X → Equiv.Perm X) (d e x a : X) : Prop :=
  f a ((f e).symm (f d x)) ≠ f e ((f d).symm (f a x))
noncomputable def err (f : X → Equiv.Perm X) : ℕ :=
  ∑ d, ∑ e, ∑ x, cnt (fun a => violation f d e x a)
noncomputable def miss (ok : X → X → Prop) : ℕ := ∑ x, cnt (fun a => ¬ ok a x)

end Erdos713.W3
