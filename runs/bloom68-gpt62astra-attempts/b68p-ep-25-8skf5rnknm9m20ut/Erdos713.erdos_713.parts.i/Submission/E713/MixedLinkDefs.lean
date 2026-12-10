import Submission.E713.Basic

/-! # Finite mixed pair links: objects and conventions

The two sides are separate types. `W` is an arbitrary family of ordered pairs;
choosing just one orientation of each physical pair recovers the unordered convention.
`Free` forbids injective side-preserving realizations of the actual `AtGate` incidences.
-/
namespace E713.MixedLink
open Finset
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false

abbrev Pair (X : Type*) := X × X

structure Data (X Y : Type*) where
  G : X → Y → Prop
  W : Finset (Pair X)
  H : Finset Y
  I : SimpleGraph Y

variable {X Y : Type*} [Fintype X] [Fintype Y]

def Data.Free (d : Data X Y) : Prop :=
  ¬ ∃ (w : Witness ↪ X) (p : Anchor ↪ Y), ∀ a g i, AtGate a g → d.G (w (g,i)) (p a)

def feet (A : Pair X) : Finset X := {A.1,A.2}
def Sep (A B : Pair X) : Prop := Disjoint (feet A) (feet B)
theorem Sep.symm {A B : Pair X} (h : Sep A B) : Sep B A := Disjoint.symm h

theorem sep_iff {A B : Pair X} : Sep A B ↔
    A.1 ≠ B.1 ∧ A.1 ≠ B.2 ∧ A.2 ≠ B.1 ∧ A.2 ≠ B.2 := by
  simp [Sep, feet, Finset.disjoint_left, and_assoc]

def off (s : Finset (Pair X)) (z : Finset X) : Finset (Pair X) :=
  s.filter fun A ↦ Disjoint (feet A) z

variable (d : Data X Y)

def Data.N (A : Pair X) : Finset Y := univ.filter fun y ↦ d.G A.1 y ∧ d.G A.2 y

def Data.row (y : Y) : Finset X := univ.filter fun x ↦ d.G x y

def Data.common (h y : Y) : Finset X := d.row h ∩ d.row y

def Data.F (h : Y) : Finset (Pair X) := d.W.filter fun A ↦ h ∈ d.N A

def Data.FF (h y : Y) : Finset (Pair X) := d.F h ∩ d.F y

def Data.turn (h y : Y) : Finset (Pair X) :=
  if h ∈ d.H ∧ d.I.Adj h y ∧ 1000 * (d.common h y).card ≤ (d.FF h y).card
  then d.FF h y else ∅

def Data.S : ℕ := ∑ y, ∑ h, (d.turn h y).card

def Data.R (A V : Pair X) : ℕ := (d.N A).sup fun p ↦ ((d.N V).filter (d.I.Adj p)).card

/-- The weak upper endpoints are sufficient, also for non-dyadic layers. -/
structure Bounds (K L b : ℕ) : Prop where
  large : 29 ≤ K
  pos : 0 < b
  distinct : ∀ A ∈ d.W, A.1 ≠ A.2
  layer : ∀ A ∈ d.W, K ≤ (d.N A).card ∧ (d.N A).card ≤ 2*K
  pointLayer : ∀ h ∈ d.H, b ≤ (d.F h).card ∧ (d.F h).card ≤ 2*b
  rich : ∀ h ∈ d.H, 100 * (d.row h).card ≤ (d.F h).card
  cap : ∀ h y, d.I.Adj h y → (d.common h y).card ≤ L

@[simp] theorem mem_N {A : Pair X} {h : Y} : h ∈ d.N A ↔ d.G A.1 h ∧ d.G A.2 h := by
  simp [Data.N]
@[simp] theorem mem_F {A : Pair X} {h : Y} : A ∈ d.F h ↔ A ∈ d.W ∧ h ∈ d.N A := by
  simp [Data.F]

theorem mem_turn {A : Pair X} {h y : Y} : A ∈ d.turn h y ↔
    (h ∈ d.H ∧ d.I.Adj h y ∧ 1000 * (d.common h y).card ≤ (d.FF h y).card) ∧
    A ∈ d.F h ∧ A ∈ d.F y := by
  unfold Data.turn; split <;> simp_all [Data.FF]

/-- Own pair, opposite hub, spoke, own hub. Reversing a link swaps the hubs. -/
structure Site (X Y : Type*) where
  a : Pair X
  v : Pair X
  h : Y
  u : Pair X
  deriving Fintype

def Site.flip (p : Site X Y) (t : Y) (B : Pair X) : Site X Y := ⟨B,p.u,t,p.v⟩

structure Good (p : Site X Y) : Prop where
  hH : p.h ∈ d.H
  aF : p.a ∈ d.F p.h
  uF : p.u ∈ d.F p.h
  vW : p.v ∈ d.W
  au : Sep p.a p.u
  av : Sep p.a p.v
  uv : Sep p.u p.v

/-- An oriented extension; the middle label is part of the edge. -/
structure Ext (p : Site X Y) (y t : Y) (B : Pair X) : Prop where
  good : Good d p
  turnA : p.a ∈ d.turn p.h y
  turnB : B ∈ d.turn t y
  vF : p.v ∈ d.F t
  ne : p.h ≠ t
  ba : Sep B p.a
  bu : Sep B p.u
  bv : Sep B p.v

variable {d} {p : Site X Y} {y t : Y} {B : Pair X}

theorem Ext.rev (e : Ext d p y t B) : Ext d (p.flip t B) y p.h p.a :=
  ⟨⟨((mem_turn d).mp e.turnB).1.1, ((mem_turn d).mp e.turnB).2.1, e.vF,
    ((mem_F d).mp e.good.uF).1, e.bv, e.bu, e.good.uv.symm⟩,
   e.turnB,e.turnA,e.good.uF,e.ne.symm,e.ba.symm,e.good.av,e.good.au⟩

theorem Ext.incidences (e : Ext d p y t B) :
    y ∈ d.N p.a ∧ y ∈ d.N B ∧ t ∈ d.N B ∧ t ∈ d.N p.v :=
  ⟨((mem_F d).mp (((mem_turn d).mp e.turnA).2.2)).2,
   ((mem_F d).mp (((mem_turn d).mp e.turnB).2.2)).2,
   ((mem_F d).mp (((mem_turn d).mp e.turnB).2.1)).2, ((mem_F d).mp e.vF).2⟩

variable (d)
def Data.cell (p : Site X Y) (y t : Y) : Finset (Pair X) := univ.filter (Ext d p y t)
@[simp] theorem mem_cell : B ∈ d.cell p y t ↔ Ext d p y t B := by simp [Data.cell]

def Data.deg (p : Site X Y) : ℕ := ∑ y, ∑ t, (d.cell p y t).card
/-- One per oriented mixed path, summed over all ordered roots. -/
def Data.E : ℕ := ∑ p, d.deg p

theorem sum_site {M : Type*} [AddCommMonoid M] (f : Site X Y → M) :
    ∑ p, f p = ∑ A, ∑ V, ∑ h, ∑ U, f ⟨A,V,h,U⟩ := by
  let e : Site X Y ≃ Pair X × Pair X × Y × Pair X :=
    ⟨fun p ↦ (p.a,p.v,p.h,p.u), fun z ↦ ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← e.symm.sum_comp f]; simp only [Fintype.sum_prod_type]; rfl

end
end E713.MixedLink
