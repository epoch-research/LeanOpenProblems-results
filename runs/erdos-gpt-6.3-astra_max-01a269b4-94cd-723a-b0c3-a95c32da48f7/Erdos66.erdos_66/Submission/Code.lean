import Submission.Aggregate

/-! # Encoding the graphs

There are comparatively few possible graphs, even for *simultaneous* tests
over all earlier blocks at a bounded distance. Our record of a target consists
of a single header and a diagram of the common-digit representations for each
pair of blocks. The record need not tell us what the common digits are.
-/
namespace Erdos66.Book
open Finset Real
noncomputable section

abbrev Header := ℕ × ℤ × ℕ
abbrev Stamp := (ℕ × ℕ) × (ℕ × ℕ) × ℤ
abbrev Diagram := Finset (ℕ × (ℕ → Stamp))

variable (B : Book)

def header (b : ℕ) (n : ℤ) : Header :=
  (B.low b n, B.high b n, (n : ZMod (B.D (B.hi b - 1))).val)

def delta (a b i : ℕ) (n x : ℤ) : ℤ :=
  B.part a i x + B.part b i (n-x) - B.part b i n

/-- Positions are in the shared part of the window. -/
def record (τ u : Table) (a b : ℕ) (n x : ℤ) (i : ℕ) : Stamp :=
  if i ∈ B.common a b then
    (B.tag τ u a i x, B.tag τ u b i (n-x), B.delta a b i n x)
  else ((0,0), (0,0), 0)

def mark (τ : Table) (f : Bool) (a b : ℕ) (n x : ℤ) : Prop :=
  if f then B.exceptional τ a b n x else ¬B.exceptional τ a b n x

open scoped Classical in
def routes (τ : Table) (f : Bool) (a b : ℕ) (n : ℤ) : Finset ℤ :=
  (B.paths τ a b n).filter (B.mark τ f a b n)

def indexOf (s : Finset ℤ) (x : ℤ) : ℕ := #(s.filter fun y ↦ y < x)

open scoped Classical in
def diagram (τ u : Table) (f : Bool) (a b : ℕ) (n : ℤ) : Diagram :=
  let s := B.routes τ f a b n
  s.image fun x ↦ (indexOf s x, B.record τ u a b n x)

def bothTags (τ u : Table) (a b : ℕ) (n : ℤ) (i : ℕ) (x : ℤ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (B.tag τ u a i x, B.tag τ u b i (n-x))

def palette (a b i : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := B.tagSet a i ×ˢ B.tagSet b i

/-- All comparisons needed in a near test. -/
structure Adjacent (q : Params) (a b : ℕ) : Prop extends B.Aligned a b where
  win : B.Window q a b
  close : q.Close a b
  dist : b-a ≤ q.R
  short : (b:ℝ)-a ≤ q.c*b

/-- The digits with new or retired status enter this equation only via
the two low keys, the first high key, and the header. -/
structure Transport (q : Params) (a b : ℕ) : Prop where
  move : ∀ (n n' x x' : ℤ), B.header b n = B.header b n' →
    B.low b x = B.low b x' → B.high a x = B.high a x' →
    (∀ i ∈ B.common a b, B.delta a b i n x = B.delta a b i n' x') →
    B.high b (n-x) = B.high b (n'-x') ∧ B.low b (n-x) = B.low b (n'-x') ∧
    B.Same (B.active b \ B.common a b) (n-x) (n'-x')

/-- The size of each palette really used on a diagram, and the resulting
entropy budget. -/
structure Palettes (τ u : Table) (q : Params) (a b : ℕ) : Prop where
  routes_le : ∀ f n, (B.routes τ f a b n).card ≤ q.G
  load_le : ∀ i ∈ B.common a b, B.load (B.band a b) i ≤ q.G
  tags : ∀ f n, ∀ i ∈ B.common a b,
    let s := (B.routes τ f a b n).image (B.bothTags τ u a b n i)
    s ⊆ B.palette a b i ∧ s.card ≤ B.load (B.band a b) i
  cap : ∀ i ∈ B.common a b,
    (((B.palette a b i).card + 1 : ℕ) : ℝ) ^ B.load (B.band a b) i ≤ exp (3*q.slack*b)

/-- Abstract finite counting input for diagrams. Every row is indexed, and
each column has a small dictionary of labels. -/
structure Dictionaries (q : Params) (b K : ℕ) (I : Finset ℕ) (J : ℕ → ℕ)
    (U : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ))) (V : Finset ℤ) (D : ℤ → Diagram) : Prop where
  cols : I.card ≤ q.L
  lengths : ∀ i ∈ I, J i ≤ q.G
  values : V.card ≤ K
  cap : ∀ i ∈ I, ((U i).card + 1 : ℝ) ^ J i ≤ exp (3*q.slack*b)
  entries : ∀ n : ℤ, ∃ W : ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)),
    (∀ i ∈ I, W i ⊆ U i ∧ (W i).card ≤ J i) ∧
    ∀ r ∈ D n, r.1 < q.G ∧ (∀ i ∈ I, ((r.2 i).1,(r.2 i).2.1) ∈ W i ∧ (r.2 i).2.2 ∈ V) ∧
      ∀ i ∉ I, r.2 i = ((0,0),(0,0),0)

/-- When two diagrams agree, their common solutions can be matched without
identifying the actual residues on the two sides. -/
def Matched (τ u : Table) (f : Bool) (a b : ℕ) (n n' : ℤ) : Prop :=
  ∃ r : ℤ → ℤ, (∀ x ∈ B.routes τ f a b n,
    r x ∈ B.routes τ f a b n' ∧ B.record τ u a b n x = B.record τ u a b n' (r x)) ∧
    Set.InjOn r (B.routes τ f a b n)

end
end Erdos66.Book
