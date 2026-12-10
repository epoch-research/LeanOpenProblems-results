import Submission.Erdos713.HubTemplate

/-! # Clean marked records in a chain of equality tests -/

namespace E713.PPath

abbrev Trace (k : ℕ) (V : Type*) := Fin k → (V × (V × V × V))

def locals {k : ℕ} {V : Type*} (r : Trace k V) : Fin k × Pattern.Cell → V
  | (j, .value) => (r j).1
  | (j, .center) => (r j).2.2.2
  | (j, .wing false) => (r j).2.1
  | (j, .wing true) => (r j).2.2.1

def mr {V W : Type*} [DecidableEq W] (marks : V → V → Finset W) (g : V × (V × V × V)) : Finset W :=
  marks g.2.2.2 g.2.1 ∪ marks g.2.2.2 g.2.2.1

structure Good {k : ℕ} {V W : Type*} [DecidableEq W] (marks : V → V → Finset W)
    (near : W → Finset V) (a b : V) (r : Trace k V) : Prop where
  ne : a ≠ b
  inj : Function.Injective (locals r)
  fresh : ∀ i, locals r i ≠ a ∧ locals r i ≠ b
  sep : ∀ i j, i ≠ j → Disjoint (mr marks (r i)) (mr marks (r j))
  light : ∀ i w, w ∈ mr marks (r i) → a ∉ near w ∧ b ∉ near w

def coreSet {k : ℕ} {V : Type*} [DecidableEq V] (r : Trace k V) : Finset V :=
  Finset.univ.image (locals r)

def markSet {k : ℕ} {V W : Type*} [DecidableEq W] (marks : V → V → Finset W) (r : Trace k V) : Finset W :=
  Finset.univ.biUnion fun i ↦ mr marks (r i)

def preAt {k : ℕ} {V : Type*} (a : V) (r : Trace k V) (i : Fin (k+1)) : V :=
  Fin.cons (α := fun _ ↦ V) a (fun j ↦ (r j).1) i

def last {k : ℕ} {V : Type*} (a : V) (r : Trace k V) : V := preAt a r (Fin.last k)

def node {V : Type*} (g : V × (V × V × V)) : Pattern.Cell → V
  | .value => g.1
  | .center => g.2.2.2
  | .wing false => g.2.1
  | .wing true => g.2.2.1

structure Guard {k : ℕ} {V W : Type*} [DecidableEq W] (marks : V → V → Finset W)
    (near : W → Finset V) (a : V) (r : Trace k V) : Prop where
  inj : Function.Injective (locals r)
  fresh : ∀ i, locals r i ≠ a
  sep : ∀ i j, i ≠ j → Disjoint (mr marks (r i)) (mr marks (r j))
  light : ∀ w ∈ markSet marks r, last a r ∉ near w

end E713.PPath
