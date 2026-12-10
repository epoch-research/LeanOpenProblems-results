import Submission.D713Gadget
import Submission.D713RouteFinal

/-! Partite square-book packings and the common placement target. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph Finset Filter Function
open scoped Classical Topology

namespace D713.Pack
noncomputable section

abbrev len : ℕ := 4*16384-1
abbrev kk := Gadget.k len
abbrev pages := 2*kk-1
abbrev Role := Fin (pages+1) ⊕ Fin (pages+1)
abbrev entry (right : Bool) (i : Fin (pages+1)) : Role := if right then .inr i else .inl i
abbrev A : Role := .inl 0
abbrev B : Role := .inr 0
abbrev U : Role := .inr 1
abbrev V₁ : Role := .inl 1

/-- Role-sorted, edge-disjoint books; `apart` only needs the equal-role formulation. -/
structure Deck {V : Type} (G : SimpleGraph V) where
  books : Finset (Role → V)
  legal : ∀ f ∈ books, ∀ i j, (bookCount kk).Adj i j → G.Adj (f i) (f j)
  inj : ∀ f ∈ books, Injective f
  sorted : ∀ f ∈ books, ∀ g ∈ books, ∀ i j, f i = g j → i = j
  apart : ∀ f ∈ books, ∀ g ∈ books, ∀ i j, (bookCount kk).Adj i j → f i = g i → f j = g j → f = g

variable {V : Type} {G : SimpleGraph V}

def Deck.atName (D : Deck G) (x : V) := D.books.filter fun f ↦ x ∈ Set.range f

def Deck.fiber (D : Deck G) (right : Bool) (x : V) := D.books.filter fun f ↦ f (entry right 0) = x

def Deck.reserve (D : Deck G) (right : Bool) (θ : ℝ) (x : V) [Fintype V] :=
  univ.filter fun w ↦ θ * ((D.fiber right x).card:ℝ) < (((D.fiber right x).filter (fun f ↦ w ∈ Set.range f)).card:ℝ)

/-- Uniform bounds on nonempty book-degrees, and on the packing size. -/
def Deck.Regular [Fintype V] (D : Deck G) (c C : ℝ) : Prop :=
  c*(Fintype.card V:ℝ)^(3/2:ℝ) ≤ D.books.card ∧ ∀ x : V,
    (D.atName x).Nonempty → c*Real.sqrt (Fintype.card V) ≤ (D.atName x).card ∧
      ((D.atName x).card:ℝ) ≤ C*Real.sqrt (Fintype.card V)

abbrev St := (x : Fin 7) × Gadget.Slot len x
abbrev Bare := St ⊕ Gadget.BookID len ⊕ Gadget.Link len
abbrev rt (r : Gadget.BookID len) : Bare := .inr (.inl r)
abbrev other (j : Gadget.Link len) : Bare := .inr (.inr j)
abbrev st (f : Gadget.Flag) (i : Fin (len+1)) : Bare :=
  .inl ⟨f.1, Fin.cases none (fun j ↦ some (f.2,j)) i⟩

/-- One oriented root reservation per required book. In a link its other witness may
be reserved by the same root, but it cannot be a copy's mate; it is in a nonzero page role. -/
structure Site [Fintype V] (D : Deck G) (right : Bool) (θ : ℝ) where
  v : Bare ↪ V
  link : ∀ j : Gadget.Link len, ∀ g ∈ ({rt (.inr j), other j} : Finset Bare),
    G.Adj (v (st j.1 j.2.castSucc)) (v g) ∧ G.Adj (v (st j.1 j.2.succ)) (v g)
  thin : ∀ f : Gadget.Flag, G.Adj (v (st f (Fin.last len))) (v (rt (.inl f.2.val)))
  live : ∀ r, (D.fiber right (v (rt r))).Nonempty
  sep : ∀ r s, r ≠ s → Disjoint (D.reserve right θ (v (rt r))) (D.reserve right θ (v (rt s)))
  avoid : ∀ r w, v w ∈ D.reserve right θ (v (rt r)) → w = rt r ∨ ∃ j, r = .inr j ∧ w = other j
  mate : ∀ j f, f ∈ D.fiber right (v (rt (.inr j))) → f (entry (!right) 0) ≠ v (other j)

abbrev HasSite [Fintype V] (D : Deck G) (θ : ℝ) := ∃ b, Nonempty (Site D b θ)

def Deck.mulPair (D : Deck G) (f : Role → V) := (D.books.filter (fun g ↦ g A = f A ∧ g V₁ = f V₁)).card

def Deck.heavy [Fintype V] (D : Deck G) := D.books.filter fun f ↦ (Fintype.card V:ℝ)^(1/256:ℝ) ≤ D.mulPair f

def NoDeck : Prop := ∀ (c C : ℝ), 0 < c → 0 < C → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (D : Deck G),
  D.Regular c C → Gadget.H len ⊑ G

end
end D713.Pack
