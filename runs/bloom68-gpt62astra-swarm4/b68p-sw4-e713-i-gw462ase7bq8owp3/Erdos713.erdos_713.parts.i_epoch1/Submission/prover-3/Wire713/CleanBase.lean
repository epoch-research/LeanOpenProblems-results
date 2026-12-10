import FormalConjecturesUtil

/-! Core finite predicates for trimming by centered books. -/

open Finset SimpleGraph
open scoped Classical
namespace Wire713.Clean

variable {V : Type*}

/-- A page `x,a,b,y` based at an oriented edge `x,y`. -/
def Page (G : SimpleGraph V) (x y a b : V) : Prop :=
  G.Adj x a ∧ G.Adj a b ∧ G.Adj b y ∧ a ≠ y ∧ b ≠ x

/-- Strong central edge: no bounded set hits every page. Does not include adjacency. -/
def Strong (G : SimpleGraph V) (T : ℕ) (x y : V) : Prop :=
  ∀ S : Finset V, S.card ≤ T → ∃ a ∉ S, ∃ b ∉ S, Page G x y a b

lemma strong_symm {G : SimpleGraph V} {T : ℕ} {x y : V} (h : Strong G T x y) : Strong G T y x := by
  intro S hs
  obtain ⟨a, ha, b, hb, h₁, h₂, h₃, h₄, h₅⟩ := h S hs
  exact ⟨b, hb, a, ha, h₃.symm, h₂.symm, h₁.symm, h₅, h₄⟩

/-- After removing marked edges every edge has a small page hitting set. -/
def Blocked (G : SimpleGraph V) (T : ℕ) : Prop :=
  ∀ x y, G.Adj x y → ¬ Strong G T x y

lemma blocked_mono {A G : SimpleGraph V} {T : ℕ} (h : A ≤ G) (hG : Blocked G T) : Blocked A T := by
  intro x y hxy hbad
  apply hG x y (h hxy)
  intro S hs
  obtain ⟨a, ha, b, hb, h₁, h₂, h₃, h₄, h₅⟩ := hbad S hs
  exact ⟨a, ha, b, hb, h h₁, h h₂, h h₃, h₄, h₅⟩

/-- An actual rooted t-page book, all extra vertices avoiding S and different from the root. -/
def FreshBook (G : SimpleGraph V) (t : ℕ) (x : V) (S : Finset V) : Prop :=
  ∃ y ∉ S, G.Adj x y ∧ ∃ a b : Fin t → V,
    (∀ i, Page G x y (a i) (b i) ∧ a i ∉ S ∧ b i ∉ S) ∧
    Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j)

end Wire713.Clean
