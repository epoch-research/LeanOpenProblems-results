import Submission.Route713.FlatAPI
import Submission.Route713.RobustTrim

/-! # Certificates for unit-shadow Fano quadrangles in ordinary graphs

Instead of global linearity, a certificate retains the local uniqueness tests
needed to recover this witness and its entries in a partial Latin square.
-/

namespace Route713.Robust
open SimpleGraph NonFano Finset
variable {V : Type*}

def Uniq (G : SimpleGraph V) (x y : V) : Prop :=
  ∀ ⦃a b : V⦄, G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

theorem Uniq.symm {G : SimpleGraph V} {x y} (h : Uniq G x y) : Uniq G y x :=
  fun _ _ h₁ h₂ h₃ h₄ ↦ h h₂ h₁ h₄ h₃

structure Clean (G : SimpleGraph V) (x y : V) : Prop where
  joined : Joined G x y
  nonadj : ¬G.Adj x y
  uniq : Uniq G x y

def StrongFlat (G : SimpleGraph V) (u : Corner V) : Prop :=
  ∃ (P : Point → V) (L : Line → V), pts P = u ∧ Picture G P L ∧ L .j12 = L .j13 ∧
    (∀ p q, p ≠ q → Uniq G (P p) (P q)) ∧
    (∀ i j, i ≠ j → ¬IsDiag i → ¬IsDiag j → Uniq G (L i) (L j))

open Classical in noncomputable def strongCount (G : SimpleGraph V) [Fintype V] : ℕ :=
  #(univ.filter fun u : Corner V ↦ StrongFlat G u)

noncomputable def cross (G : SimpleGraph V) (x y : V) : V := by
  classical
  exact if h : ∃ a, G.Adj x a ∧ G.Adj y a then h.choose else x

theorem cross_spec {G : SimpleGraph V} {x y : V} (h : Joined G x y) :
    G.Adj x (cross G x y) ∧ G.Adj y (cross G x y) := by
  classical
  simp only [cross, dif_pos h.2]
  exact h.2.choose_spec

theorem cross_eq {G : SimpleGraph V} {x y a : V} (hc : Clean G x y) (hx : G.Adj x a)
    (hy : G.Adj y a) : cross G x y = a := hc.uniq (cross_spec hc.1).1 (cross_spec hc.1).2 hx hy

def Spans (u : Corner V) (a b c d : V) : Prop :=
  ∀ i, u i = a ∨ u i = b ∨ u i = c ∨ u i = d

structure Safe (G : SimpleGraph V) (u : Corner V) : Prop where
  pair {a b c d} : Spans u a b c d → Clean G a b
  triple {a b c d l} : Spans u a b c d → G.Adj l a → G.Adj l b → G.Adj l c → False
  opp {a b c d l m} : Spans u a b c d → G.Adj l a → G.Adj l b → G.Adj m c → G.Adj m d → Clean G l m
  adjacent {a b c d l m} : Spans u a b c d → G.Adj l a → G.Adj l b → G.Adj m a → G.Adj m c → Clean G l m
  grid {l l' m m' p q} :
    Spans u (cross G l m) (cross G l m') (cross G l' m) (cross G l' m') →
    G.Adj p l → G.Adj p l' → G.Adj q m → G.Adj q m' → Clean G p q
  mixed {a b c d p l m} : Spans u a b c d → G.Adj a l → G.Adj p l → G.Adj l b →
    G.Adj p m → G.Adj m c → G.Adj m d → Clean G a p

end Route713.Robust
