import Submission.E713.PortData

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]
/-- Size of an arbitrary taboo when asking for one whole flag. -/
abbrev taboo : ℕ := 500
/-- Length-packing and choice threshold for strong pairs. -/
abbrev bigK : ℕ := 2000

def PathPack (G : SimpleGraph V) (k : ℕ) (b c : V) : Prop :=
  ∃ f g : Fin k → V, Function.Injective (Sum.elim f g) ∧
    ∀ i, f i ≠ b ∧ f i ≠ c ∧ g i ≠ b ∧ g i ≠ c ∧
      G.Adj b (f i) ∧ G.Adj (f i) (g i) ∧ G.Adj (g i) c

def Eligible (G : SimpleGraph V) (k : ℕ) (a b : V) : Finset V :=
  univ.filter (fun c => c ≠ b ∧ G.Adj a c ∧ PathPack G k b c)

def Strong (G : SimpleGraph V) (a b : V) : Prop := bigK ≤ (Eligible G bigK a b).card

def Live (G : SimpleGraph V) (T k : ℕ) : Finset (V×V) :=
  univ.filter (fun p => p.1 ≠ p.2 ∧ T ≤ C G p.1 p.2 ∧ k ≤ (Eligible G 7 p.1 p.2).card)

/-- A whole flag certificate disjoint from `W` and the two endpoints. Layout is z,a,b,c,f(i),g(i). -/
structure Whole {G : SimpleGraph V} (x y : V) (W : Finset V) where
  z : V
  a : V
  b : V
  c : V
  f : Fin 6 → V
  g : Fin 6 → V
  nodup : ([z,a,b,c] ++ List.ofFn f ++ List.ofFn g).Nodup
  fresh : ∀ v ∈ [z,a,b,c] ++ List.ofFn f ++ List.ofFn g, v ∉ W ∧ v ≠ x ∧ v ≠ y
  xz : G.Adj x z
  za : G.Adj z a
  zb : G.Adj z b
  ya : G.Adj y a
  yb : G.Adj y b
  ac : G.Adj a c
  paths : ∀ i, G.Adj b (f i) ∧ G.Adj (f i) (g i) ∧ G.Adj (g i) c

def Arc (G : SimpleGraph V) (x y : V) : Prop := x ≠ y ∧ ∀ W : Finset V, W.card ≤ taboo →
  Nonempty (Whole (G := G) x y W)

def arcCount (G : SimpleGraph V) : ℕ := (univ.filter (fun p : V×V => Arc G p.1 p.2)).card

def HereditaryBound (G : SimpleGraph V) (L : ℝ) := ∀ S : Finset V,
  (Darts (G.induce (S : Set V)) : ℝ) ≤ L * S.card * Real.sqrt S.card

def SemiRegular (G : SimpleGraph V) (lo hi : ℝ) :=
  (∀ x, G.degree x = 0 ∨ lo ≤ (G.degree x : ℝ)) ∧ (∀ x, (G.degree x : ℝ) ≤ hi)

def tailW (G : SimpleGraph V) (t : ℕ) : ℕ :=
  ∑ p ∈ univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ t < C G p.1 p.2), C G p.1 p.2

def nearF (G : SimpleGraph V) (a : V) (T : ℕ) : Finset V :=
  univ.filter (fun b => a ≠ b ∧ T ≤ C G a b)

end E713.Port
