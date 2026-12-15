import Submission.MixDef
import Submission.Host

/-! Data for the approximate plane and the projection charts. -/

namespace EP713
open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
variable {V X : Type}

/-- The indicated point is the unique common neighbor of two distinct vertices. -/
structure Join (R : SimpleGraph V) (a b x : V) : Prop where
  ne : a ≠ b
  left : R.Adj a x
  right : R.Adj b x
  uniq : ∀ z, R.Adj a z → R.Adj b z → z = x

/-- A single projection through c, with x on L and y on M, all relevant
incidences uniquely determined. -/
structure Spot (R : SimpleGraph V) (L M x c t y : V) : Prop where
  lx : Join R L t x
  my : Join R M t y
  xc : Join R x c t
  yc : Join R y c t
  xy : Join R x y t

def PairAt (R : SimpleGraph V) (L M x x' c : V) : Prop :=
  ∃ t y t' y', Spot R L M x c t y ∧ Spot R L M x' c t' y' ∧ Join R t t' c

def pairsAt [Fintype V] (R : SimpleGraph V) (L M : V) : Finset (V × V × V) :=
  univ.filter (fun z => PairAt R L M z.1 z.2.1 z.2.2)

/-- Partial charts on two carriers. Indices are padded to size q. -/
structure Chart (G : SimpleGraph V) (X : Type) where
  L : V
  M : V
  lm : L ≠ M
  f : X → V
  g : X → V
  fi : Function.Injective f
  gi : Function.Injective g
  fg : ∀ x y, f x ≠ g y
  fcar : ∀ x, f x ≠ L ∧ f x ≠ M
  gcar : ∀ y, g y ≠ L ∧ g y ≠ M
  F : V → Equiv.Perm X
  t : V → X → V
  ok : V → X → Prop
  left : ∀ c x, ok c x → G.Adj L (f x) ∧ G.Adj (t c x) (f x)
  right : ∀ c x, ok c x → G.Adj M (g (F c x)) ∧ G.Adj (t c x) (g (F c x))
  center : ∀ c x, ok c x → G.Adj (t c x) c
  tcar : ∀ c x, ok c x → t c x ≠ L ∧ t c x ≠ M
  tf : ∀ c x, ok c x → ∀ y, t c x ≠ f y
  tg : ∀ c x, ok c x → ∀ y, t c x ≠ g y
  uniq : ∀ c d x y, ok c x → ok d y → t c x = t d y → x = y ∧ F c x = F d y

def Chart.Good [Fintype V] [Fintype X] {G : SimpleGraph V} (p : Chart G X) (δ : ℝ) : Prop :=
  (𝔼 c, 𝔼 x, Round.err (p.ok c x)) ≤ δ ∧ Mix2 p.F δ

end
end EP713
