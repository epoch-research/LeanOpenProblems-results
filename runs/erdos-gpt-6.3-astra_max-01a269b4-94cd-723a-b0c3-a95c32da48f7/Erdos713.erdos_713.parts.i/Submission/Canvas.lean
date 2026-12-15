import Submission.CopyRoom

/-!
# The rank model of projections

Here a projection is recorded only by its initial point, label and final
point. Although each end determines the other over the label in the sense
of rank, the end need not be unique! This distinction will let us separate
the two final positions of the pattern.
-/
namespace EP713
open Finset
open scoped Classical
variable {V : Type}

structure ArrowData (d : Finset V → ℝ) (x c y : V) : Prop where
  dx : d {x} = 1
  dc : d {c} = 2
  dy : d {y} = 1
  dxy : d {x,y} = 2
  dxc : d {x,c} = 3
  dyc : d {y,c} = 3
  rank : d {x,c,y} = 3

def Maps (a : V → V → V → Prop) (f : V → V) : Prop :=
  ∀ ⦃x c y⦄, a x c y → a (f x) (f c) (f y)

/-- A copy of the short pattern with one label between each port and
its midpoint would contradict the guards. -/
def Blocked (a : V → V → V → Prop) (d : Finset V → ℝ) : Prop :=
  ∀ (x : Joint → V) (y : Letter → Occ → V) (c : Letter → Bool → V),
  Function.Injective x → Function.Injective (fun z : Letter × Occ => y z.1 z.2) →
  (∀ j s o, x j ≠ y s o) →
  (∀ s b o, a (x (port s b o)) (c s b) (y s o)) →
  (∀ s b, d (insert (c s b) (bank (fun o => x (port s b o)))) = 6) → False

/-- Data retained for the final dimension argument. The graph itself will
only occur as a parameter of `CopyOver`. -/
structure Canvas (V : Type) where
  G : SimpleGraph V
  d : Finset V → ℝ
  D : IsDim d
  a : V → V → V → Prop
  start : ∃ x c y, a x c y
  one : ∀ {x c y}, a x c y → ArrowData d x c y
  two : ∀ {x c y u v}, a x c y → a u c v → d {x,u,c} = 4 → d {x,y,u,v} = 4
  other : ∀ {x c y}, a x c y → ∃ z, z ≠ x ∧ a z c y
  copy : ∀ S T, ∃ f, CopyOver G d S T f ∧ Maps a f
  blocked : Blocked a d

/-- A realization of the data of one arrow by incidence with a transversal.
The initial point can be replaced by a different common neighbor. -/
structure Ray (G : SimpleGraph V) (d : Finset V → ℝ) (L M x c y t : V) : Prop where
  onL : G.Adj L x
  onM : G.Adj M y
  tx : G.Adj t x
  ty : G.Adj t y
  tc : G.Adj t c
  alt : ∃ z, z ≠ x ∧ G.Adj L z ∧ G.Adj t z
  dt : d {t} = 2
  dtc : d {t,c} = 3

def Draw (G : SimpleGraph V) (d : Finset V → ℝ) (L M x c y : V) : Prop :=
  ∃ t, Ray G d L M x c y t

structure RayData (d : Finset V → ℝ) (x c y t : V) : Prop extends ArrowData d x c y where
  dtxy : d {t,x,y} = 2

lemma bank_four (u : Occ → V) : bank u =
    {u (false,false),u (false,true),u (true,false),u (true,true)} := by
  ext w
  simp only [bank,mem_image,mem_univ,true_and,Prod.exists,Bool.exists_bool,mem_insert,mem_singleton]
  grind

end EP713
