import Submission.Params

/-!
# A single stage of the construction

A master specifies an injection for every role. A site at a stage consists of a
master and a shift tag. The invariant `Good` holds uniformly for *all* masters
which have the selected past injections. This uniformity allows the two old
sites of a triangle test to use different masters.
-/

universe u

namespace Erdos595.Fusion

open Erdos595.Sizes

abbrev Master (A I K : Type u) := A → (I ↪ K)
abbrev Site (A I K : Type u) [LT I] := Master A I K × Tag I

structure Data (A I K V : Type u) [LT I] where
  e : I ↪ K
  x : Site A I K ↪ V
  w : K → V
  row : Master A I K → Tag I → A → ℕ

variable {A I K V : Type u} [LinearOrder A] [LinearOrder I]

abbrev Prior (a : A) (D : Type u) := (b : A) → b < a → D

def restrict {a b : A} {D : Type u} (p : Prior a D) (hb : b < a) : Prior b D :=
  fun j hj => p j (lt_trans hj hb)

def Past {a : A} (p : Prior a (Data A I K V)) (m : Master A I K) : Prop :=
  ∀ b hb, m b = (p b hb).e

def Transport {a : A} (p : Prior a (Data A I K V)) (r : Master A I K → Tag I → A → ℕ)
    (e : I ↪ K) : Prop :=
  ∀ m : Master A I K, Past p m → m a = e → ∀ (t : Tag I) (b : A) (i : I),
    ∃ m' : Master A I K, Past p m' ∧ m' a t.src = e i ∧ r m' t b = r m t b

abbrev Uni (A I K : Type u) [LT I] :=
  ∀ f : K → (Tag I × A × ℕ → Prop), ∃ e : I ↪ K, ∀ i j, f (e i) = f (e j)

structure Good (H : Host A K (Site A I K)) (c : H.V → H.V → ℕ) (a : A)
    (p : Prior a (Data A I K H.V)) (d : Data A I K H.V) : Prop where
  level : ∀ z, H.lev (d.x z) = a
  cross : ∀ b hb (m : Master A I K) (t : Tag I) (n : Master A I K) (s : Tag I),
    Past p n → (H.G.Adj (d.x (m,t)) ((p b hb).x (n,s)) ↔ m a t.tgt = n a s.src)
  color : ∀ b hb (m : Master A I K) (t : Tag I) (n : Master A I K) (s : Tag I),
    Past p n → m a t.tgt = n a s.src → c (d.x (m,t)) ((p b hb).x (n,s)) = d.row n s b
  testAdj : ∀ b hb (m : Master A I K) (t : Tag I), Past p m →
    H.G.Adj (d.w (m a t.src)) ((p b hb).x (m,t))
  testColor : ∀ b hb (m : Master A I K) (t : Tag I), Past p m →
    c (d.w (m a t.src)) ((p b hb).x (m,t)) = d.row m t b
  move : Transport p d.row d.e

end Erdos595.Fusion
