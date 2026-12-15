import Submission.Cu.Base

/-! Algebraic configurations used to preclude a grid of congruent circles. -/

noncomputable section
namespace Erdos104.Cu

variable {K : Type} [Field K] [CharZero K]

def deltaN (p a b : Pt K) : K := (p.2-a.2)*(p.1-b.1)-(p.1-a.1)*(p.2-b.2)

def contained (a : Pt K) (X : Subfield K) := a.1 ∈ X ∧ a.2 ∈ X

def generic (k : Subfield K) (a : Pt K) := ¬ Alg k a.1 ∧ ¬ Alg k a.2

def Preserves (e : K ≃+* K) (k : Subfield K) := ∀ x, e x ∈ k ↔ x ∈ k

def swaps (e : K ≃+* K) (a : Pt K) := e a.1 = a.2 ∧ e a.2 = a.1

/-- The algebraic incidences at a grid cell. -/
structure Cell (p a b c : Pt K) : Prop where
  ia : onC a p
  ib : onC b p
  ic : onC c p
  ab : deltaN p a b ≠ 0
  bc : deltaN p b c ≠ 0
  ca : deltaN p c a ≠ 0

abbrev Dr (K : Type) [Field K] [CharZero K] := Derivation ℚ K K

def kill (k : Subfield K) (D : Dr K) := ∀ x ∈ k, D x = 0

def respects (k : Subfield K) (D : Dr K) := ∀ x ∈ k, D x ∈ k

def agrees (X : Subfield K) (D E : Dr K) := ∀ x ∈ X, D x = E x

/-- Differential independence. -/
def Separate (k A B : Subfield K) : Prop := k ≤ A ∧ k ≤ B ∧
  ∀ D E : Dr K, kill k D → kill k E → ∃ F : Dr K, agrees A F D ∧ agrees B F E

def balance (p a b c u v w : Pt K) :=
  deltaN p b c * vel p a u = deltaN p c a * vel p b v ∧
  deltaN p c a * vel p b v = deltaN p a b * vel p c w

/-- Independent variables for three centers, with compatible variations. -/
structure Web (k A B C : Subfield K) (p a b c : Pt K) : Prop where
  ga : generic k a
  gb : generic k b
  gc : generic k c
  ma : contained a A
  mb : contained b B
  mc : contained c C
  ab : Separate k A B
  bc : Separate k B C
  ca : Separate k C A
  mv : ∀ r s : K, (∀ u v w : Pt K, contained u A → contained v B → contained w C →
      balance p a b c u v w → r * u.1 + s * u.2 = 0) →
    ∀ D : Dr K, kill k D → r * D a.1 + s * D a.2 = 0

/-- Triangle of mutually determining fields, as in a sum of variables. -/
def Tri (X Y U : Subfield K) : Prop :=
  ∀ D : Dr K, (kill X D → kill Y D → kill U D) ∧ (kill Y D → kill U D → kill X D) ∧
    (kill U D → kill X D → kill Y D)

/-- Cube of algebraic dependencies. The three input fields are independent. -/
structure Cube (k X Y Z U V W T : Subfield K) : Prop where
  base : k ≤ X ∧ k ≤ Y ∧ k ≤ Z ∧ k ≤ U ∧ k ≤ V ∧ k ≤ W ∧ k ≤ T
  ind : ∀ D E F : Dr K, kill k D → kill k E → kill k F →
    ∃ G : Dr K, agrees X G D ∧ agrees Y G E ∧ agrees Z G F
  xy : Tri X Y U
  xz : Tri X Z V
  yz : Tri Y Z W
  uz : Tri U Z T
  vy : Tri V Y T
  wx : Tri W X T
  xy' : Separate k X U ∧ Separate k Y U
  xz' : Separate k X V ∧ Separate k Z V
  yz' : Separate k Y W ∧ Separate k Z W
  uz' : Separate k U T ∧ Separate k Z T

/-- A generic realization of the three axes and their sums. -/
structure Diagram (K : Type) [Field K] [CharZero K] where
  k : Subfield K
  X : Subfield K
  Y : Subfield K
  Z : Subfield K
  U : Subfield K
  V : Subfield K
  W : Subfield K
  T : Subfield K
  cube : Cube k X Y Z U V W T
  small : Countable Z
  closed : IsAlgClosed Z
  p : Pt K
  a : Pt K
  b : Pt K
  c : Pt K
  cell : Cell p a b c
  ga : generic k a
  gb : generic k b
  gc : generic k c
  gp : generic Z p
  ma : contained a X
  mb : contained b Y
  mc : contained c U
  st : K ≃+* K
  pr : Preserves st Z
  sa : swaps st a
  sb : swaps st b
  sc : swaps st c

/-- An infinite disjoint-subset addition grid. -/
structure Table (K ι : Type) [Field K] where
  st : K ≃+* K
  invol : Function.Involutive st
  A : Finset ι → Pt K
  B : Finset ι → Pt K
  C : Finset ι → Pt K
  P : Finset ι → Finset ι → Pt K
  sa : ∀ i, swaps st (A i)
  sb : ∀ i, swaps st (B i)
  sc : ∀ i, swaps st (C i)
  sp : ∀ i j, Disjoint i j → swaps st (P i j)
  da : Function.Injective A
  db : Function.Injective B
  dc : Function.Injective C
  dp : ∀ i j m n, Disjoint i j → Disjoint m n → P i j = P m n → i = m ∧ j = n
  cell : ∀ i j, Disjoint i j → ∀ [DecidableEq ι], Cell (P i j) (A i) (B j) (C (i ∪ j))
end Erdos104.Cu
