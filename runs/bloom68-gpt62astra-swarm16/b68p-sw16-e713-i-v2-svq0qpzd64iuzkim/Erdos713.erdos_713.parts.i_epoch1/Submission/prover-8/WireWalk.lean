import Mathlib

/-! Fixed-length walks in finite directed multigraphs, encoded by their lists of darts.
An undirected edge is represented by a pair of mutually reversed darts.  All counts
are labelled counts: distinct parallel darts are never silently identified. -/
noncomputable section
open Finset
namespace Erdos713.WireConflict

universe u v

structure Net (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V

namespace Net
variable {V : Type u} {E : Type v} (G : Net V E)

/-- The terminal vertex of a word, including the empty word. -/
def finish (x : V) : List E → V
  | [] => x
  | e :: l => finish (G.dst e) l

/-- Composable darts, starting at `x` and ending at `z`. -/
def Chain (x : V) : List E → V → Prop
  | [], z => x = z
  | e :: l, z => G.src e = x ∧ Chain (G.dst e) l z

theorem finish_eq {x z : V} {l : List E} (h : G.Chain x l z) : G.finish x l = z := by
  induction l generalizing x with
  | nil => exact h
  | cons e l ih => exact ih h.2

theorem chain_append (x z : V) (l r : List E) : G.Chain x (l ++ r) z ↔
    G.Chain x l (G.finish x l) ∧ G.Chain (G.finish x l) r z := by
  induction l generalizing x with
  | nil => simp [Chain, finish]
  | cons e l ih => simp [Chain, finish, ih, and_assoc]

theorem join_chain {x y z : V} {l r : List E}
    (hl : G.Chain x l y) (hr : G.Chain y r z) : G.Chain x (l ++ r) z := by
  simpa [G.chain_append, G.finish_eq hl] using And.intro hl hr

/-- The type of actual `n`-edge routes, not merely their multiplicities. -/
def Walk (n : ℕ) (x z : V) := {a : List.Vector E n // G.Chain x a.val z}

instance walkFintype [Fintype E] (n : ℕ) (x z : V) : Fintype (G.Walk n x z) := by
  classical
  unfold Walk
  infer_instance

@[ext] theorem walk_ext {n : ℕ} {x z : V} {p q : G.Walk n x z}
    (h : p.1.1 = q.1.1) : p = q := Subtype.ext (Subtype.ext h)

private theorem split_ext {a b : ℕ} {x z : V}
    {p q : Σ y, G.Walk a x y × G.Walk b y z}
    (hl : p.2.1.1.1 = q.2.1.1.1) (hr : p.2.2.1.1 = q.2.2.1.1) : p = q := by
  rcases p with ⟨y,p,r⟩; rcases q with ⟨y',q,t⟩
  have hy : y = y' := (G.finish_eq p.2).symm.trans ((congrArg (G.finish x) hl).trans (G.finish_eq q.2))
  subst y'
  exact congrArg (Sigma.mk y) (Prod.ext (G.walk_ext hl) (G.walk_ext hr))

def split (a b : ℕ) (x z : V) :
    G.Walk (a+b) x z ≃ Σ y, G.Walk a x y × G.Walk b y z where
  toFun p := by
    have hlen := p.val.property
    let l := p.val.val
    have hj : G.Chain x (l.take a ++ l.drop a) z := by simpa [l] using p.property
    have h := (G.chain_append ..).mp hj
    exact ⟨G.finish x (l.take a), ⟨⟨l.take a, by simp [l, hlen]⟩, h.1⟩,
      ⟨⟨l.drop a, by simp [l, hlen]⟩, h.2⟩⟩
  invFun | ⟨y,p,q⟩ => ⟨⟨p.1.1 ++ q.1.1, by simp [p.1.2, q.1.2]⟩, G.join_chain p.2 q.2⟩
  left_inv p := G.walk_ext (List.take_append_drop _ _)
  right_inv := by
    rintro ⟨y,⟨⟨l,hl⟩,hl'⟩,⟨⟨r,hr⟩,hr'⟩⟩
    subst a; subst b
    apply G.split_ext <;> simp

abbrev Fibre (x y : V) := {e : E // G.src e = x ∧ G.dst e = y}

def step (x y : V) : G.Walk 1 x y ≃ G.Fibre x y where
  toFun p := ⟨p.1.1[0]'(by have := p.1.2; omega), by
    rcases p with ⟨⟨l,hl⟩,h⟩
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp hl
    exact h⟩
  invFun e := ⟨⟨[e.1], rfl⟩, e.2⟩
  left_inv := by
    rintro ⟨⟨l,hl⟩,h⟩
    obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp hl
    rfl
  right_inv _ := rfl

/-- Real adjacency matrix with the literal dart multiplicities. -/
def mult : Matrix V V ℝ := fun x y => Nat.card (G.Fibre x y)

@[simp] theorem card_walk_pow [Fintype V] [Fintype E] [DecidableEq V]
    (n : ℕ) (x y : V) : (Fintype.card (G.Walk n x y) : ℝ) = (G.mult ^ n) x y := by
  classical
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases h : x = y
    · subst y
      let _ : Unique (G.Walk 0 x x) :=
        ⟨⟨⟨⟨[],rfl⟩,rfl⟩⟩, fun p => G.walk_ext (List.length_eq_zero_iff.mp p.1.2)⟩
      simp
    · have : IsEmpty (G.Walk 0 x y) := ⟨fun p => by
        rcases p with ⟨⟨l,hl⟩,hxy⟩
        obtain rfl := List.length_eq_zero_iff.mp hl
        exact h hxy⟩
      simp [h]
  | succ k ih =>
    rw [Fintype.card_congr (G.split k 1 x y), Fintype.card_sigma, Nat.cast_sum,
      pow_succ, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.card_prod, Nat.cast_mul, ih, Fintype.card_congr (G.step t y)]
    simp [mult, Nat.card_eq_fintype_card]

/-- Rooted oriented closed walks, including all choices of edge decorations. -/
abbrev Closed (n : ℕ) := Σ x, G.Walk n x x

/-- The Frobenius norm squared of the length-`k` walk kernel. -/
def halfTrace {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (k : ℕ) : ℝ :=
  ∑ x, ∑ z, ((A^k) x z)^2

/-- Data for reversing actual decorated darts (not just their counts). -/
structure Reversal where
  flip : E → E
  inv : Function.Involutive flip
  src_flip : ∀ e, G.src (flip e) = G.dst e
  dst_flip : ∀ e, G.dst (flip e) = G.src e

variable {G} (R : G.Reversal)

namespace Reversal

def word (l : List E) := l.reverse.map R.flip

@[simp] theorem word_inv (l : List E) : R.word (R.word l) = l := by
  simp [word, List.map_reverse, List.map_map, Function.comp_def, R.inv _]

theorem chain {x y : V} {l : List E} (p : G.Chain x l y) : G.Chain y (R.word l) x := by
  induction l generalizing x with
  | nil => exact Eq.symm p
  | cons e l ih =>
    simp only [word, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    apply G.join_chain (ih p.2)
    exact ⟨R.src_flip e, (R.dst_flip e).trans p.1⟩

def walk (n : ℕ) (x y : V) : G.Walk n x y ≃ G.Walk n y x where
  toFun p := ⟨⟨R.word p.1.1, by simp [word, p.1.2]⟩, R.chain p.2⟩
  invFun p := ⟨⟨R.word p.1.1, by simp [word, p.1.2]⟩, R.chain p.2⟩
  left_inv p := G.walk_ext (R.word_inv _)
  right_inv p := G.walk_ext (R.word_inv _)

def closed (n : ℕ) : G.Closed n ≃ G.Closed n := Equiv.sigmaCongrRight fun x => R.walk n x x

include R in
theorem card_closed [Fintype V] [Fintype E] [DecidableEq V] (j : ℕ) :
    (Fintype.card (G.Closed (j+j)) : ℝ) = halfTrace G.mult j := by
  classical
  simp only [Closed, Fintype.card_sigma, Nat.cast_sum, halfTrace]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.card_congr (G.split j j x x), Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_congr (R.walk j z x), card_walk_pow, sq]

end Reversal

variable (G)
/-- Move the basepoint to the position `a`: split the word into two parts and swap. -/
def rotate (a b : ℕ) : G.Closed (a+b) ≃ G.Closed (b+a) :=
  (Equiv.sigmaCongrRight (fun x => G.split a b x x)).trans <|
  (show (Σ x, Σ y, G.Walk a x y × G.Walk b y x) ≃
      (Σ y, Σ x, G.Walk b y x × G.Walk a x y) from
    ⟨fun ⟨x,y,p,q⟩ => ⟨y,x,q,p⟩, fun ⟨y,x,q,p⟩ => ⟨x,y,p,q⟩, fun _ => rfl, fun _ => rfl⟩).trans <|
  (Equiv.sigmaCongrRight fun y => G.split b a y y).symm

def rotateAt (n a : ℕ) (ha : a ≤ n) : G.Closed n ≃ G.Closed n :=
  (Equiv.cast (congrArg G.Closed (Nat.add_sub_of_le ha).symm)).trans <|
  (G.rotate a (n-a)).trans <| Equiv.cast (congrArg G.Closed (Nat.sub_add_cancel ha))

end Net

/-- The Frobenius norm squared of the length-`k` walk kernel. -/
abbrev halfTrace {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ) (k : ℕ) :=
  Net.halfTrace A k

end Erdos713.WireConflict
