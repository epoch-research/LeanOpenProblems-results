import Mathlib

/-! # The asymmetric pinned-square compiler, in ordinary graphs

`P` labels the logical points, `L` the logical lines, and `F` the private
ports (one per incidence, optionally additional dummies). `d` is the number
of *extra* copies per logical line. All different names denote different
ordinary graph vertices, even when they play opposite incidence roles. -/

open SimpleGraph Finset
open scoped Classical
namespace Compiler713

structure Template (P L F : Type*) where
  group : F → P
  carrier : F → Option L
  a : L → F
  b : L → F
  ca : ∀ l, carrier (a l) = some l
  cb : ∀ l, carrier (b l) = some l
  distinct : ∀ l, group (a l) ≠ group (b l)

inductive Bus (u : ℕ)
  | corner (s : Bool)
  | helper
  | midL (k : Fin u)
  | midP (k : Fin u)
  deriving DecidableEq, Fintype

inductive Node (P L F : Type*) (d u : ℕ)
  | hub (p : P)
  | port (z : F)
  | line (l : L) (k : Fin (d+1))
  | bus (z : F) (pos : Bus u)
  deriving DecidableEq, Fintype

variable {P L F X : Type*} {d u t : ℕ}

abbrev N := Node P L F d u

def flag (H : Template P L F) : Node P L F d u → Node P L F d u → Prop
  | .port f, .line l k => (k=0 ∧ H.carrier f = some l) ∨ f=H.a l ∨ f=H.b l
  | .hub p, .bus z (.corner _) => p=H.group z
  | .port f, .bus z (.corner _) => f=z
  | .bus f .helper, .bus z (.corner false) => f=z
  | .bus f .helper, .bus z (.midL _) => f=z
  | .bus f (.midP k), .bus z (.midL j) => f=z ∧ k=j
  | .bus f (.midP _), .bus z (.corner true) => f=z
  | _, _ => False

def color : Node P L F d u → Fin 2
  | .hub _ | .port _ | .bus _ .helper | .bus _ (.midP _) => 0
  | _ => 1

private lemma flag_color {H : Template P L F} {x y : Node P L F d u}
    (h : flag H x y) : color x = 0 ∧ color y = 1 := by
  cases x <;> cases y
  all_goals try casesm* Bus _
  all_goals try casesm* Bool
  all_goals simp_all [flag,color]

def graph (H : Template P L F) (d u : ℕ) : SimpleGraph (Node P L F d u) where
  Adj x y := flag H x y ∨ flag H y x
  symm.symm _ _ := Or.symm
  loopless.irrefl x := by
    rintro (h|h) <;> obtain ⟨h₀,h₁⟩ := flag_color h <;> rw [h₀] at h₁ <;> contradiction

theorem bipartite (H : Template P L F) : (graph H d u).IsBipartite := by
  refine ⟨⟨color,?_⟩⟩
  rintro p q (h|h) <;> obtain ⟨h₀,h₁⟩ := flag_color h <;> simp [h₀,h₁]

def Linear (I : X → X → Prop) := ∀ {a b l m}, a ≠ b → I a l → I b l → I a m → I b m → l=m

/-- In a linear geometry more than `2t` disjoint three-paths in its capacity-`t`
lift pin true nonincidence. No disjointness of underlying projected labels is
assumed, and the incidence relation need not be irreflexive. -/
theorem theta_pin {I : X → X → Prop} (hu : 2*t<u) (lin : Linear I)
    {a l : X} {M z : Fin u → X × Fin t} (hi : Function.Injective M)
    (hj : Function.Injective z) (p : ∀ i, I a (M i).1)
    (q : ∀ i, I (z i).1 (M i).1) (r : ∀ i, I (z i).1 l) : ¬I a l := by
  classical
  intro ha
  let g (i : Fin u) : Fin t ⊕ Fin t := if (z i).1 = a then .inl (z i).2 else .inr (M i).2
  have hm {i} (h : (z i).1 ≠ a) : (M i).1=l := lin h (q i) (p i) (r i) ha
  have hin : Function.Injective g := by
    intro i j hij
    by_cases h : (z i).1=a <;> by_cases h' : (z j).1=a <;> simp_all [g,Function.Injective]
    · exact hj (Prod.ext (h.trans h'.symm) hij)
    · exact hi (Prod.ext ((hm h).trans (hm h').symm) hij)
  have := Fintype.card_le_of_injective g hin
  simp at this
  omega

/-- An abstract shadow obtained by projecting an ordinary compiled-graph copy.
All true line incidences are preserved; distinct *active* logical line bundles
cannot coincide. The last two fields are strict pigeonhole conclusions. -/
structure Shadow (H : Template P L F) (I : X → X → Prop) where
  p : P → X
  l : L → X
  inc : ∀ {f j}, H.carrier f=some j → I (p (H.group f)) (l j)
  nonconstant : ¬ ∃ x, ∀ a, p a=x
  separate : ∀ {j k}, j≠k → p (H.group (H.a j))≠p (H.group (H.b j)) →
    p (H.group (H.a k))≠p (H.group (H.b k)) → l j≠l k

private def label : P ⊕ F → Node P L F d u
  | .inl p => .hub p
  | .inr f => .port f

private lemma label_inj : Function.Injective (label : P ⊕ F → Node P L F d u) := by
  rintro (p|f) (q|z) h <;> simp_all [label]

/-- Type-independent finite lower-bound projection interface. This applies also
to uncoloured polarity graphs: `I` can be a symmetric incidence relation on
their labels with loops, since only edge implications are used. -/
theorem shadow_of_copy [Fintype P] [Fintype F] (H : Template P L F)
    (G : SimpleGraph (X × Fin t)) {I : X → X → Prop} (lin : Linear I)
    (edges : ∀ {v w}, G.Adj v w → I v.1 w.1) (hu : 2*t<u)
    (hp : t < Fintype.card P + Fintype.card F) (hl : t < 2*(d+1))
    (e : Copy (graph H d u) G) : Nonempty (Shadow H I) := by
  classical
  let f (n : Node P L F d u) := (e n).1
  have fi {v w} (h : flag H v w) : I (f v) (f w) := edges (e.toHom.map_adj (Or.inl h))
  have bus (z : F) : f (.port z) = f (.hub (H.group z)) := by
    have ninc : ¬I (f (.bus z .helper)) (f (.bus z (.corner true))) := by
      apply theta_pin (u:=u) (t:=t) hu lin (M:=fun i => e (.bus z (.midL i)))
        (z:=fun i => e (.bus z (.midP i)))
      · intro i j hij; simpa using e.injective hij
      · intro i j hij; simpa using e.injective hij
      · exact fun _ => fi rfl
      · exact fun _ => fi ⟨rfl,rfl⟩
      · exact fun _ => fi rfl
    by_contra hn
    have he : f (.bus z (.corner false)) = f (.bus z (.corner true)) :=
      lin hn (fi rfl) (fi rfl) (fi rfl) (fi rfl)
    exact ninc (he ▸ (fi rfl : I (f (.bus z .helper)) (f (.bus z (.corner false)))))
  let A (p : P) := f (.hub p)
  let B (l : L) := f (.line l 0)
  have fl {z j k} (hj : flag (u:=u) H (.port z) (.line j k)) : I (A (H.group z)) (f (.line j k)) := by
    rw [←show f (.port z) = A (H.group z) from bus z]; exact fi hj
  have hlc (j : L) (hn : A (H.group (H.a j))≠A (H.group (H.b j))) (k : Fin (d+1)) :
      f (.line j k) = B j := lin hn (fl (Or.inr (Or.inl rfl))) (fl (Or.inr (Or.inr rfl)))
        (fl (Or.inr (Or.inl rfl))) (fl (Or.inr (Or.inr rfl)))
  refine ⟨⟨A,B,fun h => fl (Or.inl ⟨rfl,h⟩),?_,?_⟩⟩
  · rintro ⟨x,h⟩
    let g (i : P ⊕ F) := (e (label i)).2
    have hx (i : P ⊕ F) : f (label i)=x := by
      rcases i with a|a
      · exact h a
      · exact (bus a).trans (h _)
    have hin : Function.Injective g := fun i j hij => label_inj (e.injective
      (Prod.ext ((hx i).trans (hx j).symm) hij))
    have hn := Fintype.card_le_of_injective g hin
    simp at hn
    omega
  · intro j k hj h1 h2 he
    let v : Fin (d+1) ⊕ Fin (d+1) → Node P L F d u := Sum.elim (.line j) (.line k)
    let g (i : Fin (d+1) ⊕ Fin (d+1)) := (e (v i)).2
    have hx (i) : f (v i) = B j := by
      cases i with
      | inl i => exact hlc _ h1 i
      | inr i => exact (hlc _ h2 i).trans he.symm
    have hvi : Function.Injective v := by
      rintro (a|b) (c|d') h <;> simp_all [v]
    have hin : Function.Injective g := fun i j hij => hvi (e.injective
      (Prod.ext ((hx i).trans (hx j).symm) hij))
    have hn := Fintype.card_le_of_injective _ hin
    simp at hn
    omega

end Compiler713
