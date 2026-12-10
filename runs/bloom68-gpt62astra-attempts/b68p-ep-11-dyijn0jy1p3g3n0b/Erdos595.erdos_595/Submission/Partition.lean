import FormalConjecturesUtil
import Mathlib.Order.Extension.Well

/-! Well-ordered reservoirs and a triple partition lemma. -/

namespace E595
noncomputable section
universe u v

/-- Well-founded recursion with a choice at every step. -/
theorem build {I X : Type*} [LT I] [WellFoundedLT I]
    (P : (i : I) → ((j : I) → j < i → X) → X → Prop)
    (h : ∀ i f, ∃ x, P i f x) : ∃ f : I → X, ∀ i, P i (fun j _ => f j) (f i) := by
  let op (i : I) (g : (j : I) → j < i → X) := (h i g).choose
  let f := wellFounded_lt.fix op
  refine ⟨f, fun i => ?_⟩
  have he : f i = op i (fun j _ => f j) := wellFounded_lt.fix_eq _ _
  conv => arg 3; rw [he]
  exact (h i _).choose_spec

/-- A well-order in which every family indexed by `I` has a strict upper bound. -/
inductive High (I : Type u) : Type u
  | zero
  | up (f : I → High I)

namespace High
variable {I : Type u}
instance : Inhabited (High I) := ⟨zero⟩
def Child (a : High I) : High I → Prop
  | zero => False
  | up f => ∃ i, f i = a
instance : IsWellFounded (High I) Child where
  wf := ⟨fun x => by
    induction x with
    | zero => exact Acc.intro _ fun _ h => h.elim
    | up f ih => exact Acc.intro _ fun _ ⟨i, h⟩ => h ▸ ih i⟩
noncomputable instance : LinearOrder (High I) := IsWellFounded.wellOrderExtension Child
instance : WellFoundedLT (High I) := IsWellFounded.wellOrderExtension.isWellFounded_lt Child

theorem lt_up (f : I → High I) (i : I) : f i < up f :=
  Prod.Lex.left _ _ (IsWellFounded.rank_lt_of_rel (r := Child) (show Child (f i) (up f) from ⟨i, rfl⟩))
end High

abbrev One (I C : Type*) := High (Sum I C)

/-- Unary partition with any prescribed well-ordered target. -/
theorem homogeneous_one {I C : Type*} [LinearOrder I] [WellFoundedLT I] (c : One I C → C) :
    ∃ (g : I → One I C) (a : C), StrictMono g ∧ ∀ i, c (g i) = a := by
  classical
  let X := One I C
  have ex : ∃ a : C, ∀ b : X, ∃ z : X, b < z ∧ c z = a := by
    by_contra! h
    choose t ht using h
    let m : X := High.up (Sum.elim (fun _ => High.zero) t)
    exact ht (c m) m (High.lt_up (Sum.elim (fun _ : I => High.zero) t) (Sum.inr (c m))) rfl
  obtain ⟨a, ha⟩ := ex
  let P (i : I) (g : (j : I) → j < i → X) (x : X) := c x = a ∧ ∀ j h, g j h < x
  have step (i : I) (g : (j : I) → j < i → X) : ∃ x, P i g x := by
    let f (j : I) : X := if h : j < i then g j h else High.zero
    obtain ⟨z,hz,he⟩ := ha (High.up (Sum.elim f (fun _ => High.zero)))
    refine ⟨z,he,fun j hj => ?_⟩
    have lt := (High.lt_up (Sum.elim f (fun _ => High.zero)) (Sum.inl j)).trans hz
    simpa [f,hj] using lt
  obtain ⟨g,hg⟩ := build P step
  exact ⟨g,a,fun j i h => (hg i).2 j h,fun i => (hg i).1⟩

/-- Syntax closing a small set under the requests in the end-homogeneity argument. -/
inductive Requests (I C : Type*)
  | nil
  | req (i : I) (p : I → I → C) (f : I → Requests I C)

abbrev More (I C : Type*) := High (Requests I C)

private def satisfy {X : Type*} [Inhabited X] (p : X → Prop) : X := open Classical in
  if h : ∃ x, p x then h.choose else default
private theorem satisfy_spec {X : Type*} [Inhabited X] (p : X → Prop) (h : ∃ x, p x) :
    p (satisfy p) := by simpa [satisfy,h] using h.choose_spec

private def Condition {I C X : Type*} [LT I] [LT X] (c : X → X → X → C) (i : I)
    (p : I → I → C) (g : I → X) (z : X) : Prop :=
  (∀ j < i, g j < z) ∧ ∀ j < i, ∀ k < i, c (g j) (g k) z = p j k

private def evaluate {I C : Type*} [LT I] (c : More I C → More I C → More I C → C) :
    Requests I C → More I C
  | .nil => High.zero
  | .req i p f => satisfy (Condition c i p (fun j => evaluate c (f j)))

/-- Reflect the colors to one last point on a strictly increasing sequence. -/
theorem end_seq {I C : Type*} [LinearOrder I] [WellFoundedLT I]
    (c : More I C → More I C → More I C → C) :
    ∃ (f : I → More I C) (y : More I C), StrictMono f ∧
      ∀ k, ∀ i < k, ∀ j < k, c (f i) (f j) (f k) = c (f i) (f j) y := by
  classical
  let X := More I C
  let ev := evaluate c
  let y : X := High.up ev
  let P (i : I) (g : (j : I) → j < i → Requests I C) (t : Requests I C) :=
    (∀ j h, ev (g j h) < ev t) ∧ ∀ j hj k hk, c (ev (g j hj)) (ev (g k hk)) (ev t) =
       c (ev (g j hj)) (ev (g k hk)) y
  have step (i : I) (g : (j : I) → j < i → Requests I C) : ∃ t, P i g t := by
    let a (j : I) : Requests I C := if h : j < i then g j h else .nil
    let p j k := c (ev (a j)) (ev (a k)) y
    let t := Requests.req i p a
    have hy : Condition c i p (fun j => ev (a j)) y :=
      ⟨fun j _ => High.lt_up ev _, fun _ _ _ _ => rfl⟩
    have ht : Condition c i p (fun j => ev (a j)) (ev t) := satisfy_spec _ ⟨_,hy⟩
    exact ⟨t, fun j hj => by simpa [a,hj] using ht.1 j hj,
      fun j hj k hk => by simpa [p,a,hj,hk] using ht.2 j hj k hk⟩
  obtain ⟨g,hg⟩ := build P step
  exact ⟨fun i => ev (g i), y, fun j i hj => (hg i).1 j hj, fun k i hi j hj => (hg k).2 i hi j hj⟩

abbrev Two (I C : Type*) := More (One I C) C
abbrev Three (I C : Type*) := More (Two I C) C

theorem homogeneous_two {I C : Type*} [LinearOrder I] [WellFoundedLT I] (c : Two I C → Two I C → C) :
    ∃ (f : I → Two I C) (a : C), StrictMono f ∧ ∀ i j, i < j → c (f i) (f j) = a := by
  obtain ⟨g,y,hg,H⟩ := end_seq (fun _ x z => c x z)
  obtain ⟨h,a,hh,ha⟩ := homogeneous_one (fun j => c (g j) y)
  exact ⟨g ∘ h,a,hg.comp hh,fun i j hij => (H _ _ (hh hij) _ (hh hij)).trans (ha _)⟩

theorem homogeneous_three {I C : Type*} [LinearOrder I] [WellFoundedLT I]
    (c : Three I C → Three I C → Three I C → C) :
    ∃ (f : I → Three I C) (a : C), StrictMono f ∧
      ∀ i j k, i < j → j < k → c (f i) (f j) (f k) = a := by
  obtain ⟨g,y,hg,H⟩ := end_seq c
  obtain ⟨h,a,hh,ha⟩ := homogeneous_two (fun i j => c (g i) (g j) y)
  exact ⟨g ∘ h,a,hg.comp hh,fun i j k hij hjk =>
    (H _ _ (hh (hij.trans hjk)) _ (hh hjk)).trans (ha _ _ hij)⟩

end
end E595
