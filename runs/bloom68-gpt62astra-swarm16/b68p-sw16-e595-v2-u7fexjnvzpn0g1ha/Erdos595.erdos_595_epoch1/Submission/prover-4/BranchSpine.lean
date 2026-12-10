import FormalConjecturesUtil

/-! # End-homogeneous branch spines with arbitrary observations on stored witnesses -/

namespace Erdos595Aux.BranchSpine
open Set SimpleGraph
universe u v w p
variable {I : Type u} [LT I] [WellFoundedLT I]
variable {A : I → Type w} [∀ i, LinearOrder (A i)] {P : I → Type p} {X : Type v}

abbrev Hist (I : Type u) [LT I] (P : I → Type p) (X : Type v) (i : I) :=
  (j : I) → j < i → P j → X
private abbrev Cell (A : I → Type w) (P : I → Type p) (X : Type v) (i : I) :=
  A i × (P i → X)
variable (D : (i : I) → SimpleGraph (A i)) (vlt : X → (i : I) → A i)
  (obs : (i : I) → Hist I P X i → X → P i)
private def Step (i : I) (past : ∀ j, j < i → Cell A P X j) (cur : Cell A P X i) : Prop :=
  ∀ x, (∀ j hji, vlt x j = (past j hji).1) → vlt x i = cur.1 →
    let g := obs i (fun j h => (past j h).2)
    let y := cur.2 (g x)
    (∀ j hji, vlt y j = (past j hji).1) ∧ cur.1 < vlt y i ∧ (D i).Adj cur.1 (vlt y i) ∧
      g y = g x
variable (large : ∀ i (g : A i → P i), ∃ a b, a < b ∧ (D i).Adj a b ∧ g a = g b)

omit [WellFoundedLT I] in
include large in
private theorem step_exists [Nonempty X] (i : I) (past : ∀ j, j < i → Cell A P X j) :
    ∃ cur, Step D vlt obs i past cur := by
  classical
  let g := obs i (fun j h => (past j h).2)
  let fits (x : X) := ∀ j hji, vlt x j = (past j hji).1
  let hit (p : P i) (a : A i) := ∃ x, fits x ∧ vlt x i = a ∧ g x = p
  let bad (p : P i) (a : A i) :=
    hit p a ∧ ¬∃ y, fits y ∧ a < vlt y i ∧ (D i).Adj a (vlt y i) ∧ g y = p
  have hfree : ∃ a : A i, ∀ p, ¬bad p a := by
    by_contra! hbad
    choose f hf using hbad
    obtain ⟨a,b,hab,he,hf'⟩ := large i f
    obtain ⟨x,hx,ex,hgx⟩ := (hf b).1
    exact (hf a).2 ⟨x,hx,ex ▸ hab,ex ▸ he,hgx.trans hf'.symm⟩
  obtain ⟨a,ha⟩ := hfree
  let R (p : P i) (x : X) := fits x ∧ a < vlt x i ∧ (D i).Adj a (vlt x i) ∧ g x = p
  let r (p : P i) := if h : ∃ y, R p y then h.choose else Classical.arbitrary X
  refine ⟨⟨a,r⟩,?_⟩
  intro x hx hxa
  have hhit : hit (g x) a := ⟨x,hx,hxa,rfl⟩
  have hy : ∃ y, R (g x) y := by
    by_contra h
    exact ha _ ⟨hhit,h⟩
  have hvalid : R (g x) (r (g x)) := by simpa only [r,dif_pos hy] using hy.choose_spec
  exact hvalid

include large in
theorem spine [Nonempty X] : ∃ (b : (i : I) → A i) (r : (i : I) → P i → X),
    ∀ x, vlt x = b → ∀ i,
      let g := obs i (fun j _ => r j)
      let y := r i (g x)
      (∀ j, j < i → vlt y j = b j) ∧ b i < vlt y i ∧ (D i).Adj (b i) (vlt y i) ∧
        g y = g x := by
  classical
  let next (i : I) (old : ∀ j, j < i → Cell A P X j) :=
    (step_exists D vlt obs large i old).choose
  let run := wellFounded_lt.fix next
  have hrun (i : I) := WellFounded.fix_eq wellFounded_lt next i
  refine ⟨fun i => (run i).1, fun i => (run i).2, ?_⟩
  intro x hx i
  have hs : Step D vlt obs i (fun j _ => run j) (run i) := by
    rw [show run i = next i (fun j _ => run j) from hrun i]
    exact (step_exists D vlt obs large i _).choose_spec
  exact hs x (fun j _ => congrFun hx j) (congrFun hx i)

end Erdos595Aux.BranchSpine

namespace Erdos595Aux.BranchSpine
open Set SimpleGraph
universe u
variable {I : Type u} [LT I] [WellFoundedLT I]

noncomputable def PairProbe (K : Type u) : I → Type u :=
  wellFounded_lt.fix (C := fun _ => Type u) (fun i old => ∀ j (h : j < i), old j h → K)

theorem pairProbe_eq (K : Type u) (i : I) :
    PairProbe K i = ((j : I) → j < i → PairProbe K j → K) := by
  rw [PairProbe, WellFounded.fix_eq]

theorem pair_spine (K : Type u) (A : I → Type u) [∀ i, LinearOrder (A i)]
    (D : (i : I) → SimpleGraph (A i))
    (large : ∀ i (g : A i → PairProbe K i), ∃ a b, a < b ∧ (D i).Adj a b ∧ g a = g b)
    {X : Type u} [Nonempty X] (vlt : X → (i : I) → A i) (c : X → X → K) :
    ∃ b : (i : I) → A i, ∀ x, vlt x = b → ∃ y : I → X,
      (∀ i, (∀ j, j < i → vlt (y i) j = b j) ∧ b i < vlt (y i) i ∧ (D i).Adj (b i) (vlt (y i) i)) ∧
      ∀ j i, j < i → c (y j) (y i) = c (y j) x := by
  classical
  let o (i : I) (h : Hist I (PairProbe K) X i) (x : X) : PairProbe K i :=
    cast (pairProbe_eq K i).symm (fun j hj p => c (h j hj p) x)
  obtain ⟨b,r,hh⟩ := spine D vlt o large
  refine ⟨b,?_⟩
  intro x hx
  let g (i : I) := o i (fun j _ => r j)
  let y (i : I) := r i (g i x)
  refine ⟨y, fun i => ⟨(hh x hx i).1,(hh x hx i).2.1,(hh x hx i).2.2.1⟩,?_⟩
  intro j i hji
  have he := (hh x hx i).2.2.2
  have h' := (Equiv.cast (pairProbe_eq K i).symm).injective he
  exact congrFun (congrFun (congrFun h' j) hji) (g j x)

private structure Datum (T : Type u) where
  value : Set T

theorem exists_digits (K : Type u) : ∃ (A : I → Type u) (_ : ∀ i, LinearOrder (A i)),
    (∀ i, Nonempty (A i)) ∧
    ∀ i (g : A i → PairProbe K i), ∃ a b, a < b ∧ g a = g b := by
  classical
  let A (i : I) := Datum (PairProbe K i)
  let _ : ∀ i, LinearOrder (A i) := fun _ => linearOrderOfSTO WellOrderingRel
  refine ⟨A, inferInstance,fun i => ⟨⟨∅⟩⟩, ?_⟩
  intro i g
  have hni := Function.cantor_injective (fun s : Set (PairProbe K i) => g ⟨s⟩)
  obtain ⟨s,t,hst,hnst⟩ := Function.not_injective_iff.mp hni
  have hne : (Datum.mk s : A i) ≠ Datum.mk t := fun e => hnst (congrArg Datum.value e)
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨_,_,h,hst⟩
  · exact ⟨_,_,h,hst.symm⟩

end Erdos595Aux.BranchSpine
