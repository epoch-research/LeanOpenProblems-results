import FormalConjecturesUtil

/-! # Ordered branches with prescribed first splits -/

namespace EZ595

/-- `x` first differs from `y` at `i`, in the increasing direction. -/
def Split {I A : Type} [LT I] [LT A] (x y : I → A) (i : I) : Prop :=
  (∀ k, k < i → x k = y k) ∧ x i < y i

/-- Well-founded trees supply an alphabet in which every `H`-indexed family is strictly bounded. -/
private inductive BTree (H : Type) where
  | zero : BTree H
  | sup : (H → BTree H) → BTree H

private def child {H : Type} (x : BTree H) : BTree H → Prop
  | .zero => False
  | .sup f => ∃ h, f h = x

private instance {H : Type} : IsWellFounded (BTree H) child where
  wf := ⟨fun x ↦ by
    induction x with
    | zero => exact Acc.intro _ fun _ h ↦ h.elim
    | sup f ih => exact Acc.intro _ fun y ⟨h, hh⟩ ↦ hh ▸ ih h⟩

private theorem wide (H : Type) : ∃ (A : Type) (_ : LinearOrder A) (_ : Nonempty A)
    (up : (H → A) → A), ∀ g h, g h < up g := by
  obtain ⟨r, hr, wr⟩ := IsWellFounded.exists_well_order_ge (α := BTree H) child
  exact ⟨BTree H, IsWellOrder.linearOrder r, ⟨.zero⟩, BTree.sup,
    fun g h ↦ show r (g h) (.sup g) from hr _ _ ⟨h,rfl⟩⟩

section Fan
variable {I C A : Type} [LinearOrder I] [WellFoundedLT I] [Nonempty C] [LinearOrder A]
    [Nonempty A] (up : ((I → C) → A) → A) (c : (I → A) → (I → A) → C)

private abbrev Hist (I C : Type) [LT I] (i : I) := ∀ j, j < i → C

private def options (i : I) (t : ∀ j, j < i → Hist I C j → (I → A))
    (h : Hist I C i) (y : I → A) : Prop :=
  ∀ j (hj : j < i),
    y j = up (fun g ↦ t j hj (fun k _ ↦ g k) j) ∧
      c (t j hj (fun k hk ↦ h k (hk.trans hj))) y = h j hj

private noncomputable def pickBranch (P : (I → A) → Prop) : I → A := by
  classical
  exact if h : ∃ y, P y then h.choose else fun _ ↦ Classical.ofNonempty

omit [LinearOrder I] [WellFoundedLT I] [LinearOrder A] in
private theorem pickBranch_spec {P : (I → A) → Prop} (h : ∃ y, P y) :
    P (pickBranch P) := by classical simpa [pickBranch,h] using h.choose_spec

private noncomputable def rep : ∀ i, Hist I C i → (I → A) :=
  wellFounded_lt.fix fun i t h ↦ pickBranch (options up c i t h)

omit [Nonempty C] [LinearOrder A] in
private theorem rep_eq (i : I) (h : Hist I C i) : rep up c i h =
    pickBranch (options up c i (fun j _ ↦ rep up c j) h) :=
  by
    unfold rep
    rw [wellFounded_lt.fix_eq]

/-- In a wide ordered branching tree one can realize one prescribed first split at *every*
level, with the colors of every row constant on the rest of the fan. -/
theorem fan_exists (I C : Type) [LinearOrder I] [WellFoundedLT I] [Nonempty C] :
    ∃ (A : Type) (_ : LinearOrder A) (_ : Nonempty A),
      ∀ c : (I → A) → (I → A) → C, ∃ (x : I → (I → A)) (b : I → A),
      (∀ i, Split (x i) b i) ∧ ∀ i j, i < j → Split (x i) (x j) i ∧ c (x i) (x j) = c (x i) b := by
  classical
  obtain ⟨A, lo, ne, u, hu⟩ := wide (I → C)
  refine ⟨A, lo, ne, fun f ↦ ?_⟩
  let b (i : I) := u fun g ↦ rep u f i (fun k _ ↦ g k) i
  let hist : I → C := wellFounded_lt.fix fun i t ↦ f (rep u f i t) b
  let x (i : I) := rep u f i (fun k _ ↦ hist k)
  have hhist (i : I) : hist i = f (x i) b := by
    apply (wellFounded_lt.fix_eq _ _)
  have valid (i : I) : options u f i (fun k _ ↦ rep u f k) (fun k _ ↦ hist k) (x i) := by
    change options _ _ _ _ _ (rep u f i _)
    rw [rep_eq]
    exact pickBranch_spec ⟨b, fun j hj ↦ ⟨rfl, (hhist j).symm⟩⟩
  have hs (i : I) : Split (x i) b i :=
    ⟨fun k hk ↦ (valid i k hk).1, hu (fun g ↦ rep u f i (fun k _ ↦ g k) i) hist⟩
  exact ⟨x, b, hs, fun i j hij ↦ ⟨⟨fun k hk ↦ ((hs i).1 k hk).trans ((hs j).1 k (hk.trans hij)).symm,
    ((hs j).1 i hij).symm ▸ (hs i).2⟩, ((valid j i hij).2).trans (hhist i)⟩⟩
end Fan

end EZ595
