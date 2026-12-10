import Submission.Erdos595.Comb
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Prod.Lex
import Mathlib.Order.PiLex

/-! Infrastructure for the two independent uses of the comb lemma. -/
namespace CorrelatedRows595
open Set Function
universe u
noncomputable section
variable {I A C : Type u}

abbrev Alpha (I C : Type u) := Set (I → C)

private theorem wide [Preorder I] [Nonempty C] (i : I) (f : (Iio i → C) → Alpha I C) :
    ¬ Surjective f := by
  classical
  intro hf
  apply cantor_surjective (fun h : I → C => f (fun j => h j.1))
  intro S
  obtain ⟨v, hv⟩ := hf S
  let h (j : I) := if hj : j < i then v ⟨j,hj⟩ else Classical.choice inferInstance
  have he : (fun j : Iio i => h j.1) = v := funext (fun j => by simp only [h, dif_pos (show j.val < i from j.property)])
  exact ⟨h, (congrArg f he).trans hv⟩

abbrev FS [LinearOrder I] [LinearOrder A] (x y : I → A) (i : I) :=
  SplitComb595.FirstSplit (A := fun _ : I => A) x y i

structure Diff [LT I] (x y : I → A) (i : I) : Prop where
  pre : ∀ k, k < i → x k = y k
  ne : x i ≠ y i

theorem Diff.symm [LT I] {x y : I → A} {i : I} (h : Diff x y i) : Diff y x i :=
  ⟨fun k hk => (h.pre k hk).symm, h.ne.symm⟩

theorem Diff.unique [LinearOrder I] {x y : I → A} {i j : I} (h : Diff x y i) (d : Diff x y j) : i = j := by
  rcases lt_trichotomy i j with hlt | eq | hgt
  · exact (h.ne (d.pre _ hlt)).elim
  · exact eq
  · exact (d.ne (h.pre _ hgt)).elim

theorem diffOfFS [LinearOrder I] [LinearOrder A] {x y : I → A} {i : I} (h : FS x y i) : Diff x y i :=
  ⟨h.1, h.2.ne⟩

theorem neOfFS [LinearOrder I] [LinearOrder A] {x y : I → A} {i : I} (h : FS x y i) : x ≠ y :=
  fun he => h.2.ne (congrFun he i)

/-- `A` need only be the indicated type with *any* linear order. -/
theorem comb (I C : Type u) [LinearOrder I] [WellFoundedLT I] [Nonempty C]
    [LinearOrder (Alpha I C)] (c : (I → Alpha I C) → (I → Alpha I C) → C) :
    ∃ (b : I → Alpha I C) (x : I → (I → Alpha I C)) (h : I → C),
      (∀ i, FS (x i) b i) ∧ (∀ i j, i < j → FS (x i) (x j) i) ∧
      (∀ i, c (x i) b = h i) ∧ ∀ i j, i < j → c (x i) (x j) = h i := by
  obtain ⟨b,x,h,pre,lt,stab,top⟩ := SplitComb595.product_comb
    (A := fun _ : I => Alpha I C) c (wide (I := I) (C := C))
  refine ⟨b,x,h,fun i => ⟨pre i,lt i⟩, fun i j hij => ⟨?_,?_⟩, top,stab⟩
  · exact fun k hk => (pre i k hk).trans (pre j k (hk.trans hij)).symm
  · rw [pre j i hij]; exact lt i

/-- An indexed (possibly redundant) menu of whole rows. -/
structure Menu (T P : Type u) where
  root : P → T
  heads : P → Set T
  avoidsSelf : ∀ p, root p ∉ heads p
  guard : ∀ p q, root q ∈ heads p → (heads p ∩ heads q).Subsingleton

/-- The shading is even allowed to be an arbitrary function of *ordered* pairs.
The base reads along the increasing order of the parametrization by `Y`. -/
def Menu.Rich {T P : Type u} (M : Menu T P) (D Y : Type u) [LT Y] : Prop :=
  ∀ g : T → T → D, ∃ (p : P) (e : Y → T) (d : D), Injective e ∧
    (∀ y, e y ∈ M.heads p) ∧ (∀ y, g (M.root p) (e y) = d) ∧
    ∀ y z, y < z → g (e y) (e z) = d

theorem ordered_repeat {X Z : Type u} [LinearOrder X] (f : X → Z) (hn : ¬ Injective f) :
    ∃ x y, x < y ∧ f x = f y := by
  classical
  by_contra! miss
  apply hn
  intro x y eq
  rcases lt_trichotomy x y with lt | h | gt
  · exact (miss _ _ lt eq).elim
  · exact h
  · exact (miss _ _ gt eq.symm).elim
end
end CorrelatedRows595
