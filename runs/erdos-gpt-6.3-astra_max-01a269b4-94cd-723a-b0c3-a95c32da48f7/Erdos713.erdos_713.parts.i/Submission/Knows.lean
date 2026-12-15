import Submission.Calculus

/-!
# Rank determination

`Knows d A B` means the rank of B over A is zero. This is used
without any uniqueness assumption on the values of the variables.
-/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {d : Finset V → ℝ} {A B C E : Finset V} {x y : V}

structure Knows (d : Finset V → ℝ) (A B : Finset V) : Prop where
  eq : d (A ∪ B) = d A

namespace Knows

lemma sub (h : B ⊆ A) : Knows d A B := ⟨by rw [union_eq_left.mpr h]⟩
lemma self (d : Finset V → ℝ) (A : Finset V) : Knows d A A := sub (Subset.refl _)
lemma mem (h : x ∈ A) : Knows d A {x} := sub (singleton_subset_iff.mpr h)
lemma singleton_iff : Knows d A {x} ↔ d (insert x A) = d A := by
  exact ⟨fun h => by dcalc [h.eq],fun h => ⟨by dcalc [h]⟩⟩

lemma up (h : Knows d A B) (D : IsDim d) (hs : A ⊆ C) : Knows d C B :=
  ⟨by dcalc [h.eq,D.dr B hs,D.up C B]⟩

lemma cut (h : Knows d A B) (D : IsDim d) (hs : C ⊆ B) : Knows d A C := by
  exact ⟨le_antisymm ((D.mono (union_subset_union_right hs)).trans_eq h.eq) (D.up ..)⟩

lemma get (h : Knows d A B) (D : IsDim d) (hx : x ∈ B) : Knows d A {x} :=
  h.cut D (singleton_subset_iff.mpr hx)

lemma le (h : Knows d A B) (D : IsDim d) : d B ≤ d A :=
  (D.mono (subset_union_right (s₁:=A) (s₂:=B))).trans_eq h.eq

lemma same (h : Knows d A B) (D : IsDim d) (g : Knows d B A) : d A = d B :=
  le_antisymm (g.le D) (h.le D)

lemma union (h : Knows d A B) (D : IsDim d) (g : Knows d A C) : Knows d A (B ∪ C) := by
  exact ⟨by dcalc [D.sm B C A,D.up A (B ∪ C),h.eq,g.eq]⟩

lemma pair (h : Knows d A {x}) (D : IsDim d) (g : Knows d A {y}) : Knows d A {x,y} :=
  singleton_union x {y} ▸ h.union D g

lemma cons (h : Knows d A {x}) (D : IsDim d) (g : Knows d A B) : Knows d A (insert x B) := by
  rw [← singleton_union]; exact h.union D g

lemma trans (h : Knows d A B) (D : IsDim d) (g : Knows d B C) : Knows d A C := by
  have e := g.up D (subset_union_right (s₁:=A))
  exact ⟨by dcalc [h.eq,e.eq,D.up A C,D.up (A ∪ C) B]⟩

lemma append (h : Knows d A B) (D : IsDim d) (C : Finset V) : Knows d (A ∪ C) (B ∪ C) :=
  (h.up D subset_union_left).union D (sub subset_union_right)

lemma both (h : Knows d A B) (D : IsDim d) (g : Knows d C E) : Knows d (A ∪ C) (B ∪ E) :=
  (h.up D subset_union_left).union D (g.up D subset_union_right)

lemma each (D : IsDim d) (h : ∀ x ∈ B, Knows d A {x}) : Knows d A B := by
  induction B using Finset.induction_on with
  | empty => exact sub (empty_subset _)
  | insert x B hn ih =>
    exact (h x (mem_insert_self ..)).cons D (ih fun y hy => h y (mem_insert_of_mem hy))

lemma replace (h : Knows d A B) (D : IsDim d) (g : Knows d B A) (C : Finset V) :
    d (A ∪ C) = d (B ∪ C) := (h.append D C).same D (g.append D C)

lemma cost (h : Knows d A B) (D : IsDim d) (C : Finset V) :
    d (B ∪ C) ≤ d (A ∪ C) := (h.append D C).le D

lemma covered (h : Knows d A B) (D : IsDim d) (hs : A ⊆ C) : d (B ∪ C) = d C := by
  dcalc [(h.up D hs).eq]

lemma indep (h : Knows d A B) (D : IsDim d) (g : Knows d C E)
    (hi : d (A ∪ C) = d A + d C) : d (B ∪ E) = d B + d E := by
  have h' : d ((A ∪ B) ∪ (C ∪ E)) = d (A ∪ B) + d (C ∪ E) := by
    dcalc [hi,h.eq,g.eq,D.up (A ∪ C) (B ∪ E),D.sub (A ∪ B) (C ∪ E)]
  exact D.indep_cut h' subset_union_right subset_union_right

/-- A variable independent of A remains independent of anything A knows. -/
lemma add (h : Knows d A B) (D : IsDim d) (hi : d (A ∪ C) = d A + d C) :
    d (B ∪ C) = d B + d C := h.indep D (self ..) hi

end Knows

/-- A version of submodularity where the common part need not be maximal. -/
lemma IsDim.bridge (D : IsDim d) (ha : C ⊆ A) (hb : C ⊆ B) :
    d (A ∪ B) + d C ≤ d A + d B :=
  (add_le_add le_rfl (D.mono (subset_inter ha hb))).trans (D.submod A B)

lemma IsDim.saturated (D : IsDim d) {a b : ℝ} (ha : d A ≤ a) (hb : d B ≤ b)
    (h : a+b ≤ d (A ∪ B)) : d A = a ∧ d B = b ∧ d (A ∪ B) = d A + d B := by
  have u := D.sub A B
  refine ⟨?_,?_,?_⟩ <;> linarith only [u,h,ha,hb]

lemma IsDim.indep1 (D : IsDim d) (h : d (insert x A) = d {x} + d A) (hs : B ⊆ A) :
    d (insert x B) = d {x} + d B := by dcalc [h,D.dr1 x hs,D.add1 x B]

lemma IsDim.ne_unit (_D : IsDim d) (hx : d {x} ≤ 1) (h : 2 ≤ d {x,y}) : x ≠ y := by
  rintro rfl
  dcalc [hx,h]

end EP713
