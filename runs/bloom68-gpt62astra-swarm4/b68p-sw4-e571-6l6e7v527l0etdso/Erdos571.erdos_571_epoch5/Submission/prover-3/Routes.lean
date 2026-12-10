import FormalConjecturesUtil

/-! # Finite vertex sequences used in the upper-bound proof -/

namespace Erdos571.Routes
open Finset Function

abbrev Route (V : Type*) (j : ℕ) := Fin (j+1) → V

/-- The vertices of a route form a simple path in `G`. -/
def Valid {V : Type*} (G : SimpleGraph V) {j : ℕ} (p : Route V j) : Prop :=
  Injective p ∧ ∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)

abbrev first {V : Type*} {j : ℕ} (p : Route V j) : V := p 0
abbrev last {V : Type*} {j : ℕ} (p : Route V j) : V := p (Fin.last j)

/-- `seg p o l h` is the segment beginning at offset `o` with `l` edges. -/
def seg {V : Type*} {j : ℕ} (p : Route V j) (o l : ℕ) (h : o+l≤j) : Route V l :=
  fun i ↦ p ⟨o+i, by have := i.isLt; omega⟩

@[simp] lemma seg_apply {V : Type*} {j : ℕ} (p : Route V j) (o l : ℕ) (h : o+l≤j) (i : Fin (l+1)) :
    seg p o l h i = p ⟨o+i, by have := i.isLt; omega⟩ := rfl

lemma valid_seg {V : Type*} {j : ℕ} {G : SimpleGraph V} {p : Route V j} (hp : Valid G p)
    (o l : ℕ) (h : o+l≤j) : Valid G (seg p o l h) := by
  constructor
  · intro x y hxy; apply Fin.ext; have hxy' := congrArg Fin.val (hp.1 hxy); simp only at hxy'; omega
  · intro i; exact hp.2 ⟨o+i,by have := i.isLt; omega⟩

open scoped Classical in
/-- Fiber dictionary of endpoint values in a route family. -/
noncomputable def fiber {V : Type*} {j : ℕ} (P : Finset (Route V j)) (x y : V) : Finset (Route V j) :=
  P.filter fun p ↦ first p = x ∧ last p = y

@[simp] lemma mem_fiber {V : Type*} {j : ℕ} (P : Finset (Route V j)) (x y : V) (p : Route V j) :
    p ∈ fiber P x y ↔ p ∈ P ∧ first p = x ∧ last p = y := by
  classical
  exact mem_filter

/-- Every ordered endpoint pair supports at most `B` routes in `P`. -/
def Bounded {V : Type*} {j : ℕ} (P : Finset (Route V j)) (B : ℕ) :=
  ∀ x y, (fiber P x y).card ≤ B

/-- All positive-length subroutes through size `k` are listed in the specified family. -/
def Light {V : Type*} (F : (i : ℕ) → Finset (Route V i)) (k : ℕ) {j : ℕ} (p : Route V j) :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ o (h : o+i≤j), seg p o i h ∈ F i

/-- A route family permits the given pair to avoid any bounded exceptional set, away from ends. -/
def Avoids {V : Type*} {j : ℕ} (G : SimpleGraph V) (M : ℕ) (x y : V) :=
  ∀ S : Finset V, S.card ≤ M → ∃ p : Route V j, Valid G p ∧ first p = x ∧ last p = y ∧
    ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ S

end Erdos571.Routes
