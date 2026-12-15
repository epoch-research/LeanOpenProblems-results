import Submission.Model

/-! Counting digit conditions which depend on earlier digits. -/
namespace Erdos66.Book
open Finset Real
noncomputable section

variable (B : Book)

/-- The digit test at position `i`, once its lower priorities are fixed to
those of `x`, passes between `l i` and `u i` residues. -/
def Tests (I : Finset ℕ) (E : ℕ → ℤ → Prop) (l u : ℕ → ℝ) : Prop :=
  ∀ i ∈ I, ∀ x : ℤ, ∃ S : Finset (ZMod (B.D i)),
    (∀ y, B.Same (B.pred I i) y x → (E i y ↔ (y : ZMod (B.D i)) ∈ S)) ∧
    0 ≤ l i ∧ l i ≤ S.card ∧ (S.card:ℝ) ≤ u i

open scoped Classical in
def Ctr (I : Finset ℕ) (E : ℤ → Prop) : Finset ℤ :=
  (Ico (0:ℤ) (B.moduli I : ℤ)).filter E

def PeriodTree : Prop := ∀ (B : Book) (I : Finset ℕ) (E : ℕ → ℤ → Prop) (l u : ℕ → ℝ),
  B.Tests I E l u → ∀ x : ℤ,
  (pcount (B.moduli I) (fun y ↦ ∀ i ∈ I, E i y) x : ℝ) ∈
    Set.Icc (∏ i ∈ I, l i) (∏ i ∈ I, u i)

/-- A bound on the number of different continuations at each digit. -/
def Branch (I : Finset ℕ) (E : ℤ → Prop) (w : ℕ → ℕ) : Prop :=
  ∀ i ∈ I, ∀ z : ℤ, ∃ S : Finset (ZMod (B.D i)), S.card ≤ w i ∧
    ∀ x, E x → B.Same (B.pred I i) x z → (x : ZMod (B.D i)) ∈ S

/-- All possible residue classes for values with the stated property. -/
def residues (I : Finset ℕ) (E : ℤ → Prop) : Finset ℤ :=
  B.Ctr I (fun r ↦ ∃ x, E x ∧ B.Same I x r)

/-- In a short comparison, each endpoint of the window moves by at most one. -/
structure Aligned (a b : ℕ) : Prop where
  lo : B.lo a ≤ B.lo b
  hi : B.hi a ≤ B.hi b
  gap : B.lo b ≤ B.hi a
  left : B.lo b ≤ B.lo a + 1
  right : B.hi b ≤ B.hi a + 1

lemma Geo.align {B : Book} {q : Params} {a b : ℕ} (h : B.Geo q a b)
    (hd : (b:ℝ)-a ≤ q.c*b) : B.Aligned a b :=
  ⟨h.lower, h.upper, h.overlap, (h.short hd).1, (h.short hd).2⟩

/-- Pairs solving the common digit equations only. -/
def joint (τ : Table) (a b : ℕ) (n x : ℤ) : Prop :=
  ∀ i ∈ B.common a b, B.passes τ a i x ∧ B.passes τ b i (n-x)

/-- The set of digits of a representation used to calculate all common tags. -/
def paths (τ : Table) (a b : ℕ) (n : ℤ) : Finset ℤ :=
  B.Ctr (B.common a b) (B.joint τ a b n)

end
end Erdos66.Book
