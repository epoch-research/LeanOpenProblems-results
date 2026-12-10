import Submission.E713.LatinDefs

/-! Partial Latin rectangles and embeddings of their occupied rows into permutation rows. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin
noncomputable section
variable {R C S : Type*}

/-- Repeated symbols are disallowed in a row or column, but holes are allowed. -/
structure PLatin (L : R → C → Option S) : Prop where
  row_inj : ∀ {r c c' u}, L r c = some u → L r c' = some u → c = c'
  col_inj : ∀ {r r' c u}, L r c = some u → L r' c = some u → r = r'

/-- The four occupied cells of an intercalate; for equal rows this is just occupancy. -/
def PLPass (L : R → C → Option S) (r s : R) (c : C) : Prop :=
  ∃ c' u v, L r c = some u ∧ L s c' = some u ∧ L r c' = some v ∧ L s c = some v

variable [Fintype C]

/-- Genuine columns of a row. -/
def plFilled (L : R → C → Option S) (r : R) : Finset C :=
  univ.filter fun c => ∃ u, L r c = some u

/-- Testable columns on which this ordered pair passes, not counting holes. -/
def plPassCols (L : R → C → Option S) (r s : R) : Finset C := univ.filter (PLPass L r s)

/-- Raw number of passing ordered triples in `R × R × C`. -/
def plPassCount [Fintype R] (L : R → C → Option S) : ℕ :=
  ∑ r, ∑ s, (plPassCols L r s).card

/-- Common padded alphabet (both column and symbol copies embed into this type). -/
abbrev PLAlphabet (C S : Type*) [Fintype C] [Fintype S] :=
  Fin (max (Fintype.card C) (Fintype.card S))

/-- The complete row test on an actual retained subset, with the maps preserving every
original occupied entry in those rows and with the five bounds used by `roundRows`. -/
structure PLCompletion [Fintype S] (L : R → C → Option S) (δ : ℝ) where
  T : Finset R
  nonempty : T.Nonempty
  cols : C ↪ PLAlphabet C S
  syms : S ↪ PLAlphabet C S
  σ : T → Equiv.Perm (PLAlphabet C S)
  agrees : ∀ (r : T) {c u}, L r c = some u → σ r (cols c) = syms u
  filled : ∀ r : T, (1-δ)*(Fintype.card (PLAlphabet C S) : ℝ) ≤ (plFilled L r.val).card
  lower : (1-δ)*(Fintype.card (PLAlphabet C S) : ℝ) ≤ Fintype.card T
  upper : (Fintype.card T : ℝ) ≤ (1+δ)*(Fintype.card (PLAlphabet C S) : ℝ)
  coverage : (1-δ)*(Fintype.card (PLAlphabet C S) : ℝ)^2 ≤ ∑ x, (imageCard σ x : ℝ)
  separation : ∀ r s, r ≠ s → 1-δ ≤ dh (σ r) (σ s)
  inter : interDef σ ≤ δ

namespace PartialRows
variable {X : Type*} (L : R → C → Option S)

theorem pass_subset (r s : R) : plPassCols L r s ⊆ plFilled L r := by
  intro c hc
  obtain ⟨_,u,_,hu,_,_,_⟩ := (mem_filter.mp hc).2
  exact mem_filter.mpr ⟨mem_univ _,u,hu⟩

/-- Any labeling of columns and symbols by a common alphabet admits simultaneous
completion: each finite occupied row is a partial bijection between two subsets. -/
theorem extend_rows (hL : PLatin L) (e : C ↪ X) (f : S ↪ X) :
    ∃ p : R → Equiv.Perm X, ∀ (r : R) {c u}, L r c = some u → p r (e c) = f u := by
  have aux (r : R) : ∃ q : Equiv.Perm X, ∀ c u, L r c = some u → q (e c) = f u := by
    have occ (c : plFilled L r) : ∃ u, L r c = some u := (mem_filter.mp c.property).2
    choose g hg using occ
    have hinj : Function.Injective g := by
      intro a b h
      exact Subtype.ext (hL.row_inj (hg a) ((hg b).trans (congrArg some h.symm)))
    obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair
      (fun c : plFilled L r => e c.val) (fun c => f (g c))
      (e.injective.comp Subtype.val_injective) (f.injective.comp hinj)
    refine ⟨q, fun c u hcu => ?_⟩
    let a : plFilled L r := ⟨c, mem_filter.mpr ⟨mem_univ _,u,hcu⟩⟩
    exact (hq a).trans (congrArg f (Option.some.inj ((hg a).symm.trans hcu)))
  choose p hp using aux
  exact ⟨p,fun r _ _ h => hp r _ _ h⟩

end PartialRows
end
end E713.Latin
