import Submission.Proof.Chord
import Mathlib.Data.Sym.Card
import Mathlib.Algebra.Polynomial.BigOperators

/-! # The filtered chord product

The factors are indexed by *unordered* pairs of distinct pins. The length
cutoff excludes roots from chords that have no real unit-circle centers.
We compute the multiplicity at every complex point, including diameters.
-/

namespace Audit104.PairRoots

open Polynomial

noncomputable section

/-- Distinct unordered pin pairs, each occurring once. -/
def edges (P : Finset ℂ) : Finset (Sym2 ℂ) := P.sym2.filter (fun e ↦ ¬e.IsDiag)

@[simp] theorem mk_mem_edges {a b : ℂ} {P : Finset ℂ} :
    s(a,b) ∈ edges P ↔ a ∈ P ∧ b ∈ P ∧ a ≠ b := by
  simp [edges, and_assoc]

@[simp] theorem card_edges (P : Finset ℂ) : (edges P).card = P.card.choose 2 := by
  rw [edges, Finset.sym2_eq_image, Sym2.filter_image_mk_not_isDiag, Sym2.card_image_offDiag]

/-- Euclidean distance of the two ends of an unordered pair. -/
def length : Sym2 ℂ → ℝ := Sym2.lift ⟨fun a b ↦ ‖a-b‖, norm_sub_rev⟩

@[simp] theorem length_mk (a b : ℂ) : length s(a,b) = ‖a-b‖ := rfl

/-- The chord quadratic is unchanged when its two ends are exchanged. -/
def factor : Sym2 ℂ → ℂ[X] := Sym2.lift ⟨chord, chord_symm⟩

@[simp] theorem factor_mk (a b : ℂ) : factor s(a,b) = chord a b := rfl

theorem factor_monic (e : Sym2 ℂ) : (factor e).Monic := e.ind chord_monic

@[simp] theorem natDegree_factor (e : Sym2 ℂ) : (factor e).natDegree = 2 :=
  e.ind natDegree_chord

/-- Only pairs that can lie on a unit circle are used. -/
def eligible (P : Finset ℂ) : Finset (Sym2 ℂ) := (edges P).filter (fun e ↦ length e ≤ 2)

/-- Pins at distance exactly one from the site `z`. -/
def incident (P : Finset ℂ) (z : ℂ) : Finset ℂ := P.filter fun a ↦ ‖a-z‖ = 1

/-- Diameter pairs among the incident pins. -/
def diameters (P : Finset ℂ) (z : ℂ) : Finset (Sym2 ℂ) :=
  (edges (incident P z)).filter fun e ↦ length e = 2

/-- Product of the monic quadratics for all eligible pairs. -/
def product (P : Finset ℂ) : ℂ[X] := ∏ e ∈ eligible P, factor e

theorem product_monic (P : Finset ℂ) : (product P).Monic :=
  monic_prod_of_monic _ _ fun e _ ↦ factor_monic e

theorem product_ne_zero (P : Finset ℂ) : product P ≠ 0 := (product_monic P).ne_zero

@[simp] theorem natDegree_product (P : Finset ℂ) : (product P).natDegree = (eligible P).card * 2 := by
  rw [product, natDegree_prod_of_monic _ _ (fun e _ ↦ factor_monic e)]
  simp

theorem edges_incident_subset {P : Finset ℂ} {z : ℂ} : edges (incident P z) ⊆ eligible P := by
  apply Sym2.ind
  intro a b h
  obtain ⟨ha,hb,hab⟩ := mk_mem_edges.mp h
  obtain ⟨haP,haz⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbP,hbz⟩ := Finset.mem_filter.mp hb
  refine Finset.mem_filter.mpr ⟨mk_mem_edges.mpr ⟨haP,hbP,hab⟩, ?_⟩
  have ht : dist a b ≤ dist a z + dist b z := dist_triangle_right _ _ _
  simp only [dist_eq_norm, haz, hbz] at ht
  simpa only [length_mk, one_add_one_eq_two] using ht

private lemma rootMultiplicity_prod (S : Finset (Sym2 ℂ)) (z : ℂ) :
    (∏ e ∈ S, factor e).rootMultiplicity z = ∑ e ∈ S, (factor e).rootMultiplicity z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [rootMultiplicity_mul (mul_ne_zero (factor_monic a).ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun e _ ↦ (factor_monic e).ne_zero))), ih]

private lemma rootMultiplicity_factor {P : Finset ℂ} {z : ℂ} : ∀ e ∈ eligible P,
    (factor e).rootMultiplicity z = (if e ∈ edges (incident P z) then 1 else 0) +
      (if e ∈ diameters P z then 1 else 0) := by
  apply Sym2.ind
  intro a b he
  obtain ⟨habP, hd⟩ := Finset.mem_filter.mp he
  obtain ⟨haP,hbP,hab⟩ := mk_mem_edges.mp habP
  rw [factor_mk, rootMultiplicity_chord hab hd]
  simp only [diameters, Finset.mem_filter, mk_mem_edges, incident, haP, hbP,
    true_and, length_mk]
  split <;> split <;> simp_all

/-- Every pair of incident pins contributes one root. A diameter contributes one extra copy. -/
theorem rootMultiplicity_product (P : Finset ℂ) (z : ℂ) :
    (product P).rootMultiplicity z = (incident P z).card.choose 2 + (diameters P z).card := by
  classical
  rw [product, rootMultiplicity_prod, ← card_edges]
  have h₁ : edges (incident P z) ⊆ eligible P := edges_incident_subset
  have h₂ : diameters P z ⊆ eligible P := (Finset.filter_subset ..).trans h₁
  rw [Finset.sum_congr rfl (rootMultiplicity_factor (z := z)), Finset.sum_add_distrib,
    Finset.sum_boole, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr h₁, Finset.inter_eq_right.mpr h₂]
  simp

/-- The threshold three distinguishes genuine rich sites, even at diameters. -/
theorem three_le_rootMultiplicity_product_iff (P : Finset ℂ) (z : ℂ) :
    3 ≤ (product P).rootMultiplicity z ↔ 3 ≤ (incident P z).card := by
  rw [rootMultiplicity_product]
  have ht : (diameters P z).card ≤ (incident P z).card.choose 2 := by
    rw [← card_edges]; exact Finset.card_filter_le ..
  constructor
  · intro h
    by_contra! h'
    have hi := Nat.choose_le_choose 2 (show (incident P z).card ≤ 2 by omega)
    norm_num at hi
    omega
  · intro h
    have hi := Nat.choose_le_choose 2 h
    exact le_add_right hi

end
end Audit104.PairRoots
