import Submission.PalettePrune
import Submission.PlanarSTFinal

/-! Dense directed rows after physical carrier, bad-pin and bad-axis removal. -/
namespace Erdos1083.PhysicalRows
open Finset
open scoped RealInnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable

variable {X : Type*}

/-- The set of terminal sites selected at a given pin. -/
def row (P : Finset X) (S : Finset (X×X)) (p : X) : Finset X := P.filter (fun x => (p,x) ∈ S)

/-- Retain only edges from `G` with neither a global nor a per-pin exclusion. -/
def kept (P G : Finset X) (discard : Finset (X×X)) (exclude : X → Finset X) :=
  P.offDiag.filter fun e => e.1 ∈ G ∧ e ∉ discard ∧ e.2 ∉ exclude e.1

lemma mem_kept {P G : Finset X} {discard : Finset (X×X)} {exclude : X → Finset X} {p x : X} :
    (p,x) ∈ kept P G discard exclude ↔
    (p ∈ P ∧ x ∈ P ∧ p≠x) ∧ p ∈ G ∧ (p,x) ∉ discard ∧ x ∉ exclude p := by
  simp only [kept, mem_filter, mem_offDiag]

theorem kept_subset (P G : Finset X) (D : Finset (X×X)) (B : X → Finset X) : kept P G D B ⊆ P.offDiag :=
  filter_subset ..

theorem row_avoids (P G : Finset X) (D : Finset (X×X)) (B : X → Finset X) (p : X) :
    ∀ x ∈ row P (kept P G D B) p, x ∉ B p :=
  fun _ hx => (mem_kept.mp (mem_filter.mp hx).2).2.2.2

/-- Multiplicity count independent of the ambient space's decidable equality instance. -/
def fiber {A : Type*} (P : Finset X) (S : Finset (X×X)) (p : X) (f : X → A) (a : A) : ℕ :=
  ((row P S p).filter (fun x => f x=a)).card

/-- Finite conservation inequality accounting for the entire good-pins times sites rectangle.
The discarded edges need not be disjoint from the exceptional rows. -/
theorem rectangle_le (P G : Finset X) (discard : Finset (X×X)) (exclude : X → Finset X) (hG : G ⊆ P) :
    G.card * P.card ≤ (kept P G discard exclude).card + discard.card + P.card + ∑ p ∈ G,(exclude p).card := by
  classical
  let B := G.biUnion (fun p => (exclude p).image (Prod.mk p))
  have hB : B.card ≤ ∑ p ∈ G,(exclude p).card := card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  have hcov : G ×ˢ P ⊆ ((kept P G discard exclude ∪ discard) ∪ P.diag) ∪ B := by
    intro ⟨p,x⟩ hpx
    obtain ⟨hp,hx⟩ := mem_product.mp hpx
    by_cases he : x ∈ exclude p
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ he⟩)
    apply mem_union_left
    by_cases hdiag : p = x
    · exact mem_union_right _ (mem_diag.mpr ⟨hG hp,hdiag⟩)
    apply mem_union_left
    by_cases hd : (p,x) ∈ discard
    · exact mem_union_right _ hd
    exact mem_union_left _ (mem_kept.mpr ⟨⟨hG hp,hx,hdiag⟩,hp,hd,he⟩)
  have hc := card_le_card hcov
  rw [card_product] at hc
  refine hc.trans ((card_union_le ..).trans (Nat.add_le_add ?_ hB))
  exact (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (by rw [diag_card]))

/-- Quantitative retention from the real rich-line bound. The same absolute threshold is
available in all dimensions, including when the per-direction fiber bound must remain fixed. -/
theorem dense_of_budget (P G : Finset X) (discard : Finset (X×X)) (exclude : X → Finset X) (hG : G ⊆ P)
    {s t : ℕ} (hGbig : P.card ≤ 2*G.card) (ht : 100000000 ≤ t) (hn : 256*(s+1) ≤ P.card)
    (hd : (discard.card:ℝ) ≤ 3000000*(P.card:ℝ)^2/t+4*P.card*(2*(s:ℝ)+1))
    (hr : ∀ p ∈ G, (exclude p).card*8 ≤ P.card) : P.card^2 ≤ 4*(kept P G discard exclude).card := by
  have h := rectangle_le P G discard exclude hG
  have hsize := card_le_card hG
  have hrow : (∑p ∈ G,(exclude p).card)*8 ≤ G.card*P.card := by
    rw [sum_mul]
    simpa using sum_le_sum hr
  have hh : (G.card:ℝ)*P.card ≤ (kept P G discard exclude).card+discard.card+P.card+∑p ∈ G,((exclude p).card:ℝ) := by exact_mod_cast h
  have hs : 256*((s:ℝ)+1) ≤ P.card := by exact_mod_cast hn
  have hrows : (∑p ∈ G,((exclude p).card:ℝ))*8 ≤ (G.card:ℝ)*P.card := by exact_mod_cast hrow
  have hpin : (P.card:ℝ) ≤ 2*G.card := by exact_mod_cast hGbig
  have hGle : (G.card:ℝ) ≤ P.card := by exact_mod_cast hsize
  have ht' : (100000000:ℝ) ≤ t := by exact_mod_cast ht
  have hsep : 3000000*(P.card:ℝ)^2/t ≤ (P.card:ℝ)^2/32 := by
    apply (div_le_iff₀ (by linarith : (0:ℝ)<t)).mpr
    nlinarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg (P.card:ℝ))]
  have hS : (0:ℝ) ≤ s := by positivity
  have ha := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) P.card)
  have hb := mul_le_mul_of_nonneg_right hpin (Nat.cast_nonneg (α:=ℝ) P.card)
  have hc := mul_le_mul_of_nonneg_right hGle (Nat.cast_nonneg (α:=ℝ) P.card)
  have hsn : (0:ℝ) ≤ s*(P.card:ℝ) := by positivity
  exact_mod_cast (show (P.card:ℝ)^2 ≤ 4*(kept P G discard exclude).card by nlinarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalize zero to zero, avoiding any auxiliary denominators in the statement. -/
def unitVec (v : E) : E := ‖v‖⁻¹ • v

theorem smul_unitVec (v : E) : ‖v‖ • unitVec v = v := by
  by_cases hv : v=0
  · simp [hv,unitVec]
  · rw [unitVec,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]

private lemma scaled_of_same_unit {v w : E} (h : unitVec v = unitVec w) : ∃ t : ℝ, v = t • w := by
  refine ⟨‖v‖*‖w‖⁻¹,?_⟩
  rw [mul_smul]
  change v = ‖v‖ • unitVec w
  rw [←h, smul_unitVec]

private lemma affine_line_of_same_unit {p x y : E} (h : unitVec (y-p) = unitVec (x-p)) :
    y ∈ affineSpan ℝ ({p,x}:Set E) := by
  obtain ⟨t,ht⟩ := scaled_of_same_unit h
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  exact ⟨t, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ←ht,sub_add_cancel]⟩

/-- All accepted endpoints in any affine direction lie on a single non-rich carrier. -/
theorem affine_fibers (P G : Finset E) (exclude : E → Finset E) (t : ℕ) (p u : E) :
    fiber P (kept P G (RichLinePrune.discarded P t) exclude) p (fun x => unitVec (x-p)) u ≤ t := by
  let S := kept P G (RichLinePrune.discarded P t) exclude
  let F := (row P S p).filter (fun x => unitVec (x-p)=u)
  change F.card ≤ t
  by_cases hF : F.Nonempty
  · obtain ⟨x,hx⟩ := hF
    have hx' := mem_filter.mp hx
    have hpx : (p,x) ∈ S := (mem_filter.mp hx'.1).2
    have hk := mem_filter.mp hpx
    have ht : ¬ t ≤ (P.filter (· ∈ affineSpan ℝ ({p,x}:Set E))).card := fun hc => hk.2.2.1
      (mem_filter.mpr ⟨hk.1,hc⟩)
    exact (card_le_card (show F ⊆ P.filter (· ∈ affineSpan ℝ ({p,x}:Set E)) from fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,
        affine_line_of_same_unit ((mem_filter.mp hy).2.trans hx'.2.symm)⟩)).trans (Nat.le_of_lt (not_le.mp ht))
  · simp [not_nonempty_iff_eq_empty.mp hF]

/-- Affine rich-line deletion, after arbitrary bounded row-wise exclusions at the good pins. -/
theorem affine_dense (P G : Finset E) (exclude : E → Finset E) {t : ℕ} (hG : G ⊆ P)
    (hGbig : P.card ≤ 2*G.card) (ht : 100000000 ≤ t) (hn : 256*(distinctDistances P+1) ≤ P.card)
    (hr : ∀ p ∈ G, (exclude p).card*8 ≤ P.card) :
    P.card^2 ≤ 4*(kept P G (RichLinePrune.discarded P t) exclude).card :=
  dense_of_budget P G _ exclude hG hGbig ht hn
    (PalettePrune.affine_discarded_bound PlanarST.partition2D _ (by omega)) hr

section Sphere
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The physical unit tangent direction, before any projective change of coordinates. -/
def tangentDir (p x : F) := unitVec (x-⟪p,x⟫ • p)

private lemma great_line_of_same_unit {p x y : F} (h : tangentDir p y = tangentDir p x) :
    y ∈ Submodule.span ℝ ({p,x}:Set F) := by
  obtain ⟨t,ht⟩ := scaled_of_same_unit h
  apply Submodule.mem_span_pair.mpr
  refine ⟨⟪p,y⟫ - t*⟪p,x⟫, t,?_⟩
  have hh : y = t • (x-⟪p,x⟫ • p) + ⟪p,y⟫ • p := sub_eq_iff_eq_add.mp ht
  calc _ = t • (x-⟪p,x⟫ • p) + ⟪p,y⟫ • p := by module
       _ = _ := hh.symm

/-- Spherical counterpart of `affine_fibers`; signed tangent duplicates across different
chord radii are retained, at a uniform multiplicity price. -/
theorem spherical_fibers (P G : Finset F) (exclude : F → Finset F) (t : ℕ) (p u : F) :
    fiber P (kept P G (ProjectivePrune.prDiscarded P t) exclude) p (tangentDir p) u ≤ t := by
  let S := kept P G (ProjectivePrune.prDiscarded P t) exclude
  let F' := (row P S p).filter (fun x => tangentDir p x=u)
  change F'.card ≤ t
  by_cases hF : F'.Nonempty
  · obtain ⟨x,hx⟩ := hF
    have hx' := mem_filter.mp hx
    have hpx : (p,x) ∈ S := (mem_filter.mp hx'.1).2
    have hk := mem_filter.mp hpx
    have ht : ¬ t ≤ (P.filter (· ∈ Submodule.span ℝ ({p,x}:Set F))).card := fun hc => hk.2.2.1
      (mem_filter.mpr ⟨hk.1,hc⟩)
    exact (card_le_card (show F' ⊆ P.filter (· ∈ Submodule.span ℝ ({p,x}:Set F)) from fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,
        great_line_of_same_unit ((mem_filter.mp hy).2.trans hx'.2.symm)⟩)).trans (Nat.le_of_lt (not_le.mp ht))
  · simp [not_nonempty_iff_eq_empty.mp hF]

/-- Spherical rich-carrier deletion, after arbitrary bounded row-wise exclusions at the good pins. -/
theorem spherical_dense (P G : Finset F) (hunit : ∀ x ∈ P, ‖x‖ = 1)
    (hanti : ∀ x ∈ P, -x ∉ P) (exclude : F → Finset F) {t : ℕ} (hG : G ⊆ P)
    (hGbig : P.card ≤ 2*G.card) (ht : 100000000 ≤ t) (hn : 256*(distinctDistances P+1) ≤ P.card)
    (hr : ∀ p ∈ G, (exclude p).card*8 ≤ P.card) :
    P.card^2 ≤ 4*(kept P G (ProjectivePrune.prDiscarded P t) exclude).card :=
  dense_of_budget P G _ exclude hG hGbig ht hn
    (PalettePrune.projective_discarded_bound PlanarST.partition2D _ hunit hanti (by omega)) hr

end Sphere
end
end Erdos1083.PhysicalRows
