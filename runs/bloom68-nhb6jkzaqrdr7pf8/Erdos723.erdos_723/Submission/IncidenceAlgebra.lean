import FormalConjecturesUtil

/-!
# Incidence Algebra and Grid Identities for Finite Projective Planes

This file establishes the fundamental affine grid bijection
`AffinePts l₀ ≃ Pencil l₀ p₁ × Pencil l₀ p₂` and the pairwise-independent variance
identities for pencil projections in a finite projective plane.
-/

open Configuration
open Finset
open scoped BigOperators

namespace Erdos723

set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

/-- The affine points outside a fixed line `l₀ : L`. -/
abbrev AffinePts (l₀ : L) : Type _ := { x : P // x ∉ l₀ }

/-- The pencil of lines through a point `p` other than `l₀`. -/
abbrev Pencil (l₀ : L) (p : P) : Type _ := { l : L // p ∈ l ∧ l ≠ l₀ }

lemma affinePt_ne_of_mem {l₀ : L} (x : AffinePts l₀) {p : P} (hp : p ∈ l₀) :
    x.1 ≠ p := by
  intro h
  exact x.2 (h ▸ hp)

lemma mkLine_ne_of_affinePt {l₀ : L} (x : AffinePts l₀) {p : P} (hp : p ∈ l₀) :
    HasLines.mkLine (L := L) (affinePt_ne_of_mem x hp) ≠ l₀ := by
  intro h
  have hx := (HasLines.mkLine_ax (L := L) (affinePt_ne_of_mem x hp)).1
  rw [h] at hx
  exact x.2 hx

/-- Projection of an affine point `x ∉ l₀` onto the pencil of lines through `p ∈ l₀`. -/
noncomputable def proj (l₀ : L) (p : P) (hp : p ∈ l₀) (x : AffinePts l₀) : Pencil l₀ p :=
  ⟨HasLines.mkLine (L := L) (affinePt_ne_of_mem x hp),
   (HasLines.mkLine_ax (L := L) (affinePt_ne_of_mem x hp)).2,
   mkLine_ne_of_affinePt x hp⟩

lemma mem_proj_self {l₀ : L} {p : P} (hp : p ∈ l₀) (x : AffinePts l₀) :
    x.1 ∈ (proj l₀ p hp x).1 :=
  (HasLines.mkLine_ax (L := L) (affinePt_ne_of_mem x hp)).1

lemma proj_eq_iff {l₀ : L} {p : P} (hp : p ∈ l₀) (x : AffinePts l₀) (l : Pencil l₀ p) :
    proj l₀ p hp x = l ↔ x.1 ∈ l.1 := by
  constructor
  · intro h
    rw [← h]
    exact mem_proj_self hp x
  · intro hx
    ext
    exact (Nondegenerate.eq_or_eq (mem_proj_self hp x) (proj l₀ p hp x).2.1 hx l.2.1).resolve_left
      (affinePt_ne_of_mem x hp)

lemma pencil_line_ne {l₀ : L}
    {p₁ p₂ : P} (h1 : p₁ ∈ l₀) (h2 : p₂ ∈ l₀) (hne : p₁ ≠ p₂)
    (l₁ : Pencil l₀ p₁) (l₂ : Pencil l₀ p₂) : l₁.1 ≠ l₂.1 := by
  intro h
  have hp₂_in_l₁ : p₂ ∈ l₁.1 := h ▸ l₂.2.1
  have hl₁_eq : l₁.1 = l₀ :=
    (Nondegenerate.eq_or_eq l₁.2.1 hp₂_in_l₁ h1 h2).resolve_left hne
  exact l₁.2.2 hl₁_eq

lemma mkPoint_not_mem_base {l₀ : L} {p₁ p₂ : P} (h1 : p₁ ∈ l₀) (h2 : p₂ ∈ l₀) (hne : p₁ ≠ p₂)
    (l₁ : Pencil l₀ p₁) (l₂ : Pencil l₀ p₂) :
    HasPoints.mkPoint (P := P) (pencil_line_ne h1 h2 hne l₁ l₂) ∉ l₀ := by
  intro hx
  let hne_l := pencil_line_ne h1 h2 hne l₁ l₂
  have hx₁ := (HasPoints.mkPoint_ax (P := P) hne_l).1
  have hx₂ := (HasPoints.mkPoint_ax (P := P) hne_l).2
  have hxp₁ : HasPoints.mkPoint (P := P) hne_l = p₁ :=
    (Nondegenerate.eq_or_eq hx₁ l₁.2.1 hx h1).resolve_right l₁.2.2
  have hp₁_in_l₂ : p₁ ∈ l₂.1 := hxp₁ ▸ hx₂
  have hl₂_eq : l₂.1 = l₀ :=
    (Nondegenerate.eq_or_eq hp₁_in_l₂ l₂.2.1 h1 h2).resolve_left hne
  exact l₂.2.2 hl₂_eq

/-- The fundamental grid bijection `AffinePts l₀ ≃ Pencil l₀ p₁ × Pencil l₀ p₂` for any
two distinct points `p₁ ≠ p₂` on `l₀`. -/
noncomputable def gridEquiv {l₀ : L} {p₁ p₂ : P} (h1 : p₁ ∈ l₀) (h2 : p₂ ∈ l₀) (hne : p₁ ≠ p₂) :
    AffinePts l₀ ≃ Pencil l₀ p₁ × Pencil l₀ p₂ where
  toFun x := (proj l₀ p₁ h1 x, proj l₀ p₂ h2 x)
  invFun ll := ⟨HasPoints.mkPoint (P := P) (pencil_line_ne h1 h2 hne ll.1 ll.2),
                mkPoint_not_mem_base h1 h2 hne ll.1 ll.2⟩
  left_inv x := by
    ext
    let hne_l := pencil_line_ne h1 h2 hne (proj l₀ p₁ h1 x) (proj l₀ p₂ h2 x)
    exact (Nondegenerate.eq_or_eq
      (HasPoints.mkPoint_ax (P := P) hne_l).1 (mem_proj_self h1 x)
      (HasPoints.mkPoint_ax (P := P) hne_l).2 (mem_proj_self h2 x)).resolve_right hne_l
  right_inv ll := by
    ext
    · rw [← Subtype.ext_iff, proj_eq_iff]
      exact (HasPoints.mkPoint_ax (P := P) (pencil_line_ne h1 h2 hne ll.1 ll.2)).1
    · rw [← Subtype.ext_iff, proj_eq_iff]
      exact (HasPoints.mkPoint_ax (P := P) (pencil_line_ne h1 h2 hne ll.1 ll.2)).2

lemma card_pencil {l₀ : L} {p : P} (hp : p ∈ l₀) :
    Fintype.card (Pencil l₀ p) = ProjectivePlane.order P L := by
  rw [← Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (p ∈ ·) (· ≠ l₀)),
    Fintype.card_subtype_compl fun x : Subtype (p ∈ ·) => x.val = l₀, ← Nat.card_eq_fintype_card]
  refine tsub_eq_of_eq_add ((ProjectivePlane.lineCount_eq L p).trans ?_)
  rw [← Fintype.card_subtype_eq (⟨l₀, hp⟩ : { l : L // p ∈ l })]
  simp_rw [Subtype.ext_iff]

lemma one_lt_card_on_line (l₀ : L) : 1 < Fintype.card { p : P // p ∈ l₀ } := by
  have h2 := ProjectivePlane.two_lt_pointCount P l₀
  rw [pointCount, Nat.card_eq_fintype_card] at h2
  omega

lemma exists_mem_line (l₀ : L) : ∃ p : P, p ∈ l₀ := by
  have hpos : 0 < Fintype.card { p : P // p ∈ l₀ } := zero_lt_one.trans (one_lt_card_on_line l₀)
  obtain ⟨⟨p, hp⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨p, hp⟩

lemma exists_ne_on_line (l₀ : L) (p₁ : P) : ∃ p₂ : P, p₂ ∈ l₀ ∧ p₁ ≠ p₂ := by
  by_cases hp₁ : p₁ ∈ l₀
  · obtain ⟨⟨p₂, hp₂⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card (one_lt_card_on_line l₀) ⟨p₁, hp₁⟩
    exact ⟨p₂, hp₂, fun h => hne (Subtype.ext h.symm)⟩
  · obtain ⟨p₂, hp₂⟩ := exists_mem_line l₀
    exact ⟨p₂, hp₂, fun h => hp₁ (h ▸ hp₂)⟩

lemma card_affinePts (l₀ : L) :
    Fintype.card (AffinePts l₀) = (ProjectivePlane.order P L) ^ 2 := by
  obtain ⟨p₁, hp₁⟩ := exists_mem_line l₀
  obtain ⟨p₂, hp₂, hne⟩ := exists_ne_on_line l₀ p₁
  rw [Fintype.card_congr (gridEquiv hp₁ hp₂ hne), Fintype.card_prod,
    card_pencil hp₁, card_pencil hp₂, sq]

/-- 2-Pencil Independence Identity: For any two distinct points `p₁ ≠ p₂` on `l₀`, functions pulled
back along the projections `proj l₀ p₁` and `proj l₀ p₂` are uncorrelated over `AffinePts l₀`. -/
lemma sum_mul_proj {R : Type*} [CommSemiring R] {l₀ : L} {p₁ p₂ : P}
    (h1 : p₁ ∈ l₀) (h2 : p₂ ∈ l₀) (hne : p₁ ≠ p₂)
    (f₁ : Pencil l₀ p₁ → R) (f₂ : Pencil l₀ p₂ → R) :
    (∑ x : AffinePts l₀, f₁ (proj l₀ p₁ h1 x) * f₂ (proj l₀ p₂ h2 x)) =
      (∑ l₁ : Pencil l₀ p₁, f₁ l₁) * (∑ l₂ : Pencil l₀ p₂, f₂ l₂) := by
  rw [Fintype.sum_equiv (gridEquiv h1 h2 hne)
      (fun x => f₁ (proj l₀ p₁ h1 x) * f₂ (proj l₀ p₂ h2 x))
      (fun ll => f₁ ll.1 * f₂ ll.2) (fun _ => rfl),
    Fintype.sum_prod_type, ← sum_mul_sum]

/-- 1-Pencil Fiber Sum Identity: Every line in `Pencil l₀ p` contains `n = order P L` affine points. -/
lemma sum_proj {R : Type*} [CommSemiring R] {l₀ : L} {p : P} (hp : p ∈ l₀)
    (f : Pencil l₀ p → R) :
    (∑ x : AffinePts l₀, f (proj l₀ p hp x)) =
      (ProjectivePlane.order P L : R) * (∑ l : Pencil l₀ p, f l) := by
  obtain ⟨p₂, hp₂, hne⟩ := exists_ne_on_line l₀ p
  have h := sum_mul_proj hp hp₂ hne f (fun _ => (1 : R))
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul, card_pencil hp₂] at h
  rw [h, mul_comm]

/-- Unified 2-Pencil Inner Product Formula over `AffinePts l₀` for any `p, q ∈ l₀` (equal or distinct). -/
lemma sum_mul_proj_general {R : Type*} [CommRing R] {l₀ : L}
    (p q : { pt : P // pt ∈ l₀ })
    (f : ∀ pt : { pt : P // pt ∈ l₀ }, Pencil l₀ pt.1 → R) :
    (∑ x : AffinePts l₀, f p (proj l₀ p.1 p.2 x) * f q (proj l₀ q.1 q.2 x)) =
      (∑ l₁ : Pencil l₀ p.1, f p l₁) * (∑ l₂ : Pencil l₀ q.1, f q l₂) +
      if p = q then
        (ProjectivePlane.order P L : R) * (∑ l : Pencil l₀ p.1, f p l * f p l) -
          (∑ l : Pencil l₀ p.1, f p l) * (∑ l : Pencil l₀ p.1, f p l)
      else 0 := by
  split_ifs with hpq
  · subst hpq
    rw [add_sub_cancel, ← sum_proj p.2 (fun l => f p l * f p l)]
  · rw [add_zero]
    exact sum_mul_proj p.2 q.2 (fun h => hpq (Subtype.ext h)) (f p) (f q)

/-- The General Pairwise-Independent Sum-of-Squares Identity on `AffinePts l₀`:
For any subset `S` of points on `l₀` and any family of functions `f p` on `Pencil l₀ p`,
`∑ x, (∑ p ∈ S, f p (proj p x))^2 = (∑ p ∈ S, ∑ l, f p l)^2 + ∑ p ∈ S, (n * ∑ l, (f p l)^2 - (∑ l, f p l)^2)`. -/
theorem sum_sq_sum_proj {R : Type*} [CommRing R] {l₀ : L}
    (S : Finset { pt : P // pt ∈ l₀ })
    (f : ∀ pt : { pt : P // pt ∈ l₀ }, Pencil l₀ pt.1 → R) :
    (∑ x : AffinePts l₀, (∑ p ∈ S, f p (proj l₀ p.1 p.2 x)) ^ 2) =
      (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l) ^ 2 +
      ∑ p ∈ S, ((ProjectivePlane.order P L : R) * (∑ l : Pencil l₀ p.1, (f p l) ^ 2) -
        (∑ l : Pencil l₀ p.1, f p l) ^ 2) := by
  simp_rw [sq]
  conv_lhs =>
    arg 2; ext x
    rw [sum_mul_sum]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext p
    rw [sum_comm]
  simp_rw [sum_mul_proj_general, sum_add_distrib, ← sum_mul_sum]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [sum_ite_eq S p, if_pos hp]

/-- Shifted Pairwise-Independent Variance Identity on `AffinePts l₀`:
`∑ x, (∑ p ∈ S, f p (proj p x) - M)^2 = (∑ p ∈ S, ∑ l, f p l - n * M)^2 + ∑ p ∈ S, (n * ∑ l, (f p l)^2 - (∑ l, f p l)^2)`. -/
theorem sum_sq_sum_proj_sub {R : Type*} [CommRing R] {l₀ : L}
    (S : Finset { pt : P // pt ∈ l₀ })
    (f : ∀ pt : { pt : P // pt ∈ l₀ }, Pencil l₀ pt.1 → R) (M : R) :
    (∑ x : AffinePts l₀, (∑ p ∈ S, f p (proj l₀ p.1 p.2 x) - M) ^ 2) =
      ((∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l) - (ProjectivePlane.order P L : R) * M) ^ 2 +
      ∑ p ∈ S, ((ProjectivePlane.order P L : R) * (∑ l : Pencil l₀ p.1, (f p l) ^ 2) -
        (∑ l : Pencil l₀ p.1, f p l) ^ 2) := by
  have h1 : (∑ x : AffinePts l₀, ∑ p ∈ S, f p (proj l₀ p.1 p.2 x)) =
      (ProjectivePlane.order P L : R) * ∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun p _ => sum_proj p.2 (f p)
  have hsub : ∀ x : AffinePts l₀,
      (∑ p ∈ S, f p (proj l₀ p.1 p.2 x) - M) ^ 2 =
        (∑ p ∈ S, f p (proj l₀ p.1 p.2 x)) ^ 2 -
          2 * M * (∑ p ∈ S, f p (proj l₀ p.1 p.2 x)) + M ^ 2 := fun _ => by ring
  simp_rw [hsub]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, sum_sq_sum_proj,
    sum_const, card_univ, card_affinePts, nsmul_eq_mul, Nat.cast_pow]
  ring

/-- Fiberwise Line Sum Identity: For any line `l₁ : Pencil l₀ p₀.1` through `p₀ ∈ S`, summing
`∑ p ∈ S, f p (proj p x)` over the `n` affine points `x` on `l₁` yields
`n * f p₀ l₁ + ∑ p ∈ S.erase p₀, ∑ l, f p l`. -/
theorem sum_fiber_sum_proj {R : Type*} [CommRing R] {l₀ : L}
    (S : Finset { pt : P // pt ∈ l₀ })
    (p₀ : { pt : P // pt ∈ l₀ }) (hp₀ : p₀ ∈ S) (l₁ : Pencil l₀ p₀.1)
    (f : ∀ pt : { pt : P // pt ∈ l₀ }, Pencil l₀ pt.1 → R) :
    (∑ x : AffinePts l₀,
        if proj l₀ p₀.1 p₀.2 x = l₁ then ∑ p ∈ S, f p (proj l₀ p.1 p.2 x) else 0) =
      (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l) +
        ((ProjectivePlane.order P L : R) * f p₀ l₁ - ∑ l : Pencil l₀ p₀.1, f p₀ l) := by
  have hterm : ∀ p ∈ S,
      (∑ x : AffinePts l₀,
          if proj l₀ p₀.1 p₀.2 x = l₁ then f p (proj l₀ p.1 p.2 x) else 0) =
        (∑ l : Pencil l₀ p.1, f p l) +
          if p₀ = p then
            (ProjectivePlane.order P L : R) * f p₀ l₁ - ∑ l : Pencil l₀ p₀.1, f p₀ l
          else 0 := by
    intro p hp
    split_ifs with hpq
    · subst hpq
      have h := sum_proj p₀.2 (fun l => if l = l₁ then f p₀ l else 0)
      simp only [sum_ite_eq', mem_univ, ↓reduceIte] at h
      rw [h]
      ring
    · have h := sum_mul_proj p₀.2 p.2 (fun h => hpq (Subtype.ext h))
        (fun l => if l = l₁ then (1 : R) else 0) (f p)
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte, one_mul] at h
      rw [h, add_zero]
  have hite : ∀ x : AffinePts l₀,
      (if proj l₀ p₀.1 p₀.2 x = l₁ then ∑ p ∈ S, f p (proj l₀ p.1 p.2 x) else 0) =
        ∑ p ∈ S, if proj l₀ p₀.1 p₀.2 x = l₁ then f p (proj l₀ p.1 p.2 x) else 0 := by
    intro x
    split_ifs <;> simp
  simp_rw [hite]
  rw [sum_comm, sum_congr rfl hterm, sum_add_distrib, sum_ite_eq S p₀, if_pos hp₀]

/-- For two distinct affine points `x ≠ y`, the unique line `mkLine (x ≠ y)` is not `l₀`. -/
lemma mkLine_affinePts_ne {l₀ : L} {x y : AffinePts l₀} (hxy : x.1 ≠ y.1) :
    HasLines.mkLine (L := L) hxy ≠ l₀ := by
  intro h
  have hx := (HasLines.mkLine_ax (L := L) hxy).1
  rw [h] at hx
  exact x.2 hx

/-- The unique point on `l₀` collinear with two distinct affine points `x ≠ y`. -/
noncomputable def dirPt {l₀ : L} {x y : AffinePts l₀} (hxy : x.1 ≠ y.1) :
    { pt : P // pt ∈ l₀ } :=
  ⟨HasPoints.mkPoint (P := P) (mkLine_affinePts_ne hxy),
   (HasPoints.mkPoint_ax (P := P) (mkLine_affinePts_ne hxy)).2⟩

/-- Two distinct affine points `x ≠ y` have the same projection from `p ∈ l₀` if and only if
`p` is the unique direction point `dirPt hxy` where the line `xy` meets `l₀`. -/
lemma proj_eq_proj_iff_of_ne {l₀ : L} {x y : AffinePts l₀} (hxy : x.1 ≠ y.1)
    (p : { pt : P // pt ∈ l₀ }) :
    proj l₀ p.1 p.2 x = proj l₀ p.1 p.2 y ↔ p = dirPt hxy := by
  let lxy := HasLines.mkLine (L := L) hxy
  have hx_lxy : x.1 ∈ lxy := (HasLines.mkLine_ax (L := L) hxy).1
  have hy_lxy : y.1 ∈ lxy := (HasLines.mkLine_ax (L := L) hxy).2
  have hlxy_ne : lxy ≠ l₀ := mkLine_affinePts_ne hxy
  have hdir_lxy : (dirPt hxy).1 ∈ lxy := (HasPoints.mkPoint_ax (P := P) hlxy_ne).1
  constructor
  · intro hproj
    have hy_in : y.1 ∈ (proj l₀ p.1 p.2 x).1 := by
      rw [hproj]
      exact mem_proj_self p.2 y
    have hl_eq : (proj l₀ p.1 p.2 x).1 = lxy :=
      (Nondegenerate.eq_or_eq (mem_proj_self p.2 x) hy_in hx_lxy hy_lxy).resolve_left hxy
    have hp_lxy : p.1 ∈ lxy := hl_eq ▸ (proj l₀ p.1 p.2 x).2.1
    ext
    exact (Nondegenerate.eq_or_eq hp_lxy hdir_lxy p.2 (dirPt hxy).2).resolve_right hlxy_ne
  · rintro rfl
    apply Subtype.ext
    have h1 : (proj l₀ (dirPt hxy).1 (dirPt hxy).2 x).1 = lxy :=
      (Nondegenerate.eq_or_eq (mem_proj_self (dirPt hxy).2 x)
        (proj l₀ (dirPt hxy).1 (dirPt hxy).2 x).2.1 hx_lxy hdir_lxy).resolve_left
        (affinePt_ne_of_mem x (dirPt hxy).2)
    have h2 : (proj l₀ (dirPt hxy).1 (dirPt hxy).2 y).1 = lxy :=
      (Nondegenerate.eq_or_eq (mem_proj_self (dirPt hxy).2 y)
        (proj l₀ (dirPt hxy).1 (dirPt hxy).2 y).2.1 hy_lxy hdir_lxy).resolve_left
        (affinePt_ne_of_mem y (dirPt hxy).2)
    exact h1.trans h2.symm

lemma card_on_line (l₀ : L) :
    Fintype.card { pt : P // pt ∈ l₀ } = ProjectivePlane.order P L + 1 := by
  rw [← Nat.card_eq_fintype_card, ← pointCount, ProjectivePlane.pointCount_eq]

/-- Counting coincidences of projections across all `n + 1` points `p ∈ l₀`. -/
lemma sum_boole_proj_eq_proj {R : Type*} [Semiring R] {l₀ : L}
    (x y : AffinePts l₀) :
    (∑ p : { pt : P // pt ∈ l₀ },
        if proj l₀ p.1 p.2 x = proj l₀ p.1 p.2 y then (1 : R) else 0) =
      (if x = y then (ProjectivePlane.order P L : R) else 0) + 1 := by
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, sum_const, card_univ, card_on_line, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one]
  · have hxy_val : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    rw [if_neg hxy, zero_add]
    simp_rw [proj_eq_proj_iff_of_ne hxy_val]
    rw [sum_ite_eq' univ (dirPt hxy_val), if_pos (mem_univ _)]

/-- The line sum of a function `g : AffinePts l₀ → R` along a line `l : Pencil l₀ p`. -/
noncomputable def lineSum {R : Type*} [AddCommMonoid R] {l₀ : L} (p : { pt : P // pt ∈ l₀ })
    (g : AffinePts l₀ → R) (l : Pencil l₀ p.1) : R :=
  ∑ y : AffinePts l₀, if proj l₀ p.1 p.2 y = l then g y else 0

/-- Resolution of the Identity on `AffinePts l₀`: Summing the line sums of `g` through `x` over
all `n + 1` points `p ∈ l₀` recovers `n * g x + ∑ y, g y`. -/
theorem sum_lineSum_proj {R : Type*} [Semiring R] {l₀ : L}
    (g : AffinePts l₀ → R) (x : AffinePts l₀) :
    (∑ p : { pt : P // pt ∈ l₀ }, lineSum p g (proj l₀ p.1 p.2 x)) =
      (ProjectivePlane.order P L : R) * g x + ∑ y : AffinePts l₀, g y := by
  simp_rw [lineSum]
  rw [sum_comm]
  have hterm : ∀ y : AffinePts l₀,
      (∑ p : { pt : P // pt ∈ l₀ }, if proj l₀ p.1 p.2 y = proj l₀ p.1 p.2 x then g y else 0) =
        (if y = x then (ProjectivePlane.order P L : R) * g y else 0) + g y := by
    intro y
    have h1 : ∀ p : { pt : P // pt ∈ l₀ },
        (if proj l₀ p.1 p.2 y = proj l₀ p.1 p.2 x then g y else 0) =
          (if proj l₀ p.1 p.2 y = proj l₀ p.1 p.2 x then (1 : R) else 0) * g y := by
      intro p
      split_ifs <;> simp
    simp_rw [h1, ← sum_mul, sum_boole_proj_eq_proj y x, add_mul, one_mul, ite_mul, zero_mul]
  simp_rw [hterm, sum_add_distrib, sum_ite_eq' univ x, if_pos (mem_univ x)]

/-- Parseval Identity on `AffinePts l₀`: The sum of squares of all `(n + 1) * n` affine line sums
of `g` equals `n * ∑ x, (g x)^2 + (∑ x, g x)^2`. -/
theorem sum_sq_lineSum {R : Type*} [CommRing R] {l₀ : L}
    (g : AffinePts l₀ → R) :
    (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, (lineSum p g l) ^ 2) =
      (ProjectivePlane.order P L : R) * (∑ x : AffinePts l₀, (g x) ^ 2) +
        (∑ x : AffinePts l₀, g x) ^ 2 := by
  have h1 : ∀ p : { pt : P // pt ∈ l₀ },
      (∑ l : Pencil l₀ p.1, (lineSum p g l) ^ 2) =
        ∑ x : AffinePts l₀, g x * lineSum p g (proj l₀ p.1 p.2 x) := by
    intro p
    simp_rw [sq, lineSum]
    conv_lhs =>
      arg 2; ext l
      rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [ite_mul, zero_mul, sum_ite_eq univ (proj l₀ p.1 p.2 x), if_pos (mem_univ _)]
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_lineSum_proj, mul_add]
  rw [sum_add_distrib, ← sum_mul]
  have h2 : (∑ x : AffinePts l₀, g x * ((ProjectivePlane.order P L : R) * g x)) =
      (ProjectivePlane.order P L : R) * ∑ x : AffinePts l₀, (g x) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [h2, sq]

/-- Polarized Parseval Identity on `AffinePts l₀`: The inner product of all `(n + 1) * n` affine
line sums of `g₁` and `g₂` equals `n * ∑ x, g₁ x * g₂ x + (∑ x, g₁ x) * (∑ x, g₂ x)`. -/
theorem sum_mul_lineSum {R : Type*} [CommRing R] {l₀ : L}
    (g₁ g₂ : AffinePts l₀ → R) :
    (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, lineSum p g₁ l * lineSum p g₂ l) =
      (ProjectivePlane.order P L : R) * (∑ x : AffinePts l₀, g₁ x * g₂ x) +
        (∑ x : AffinePts l₀, g₁ x) * (∑ x : AffinePts l₀, g₂ x) := by
  have h1 : ∀ p : { pt : P // pt ∈ l₀ },
      (∑ l : Pencil l₀ p.1, lineSum p g₁ l * lineSum p g₂ l) =
        ∑ x : AffinePts l₀, g₁ x * lineSum p g₂ (proj l₀ p.1 p.2 x) := by
    intro p
    simp_rw [lineSum]
    conv_lhs =>
      arg 2; ext l
      rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [ite_mul, zero_mul, sum_ite_eq univ (proj l₀ p.1 p.2 x), if_pos (mem_univ _)]
  simp_rw [h1]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_lineSum_proj, mul_add]
  rw [sum_add_distrib, ← sum_mul]
  have h2 : (∑ x : AffinePts l₀, g₁ x * ((ProjectivePlane.order P L : R) * g₂ x)) =
      (ProjectivePlane.order P L : R) * ∑ x : AffinePts l₀, g₁ x * g₂ x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [h2]

/-- Exact adjointness between `lineSum` (`Ψᵀ`) and pencil pullback (`Ψ`). -/
theorem sum_mul_lineSum_eq_sum_proj_mul {R : Type*} [CommRing R] {l₀ : L}
    (S : Finset { pt : P // pt ∈ l₀ })
    (f : (p : { pt : P // pt ∈ l₀ }) → Pencil l₀ p.1 → R)
    (g : AffinePts l₀ → R) :
    (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l * lineSum p g l) =
      ∑ x : AffinePts l₀, (∑ p ∈ S, f p (proj l₀ p.1 p.2 x)) * g x := by
  have h1 : ∀ p : { pt : P // pt ∈ l₀ },
      (∑ l : Pencil l₀ p.1, f p l * lineSum p g l) =
        ∑ x : AffinePts l₀, f p (proj l₀ p.1 p.2 x) * g x := by
    intro p
    simp_rw [lineSum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [mul_ite, mul_zero, sum_ite_eq univ (proj l₀ p.1 p.2 x), if_pos (mem_univ _)]
  simp_rw [h1, sum_mul]
  exact sum_comm

/-- Conditional expectation (Frobenius reciprocity) property of `lineSum`: pulling back `f` along
`proj l₀ p` and multiplying by `g` multiplies `lineSum p g` pointwise by `f`. -/
lemma lineSum_mul_proj_self {R : Type*} [Semiring R] {l₀ : L}
    (p : { pt : P // pt ∈ l₀ }) (f : Pencil l₀ p.1 → R) (g : AffinePts l₀ → R)
    (l : Pencil l₀ p.1) :
    lineSum p (fun x => f (proj l₀ p.1 p.2 x) * g x) l = f l * lineSum p g l := by
  simp_rw [lineSum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

/-- Line sum along `p₁` of a product of pencil functions from `p₁ ≠ p₂`. -/
lemma lineSum_mul_proj_ne {R : Type*} [CommRing R] {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (f₁ : Pencil l₀ p₁.1 → R) (f₂ : Pencil l₀ p₂.1 → R) (l₁ : Pencil l₀ p₁.1) :
    lineSum p₁ (fun x => f₁ (proj l₀ p₁.1 p₁.2 x) * f₂ (proj l₀ p₂.1 p₂.2 x)) l₁ =
      f₁ l₁ * ∑ l₂ : Pencil l₀ p₂.1, f₂ l₂ := by
  rw [lineSum_mul_proj_self]
  congr 1
  have h := sum_mul_proj p₁.2 p₂.2 (fun h => hne (Subtype.ext h))
    (fun l => if l = l₁ then (1 : R) else 0) f₂
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at h
  exact h

/-- Line sum along `p₂` of a product of pencil functions from `p₁ ≠ p₂`. -/
lemma lineSum_mul_proj_ne' {R : Type*} [CommRing R] {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (f₁ : Pencil l₀ p₁.1 → R) (f₂ : Pencil l₀ p₂.1 → R) (l₂ : Pencil l₀ p₂.1) :
    lineSum p₂ (fun x => f₁ (proj l₀ p₁.1 p₁.2 x) * f₂ (proj l₀ p₂.1 p₂.2 x)) l₂ =
      (∑ l₁ : Pencil l₀ p₁.1, f₁ l₁) * f₂ l₂ := by
  have hcomm : (fun x : AffinePts l₀ => f₁ (proj l₀ p₁.1 p₁.2 x) * f₂ (proj l₀ p₂.1 p₂.2 x)) =
      (fun x : AffinePts l₀ => f₂ (proj l₀ p₂.1 p₂.2 x) * f₁ (proj l₀ p₁.1 p₁.2 x)) := by
    ext x; ring
  rw [hcomm, lineSum_mul_proj_ne hne.symm, mul_comm]

/-- Pointwise decomposition of the product of two pencil functions `f₁ (proj p₁ x) * f₂ (proj p₂ x)`
across the remaining `n - 1` pencils `p ∈ l₀ \ {p₁, p₂}`. -/
theorem sum_lineSum_mul_proj {R : Type*} [CommRing R] {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (f₁ : Pencil l₀ p₁.1 → R) (f₂ : Pencil l₀ p₂.1 → R) (x : AffinePts l₀) :
    (∑ p ∈ (univ.erase p₁).erase p₂,
        lineSum p (fun y => f₁ (proj l₀ p₁.1 p₁.2 y) * f₂ (proj l₀ p₂.1 p₂.2 y))
          (proj l₀ p.1 p.2 x)) =
      (ProjectivePlane.order P L : R) * (f₁ (proj l₀ p₁.1 p₁.2 x) * f₂ (proj l₀ p₂.1 p₂.2 x)) -
        f₁ (proj l₀ p₁.1 p₁.2 x) * (∑ l₂ : Pencil l₀ p₂.1, f₂ l₂) -
        (∑ l₁ : Pencil l₀ p₁.1, f₁ l₁) * f₂ (proj l₀ p₂.1 p₂.2 x) +
        (∑ l₁ : Pencil l₀ p₁.1, f₁ l₁) * (∑ l₂ : Pencil l₀ p₂.1, f₂ l₂) := by
  let g : AffinePts l₀ → R := fun y => f₁ (proj l₀ p₁.1 p₁.2 y) * f₂ (proj l₀ p₂.1 p₂.2 y)
  have htot := sum_lineSum_proj g x
  have hp₂ : p₂ ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₁ :=
    mem_erase.mpr ⟨hne.symm, mem_univ p₂⟩
  rw [← sum_erase_add _ _ (mem_univ p₁), ← sum_erase_add _ _ hp₂] at htot
  have hl₁ : lineSum p₁ g (proj l₀ p₁.1 p₁.2 x) =
      f₁ (proj l₀ p₁.1 p₁.2 x) * ∑ l₂ : Pencil l₀ p₂.1, f₂ l₂ :=
    lineSum_mul_proj_ne hne f₁ f₂ _
  have hl₂ : lineSum p₂ g (proj l₀ p₂.1 p₂.2 x) =
      (∑ l₁ : Pencil l₀ p₁.1, f₁ l₁) * f₂ (proj l₀ p₂.1 p₂.2 x) :=
    lineSum_mul_proj_ne' hne f₁ f₂ _
  have hsum : (∑ y : AffinePts l₀, g y) =
      (∑ l₁ : Pencil l₀ p₁.1, f₁ l₁) * (∑ l₂ : Pencil l₀ p₂.1, f₂ l₂) :=
    sum_mul_proj p₁.2 p₂.2 (fun h => hne (Subtype.ext h)) f₁ f₂
  rw [hl₁, hl₂, hsum] at htot
  linear_combination htot

/-- Exact Subgrid Factorization Identity: For any `f₁ : Pencil l₀ p₁ → R` with sum `d₁` and
`f₂ : Pencil l₀ p₂ → R` with sum `d₂` such that `d₁ * d₂ = n`, the centered line sums of
`f₁ (proj p₁ y) * f₂ (proj p₂ y)` across `p ∈ l₀ \ {p₁, p₂}` sum pointwise to the factored
tensor `(d₂ * f₁ (proj p₁ x) - 1) * (d₁ * f₂ (proj p₂ x) - 1)`. -/
theorem sum_lineSum_mul_proj_sub_one {R : Type*} [CommRing R] {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (f₁ : Pencil l₀ p₁.1 → R) (f₂ : Pencil l₀ p₂.1 → R)
    (d₁ d₂ : R) (hd₁ : (∑ l₁ : Pencil l₀ p₁.1, f₁ l₁) = d₁)
    (hd₂ : (∑ l₂ : Pencil l₀ p₂.1, f₂ l₂) = d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R)) (x : AffinePts l₀) :
    (∑ p ∈ (univ.erase p₁).erase p₂,
        (lineSum p (fun y => f₁ (proj l₀ p₁.1 p₁.2 y) * f₂ (proj l₀ p₂.1 p₂.2 y))
          (proj l₀ p.1 p.2 x) - 1)) =
      (d₂ * f₁ (proj l₀ p₁.1 p₁.2 x) - 1) * (d₁ * f₂ (proj l₀ p₂.1 p₂.2 x) - 1) := by
  have hp₂ : p₂ ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₁ :=
    mem_erase.mpr ⟨hne.symm, mem_univ p₂⟩
  have hcard : (((univ : Finset { pt : P // pt ∈ l₀ }).erase p₁).erase p₂).card =
      ProjectivePlane.order P L - 1 := by
    rw [card_erase_of_mem hp₂, card_erase_of_mem (mem_univ p₁), card_univ, card_on_line]
    omega
  have hpos : 1 ≤ ProjectivePlane.order P L := le_of_lt (ProjectivePlane.one_lt_order P L)
  rw [sum_sub_distrib, sum_lineSum_mul_proj hne f₁ f₂ x, hd₁, hd₂, sum_const, hcard,
    nsmul_eq_mul, mul_one, Nat.cast_sub hpos, Nat.cast_one, ← hd]
  ring

/-- 1-Pencil Master Identity: For any `q₀ ∈ l₀`, any `g : AffinePts l₀ → R` with total sum `n`,
and any `f₀ : Pencil l₀ q₀ → R` such that `lineSum q₀ g = d₁ * f₀` (where `d₁ * d₂ = n`), the
centered line sums of `g` across the `n` pencils `p ∈ l₀ \ {q₀}` sum pointwise to the exact
`d₁`-multiple `d₁ * (d₂ * g x - f₀ (proj q₀ x))`. -/
theorem sum_lineSum_sub_one_of_lineSum_eq {R : Type*} [CommRing R] {l₀ : L}
    (q₀ : { pt : P // pt ∈ l₀ }) (g : AffinePts l₀ → R) (f₀ : Pencil l₀ q₀.1 → R)
    (d₁ d₂ : R) (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ y : AffinePts l₀, g y) = (ProjectivePlane.order P L : R))
    (hq₀ : ∀ l : Pencil l₀ q₀.1, lineSum q₀ g l = d₁ * f₀ l) (x : AffinePts l₀) :
    (∑ p ∈ univ.erase q₀, (lineSum p g (proj l₀ p.1 p.2 x) - 1)) =
      d₁ * (d₂ * g x - f₀ (proj l₀ q₀.1 q₀.2 x)) := by
  have htot := sum_lineSum_proj g x
  rw [← sum_erase_add _ _ (mem_univ q₀), hq₀, hsum] at htot
  have hcard : ((univ : Finset { pt : P // pt ∈ l₀ }).erase q₀).card =
      ProjectivePlane.order P L := by
    rw [card_erase_of_mem (mem_univ q₀), card_univ, card_on_line]
    omega
  rw [sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_one]
  linear_combination htot - hd * g x

/-- General 2-Pencil Centered Decomposition Identity: For any `p₁ ≠ p₂` on `l₀` and any
`g : AffinePts l₀ → R` with total sum `n = d₁ * d₂`, `lineSum p₁ g l₁ = d₂ * f₁ l₁`, and
`lineSum p₂ g l₂ = d₁ * f₂ l₂`, the centered line sums across `p ∈ l₀ \ {p₁, p₂}` decompose as
the rank-1 factored tensor `(d₂ * f₁ - 1) * (d₁ * f₂ - 1)` plus `n * (g - f₁ * f₂)`. -/
theorem sum_lineSum_sub_one_two_pencils {R : Type*} [CommRing R] {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (g : AffinePts l₀ → R) (f₁ : Pencil l₀ p₁.1 → R) (f₂ : Pencil l₀ p₂.1 → R)
    (d₁ d₂ : R) (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ y : AffinePts l₀, g y) = (ProjectivePlane.order P L : R))
    (hp₁ : ∀ l₁ : Pencil l₀ p₁.1, lineSum p₁ g l₁ = d₂ * f₁ l₁)
    (hp₂ : ∀ l₂ : Pencil l₀ p₂.1, lineSum p₂ g l₂ = d₁ * f₂ l₂) (x : AffinePts l₀) :
    (∑ p ∈ (univ.erase p₁).erase p₂, (lineSum p g (proj l₀ p.1 p.2 x) - 1)) =
      (d₂ * f₁ (proj l₀ p₁.1 p₁.2 x) - 1) * (d₁ * f₂ (proj l₀ p₂.1 p₂.2 x) - 1) +
        (ProjectivePlane.order P L : R) *
          (g x - f₁ (proj l₀ p₁.1 p₁.2 x) * f₂ (proj l₀ p₂.1 p₂.2 x)) := by
  have htot := sum_lineSum_proj g x
  have hp₂_mem : p₂ ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₁ :=
    mem_erase.mpr ⟨hne.symm, mem_univ p₂⟩
  rw [← sum_erase_add _ _ (mem_univ p₁), ← sum_erase_add _ _ hp₂_mem, hp₁, hp₂, hsum] at htot
  have hcard : (((univ : Finset { pt : P // pt ∈ l₀ }).erase p₁).erase p₂).card =
      ProjectivePlane.order P L - 1 := by
    rw [card_erase_of_mem hp₂_mem, card_erase_of_mem (mem_univ p₁), card_univ, card_on_line]
    omega
  have hpos : 1 ≤ ProjectivePlane.order P L := le_of_lt (ProjectivePlane.one_lt_order P L)
  rw [sum_sub_distrib, sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub hpos, Nat.cast_one]
  linear_combination htot - hd * (f₁ (proj l₀ p₁.1 p₁.2 x) * f₂ (proj l₀ p₂.1 p₂.2 x))

/-- Divided Line-Sum / Syzygy Correspondence: If `d₁ * d₂ = n`, `lineSum p g l = d₁ * φ p l` for all
pencils `p ∈ l₀`, and `∑ y, g y = d₁ * S`, then after canceling `d₁ ≠ 0` in a domain, the divided
line-sums `φ p` reconstruct `d₂ * g x + S` pointwise at every affine point `x`. -/
theorem sum_div_lineSum_proj {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S : R) (hd₁_ne : d₁ ≠ 0) (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ y : AffinePts l₀, g y) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l)
    (x : AffinePts l₀) :
    (∑ p : { pt : P // pt ∈ l₀ }, φ p (proj l₀ p.1 p.2 x)) = d₂ * g x + S := by
  apply mul_left_cancel₀ hd₁_ne
  rw [mul_sum]
  have htot := sum_lineSum_proj g x
  simp_rw [hφ] at htot
  rw [hsum, ← hd] at htot
  linear_combination htot

/-- Bézout Pointwise Reconstruction: Under the hypotheses of `sum_div_lineSum_proj`, if
`a * d₁ + b * d₂ = 1`, then `g x` is explicitly reconstructed modulo `d₁` as the pullback sum
`b * (∑ p, φ p (proj p x) - S) + a * d₁ * g x`. -/
theorem bezout_reconstruction {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S a b : R) (hd₁_ne : d₁ ≠ 0) (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hbezout : a * d₁ + b * d₂ = 1)
    (hsum : (∑ y : AffinePts l₀, g y) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l)
    (x : AffinePts l₀) :
    g x = b * ((∑ p : { pt : P // pt ∈ l₀ }, φ p (proj l₀ p.1 p.2 x)) - S) + a * d₁ * g x := by
  have hdiv := sum_div_lineSum_proj g φ d₁ d₂ S hd₁_ne hd hsum hφ x
  linear_combination -b * hdiv - hbezout * g x

/-- Divided Bilinear Parseval Identity: If `d₁ * d₂ = n`, `lineSum p g l = d₁ * φ p l` with
`∑ y, g y = d₁ * S`, and `lineSum p h l = d₂ * ψ p l` with `∑ y, h y = d₂ * T`, then the inner
product of the divided line-sums `φ` and `ψ` across all pencils equals `(∑ x, g x * h x) + S * T`
with all factors of `d₁, d₂, n` canceled. -/
theorem sum_mul_div_lineSum {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (g h : AffinePts l₀ → R)
    (φ ψ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S T : R) (hd₁_ne : d₁ ≠ 0) (hd₂_ne : d₂ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum_g : (∑ y : AffinePts l₀, g y) = d₁ * S)
    (hsum_h : (∑ y : AffinePts l₀, h y) = d₂ * T)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l)
    (hψ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p h l = d₂ * ψ p l) :
    (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * ψ p l) =
      (∑ x : AffinePts l₀, g x * h x) + S * T := by
  apply mul_left_cancel₀ (mul_ne_zero hd₁_ne hd₂_ne)
  have hmul := sum_mul_lineSum g h
  simp_rw [hφ, hψ] at hmul
  have h_lhs :
      (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, (d₁ * φ p l) * (d₂ * ψ p l)) =
        (d₁ * d₂) * ∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * ψ p l := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => by ring
  rw [h_lhs, hsum_g, hsum_h, ← hd] at hmul
  linear_combination hmul

/-- Syzygy Positivity / Carry Variance Identity: If `d₁ * d₂ = n`, `∑ l, f p l = d₁ * m p` for each
`p ∈ S`, and `∑ p ∈ S, f p (proj p x) = d₁ * α x` for each affine point `x`, then
`d₁ * ∑ x, α x * (α x - 1) + d₂ * ∑ p ∈ S, ∑ l, f p l * (d₁ - f p l) = d₁ * ((∑ p ∈ S, m p)^2 - ∑ p ∈ S, (m p)^2)`. -/
theorem sum_mul_sub_one_of_sum_proj_eq {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (S : Finset { pt : P // pt ∈ l₀ })
    (f : ∀ pt : { pt : P // pt ∈ l₀ }, Pencil l₀ pt.1 → R)
    (m : { pt : P // pt ∈ l₀ } → R) (α : AffinePts l₀ → R)
    (d₁ d₂ : R) (hd₁_ne : d₁ ≠ 0) (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hm : ∀ p ∈ S, (∑ l : Pencil l₀ p.1, f p l) = d₁ * m p)
    (hα : ∀ x : AffinePts l₀, (∑ p ∈ S, f p (proj l₀ p.1 p.2 x)) = d₁ * α x) :
    d₁ * (∑ x : AffinePts l₀, α x * (α x - 1)) +
      d₂ * (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l * (d₁ - f p l)) =
    d₁ * ((∑ p ∈ S, m p) ^ 2 - ∑ p ∈ S, (m p) ^ 2) := by
  apply mul_left_cancel₀ hd₁_ne
  have hsq := sum_sq_sum_proj S f
  have hlin : (∑ x : AffinePts l₀, d₁ * α x) =
      (ProjectivePlane.order P L : R) * ∑ p ∈ S, d₁ * m p := by
    calc (∑ x : AffinePts l₀, d₁ * α x)
        = ∑ x : AffinePts l₀, ∑ p ∈ S, f p (proj l₀ p.1 p.2 x) :=
          sum_congr rfl fun x _ => (hα x).symm
      _ = ∑ p ∈ S, ∑ x : AffinePts l₀, f p (proj l₀ p.1 p.2 x) := sum_comm
      _ = ∑ p ∈ S, (ProjectivePlane.order P L : R) * (d₁ * m p) := by
          refine sum_congr rfl fun p hp => ?_
          rw [sum_proj p.2 (f p), hm p hp]
      _ = (ProjectivePlane.order P L : R) * ∑ p ∈ S, d₁ * m p := (mul_sum _ _ _).symm
  have hsq_lhs : (∑ x : AffinePts l₀, (∑ p ∈ S, f p (proj l₀ p.1 p.2 x)) ^ 2) =
      d₁ ^ 2 * ∑ x : AffinePts l₀, (α x) ^ 2 := by
    simp_rw [hα, mul_pow]
    exact (mul_sum _ _ _).symm
  have h_sum_m : (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l) = d₁ * ∑ p ∈ S, m p := by
    rw [mul_sum]
    exact sum_congr rfl fun p hp => hm p hp
  have h_rhs_sq :
      (∑ p ∈ S, ((ProjectivePlane.order P L : R) * (∑ l : Pencil l₀ p.1, (f p l) ^ 2) -
        (∑ l : Pencil l₀ p.1, f p l) ^ 2)) =
      (d₁ * d₂) * (∑ p ∈ S, ∑ l : Pencil l₀ p.1, (f p l) ^ 2) -
        d₁ ^ 2 * ∑ p ∈ S, (m p) ^ 2 := by
    rw [sum_sub_distrib, ← hd, ← mul_sum]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [hm p hp, mul_pow]
  rw [hsq_lhs, h_sum_m, h_rhs_sq] at hsq
  rw [← mul_sum, ← hd, ← mul_sum] at hlin
  have h_expand_x :
      (∑ x : AffinePts l₀, α x * (α x - 1)) =
        (∑ x : AffinePts l₀, (α x) ^ 2) - ∑ x : AffinePts l₀, α x := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => by ring
  have h_expand_f :
      (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l * (d₁ - f p l)) =
        d₁ ^ 2 * (∑ p ∈ S, m p) - ∑ p ∈ S, ∑ l : Pencil l₀ p.1, (f p l) ^ 2 := by
    have h1 : (∑ p ∈ S, d₁ * (d₁ * m p)) = d₁ ^ 2 * ∑ p ∈ S, m p := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ => by ring
    rw [← h1, ← sum_sub_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← hm p hp, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => by ring
  rw [h_expand_x, h_expand_f]
  linear_combination hsq - d₁ * hlin

/-- Summing `lineSum p g l` over all lines `l : Pencil l₀ p.1` equals the total sum `∑ x, g x`. -/
lemma sum_lineSum {R : Type*} [AddCommMonoid R] {l₀ : L}
    (p : { pt : P // pt ∈ l₀ }) (g : AffinePts l₀ → R) :
    (∑ l : Pencil l₀ p.1, lineSum p g l) = ∑ x : AffinePts l₀, g x := by
  simp_rw [lineSum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq, if_pos (mem_univ _)]

/-- Dual Codeword Carry Positivity Identity: If `d₁ * d₂ = n`, `lineSum p g l = d₁ * φ p l` for all
pencils `p ∈ l₀`, and `∑ x, g x = d₁ * S`, then the carry secant sum and pointwise variance satisfy
`d₁ * ∑ p, ∑ l, φ p l * (φ p l - 1) + d₂ * ∑ x, g x * (d₁ - g x) = d₁ * S * (S - 1)`. -/
theorem sum_div_lineSum_mul_sub_one {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₁ * (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) +
      d₂ * (∑ x : AffinePts l₀, g x * (d₁ - g x)) =
    d₁ * (S * (S - 1)) := by
  apply mul_left_cancel₀ hd₁_ne
  have hsq := sum_sq_lineSum g
  simp_rw [hφ] at hsq
  have hsq_lhs :
      (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, (d₁ * φ p l) ^ 2) =
        d₁ ^ 2 * ∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => by ring
  rw [hsq_lhs, hsum, ← hd] at hsq
  have hlin_φ :
      d₁ * (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l) =
        ((ProjectivePlane.order P L : R) + 1) * (d₁ * S) := by
    rw [mul_sum]
    have h_each : ∀ p : { pt : P // pt ∈ l₀ },
        d₁ * (∑ l : Pencil l₀ p.1, φ p l) = d₁ * S := by
      intro p
      rw [← hsum, ← sum_lineSum p, mul_sum]
      exact sum_congr rfl fun l _ => (hφ p l).symm
    simp_rw [h_each, sum_const, card_univ, card_on_line, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [← hd] at hlin_φ
  have h_expand_φ :
      (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) =
        (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2) -
          ∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => by ring
  have h_expand_g :
      (∑ x : AffinePts l₀, g x * (d₁ - g x)) =
        d₁ * (d₁ * S) - ∑ x : AffinePts l₀, (g x) ^ 2 := by
    rw [← hsum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => by ring
  rw [h_expand_φ, h_expand_g]
  linear_combination hsq - d₁ * hlin_φ

/-- Refined Syzygy Positivity Identity (with `f p l * (d₁ - 1 - f p l)`): For `f p l ∈ {0, ..., d₁ - 1}`,
both sums on the left-hand side are non-negative, bounding `∑ p ∈ S, m p` from below. -/
theorem sum_mul_sub_one_of_sum_proj_eq' {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (S : Finset { pt : P // pt ∈ l₀ })
    (f : ∀ pt : { pt : P // pt ∈ l₀ }, Pencil l₀ pt.1 → R)
    (m : { pt : P // pt ∈ l₀ } → R) (α : AffinePts l₀ → R)
    (d₁ d₂ : R) (hd₁_ne : d₁ ≠ 0) (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hm : ∀ p ∈ S, (∑ l : Pencil l₀ p.1, f p l) = d₁ * m p)
    (hα : ∀ x : AffinePts l₀, (∑ p ∈ S, f p (proj l₀ p.1 p.2 x)) = d₁ * α x) :
    d₁ * (∑ x : AffinePts l₀, α x * (α x - 1)) +
      d₂ * (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l * (d₁ - 1 - f p l)) =
    d₁ * ((∑ p ∈ S, m p) ^ 2 - (∑ p ∈ S, (m p) ^ 2) - d₂ * ∑ p ∈ S, m p) := by
  have hbase := sum_mul_sub_one_of_sum_proj_eq S f m α d₁ d₂ hd₁_ne hd hm hα
  have hshift :
      (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l * (d₁ - f p l)) =
        (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l * (d₁ - 1 - f p l)) +
          d₁ * ∑ p ∈ S, m p := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [← hm p hp, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => by ring
  rw [hshift] at hbase
  linear_combination hbase

/-- Refined Dual Codeword Carry Positivity Identity (with `g x * (d₁ - 1 - g x)`): For canonical
lifts `g x ∈ {0, ..., d₁ - 1}`, both sums on the left-hand side are non-negative, immediately
forcing `S * (S - d₂ - 1) ≥ 0` (hence `S ≥ d₂ + 1` for `S > 0`). -/
theorem sum_div_lineSum_mul_sub_one' {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₁ * (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) +
      d₂ * (∑ x : AffinePts l₀, g x * (d₁ - 1 - g x)) =
    d₁ * (S * (S - d₂ - 1)) := by
  have hbase := sum_div_lineSum_mul_sub_one g φ d₁ d₂ S hd₁_ne hd hsum hφ
  have hshift :
      (∑ x : AffinePts l₀, g x * (d₁ - g x)) =
        (∑ x : AffinePts l₀, g x * (d₁ - 1 - g x)) + d₁ * S := by
    rw [← hsum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => by ring
  rw [hshift] at hbase
  linear_combination hbase

/-- Same-Factor Divided Bilinear Parseval Identity: If `d₁ * d₂ = n`, `lineSum p g₁ l = d₁ * φ₁ p l`
with `∑ x, g₁ x = d₁ * S₁`, and `lineSum p g₂ l = d₁ * φ₂ p l` with `∑ x, g₂ x = d₁ * S₂`, then
`d₁ * ∑ p, ∑ l, φ₁ p l * φ₂ p l = d₁ * S₁ * S₂ + d₂ * ∑ x, g₁ x * g₂ x`. -/
theorem sum_mul_div_lineSum_same {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (g₁ g₂ : AffinePts l₀ → R)
    (φ₁ φ₂ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S₁ S₂ : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum₁ : (∑ x : AffinePts l₀, g₁ x) = d₁ * S₁)
    (hsum₂ : (∑ x : AffinePts l₀, g₂ x) = d₁ * S₂)
    (hφ₁ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g₁ l = d₁ * φ₁ p l)
    (hφ₂ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g₂ l = d₁ * φ₂ p l) :
    d₁ * (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ₁ p l * φ₂ p l) =
      d₁ * (S₁ * S₂) + d₂ * ∑ x : AffinePts l₀, g₁ x * g₂ x := by
  apply mul_left_cancel₀ hd₁_ne
  have hmul := sum_mul_lineSum g₁ g₂
  simp_rw [hφ₁, hφ₂] at hmul
  have h_lhs :
      (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, (d₁ * φ₁ p l) * (d₁ * φ₂ p l)) =
        d₁ ^ 2 * ∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ₁ p l * φ₂ p l := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => by ring
  rw [h_lhs, hsum₁, hsum₂, ← hd] at hmul
  linear_combination hmul

/-- Subset Carry Evaluation Identity: For any subset `X : Finset (AffinePts l₀)` and any `g` with
`lineSum p g l = d₁ * φ p l` and `∑ y, g y = d₁ * S` (`d₁ * d₂ = n`), summing `∑ p, φ p (proj p x)`
over `x ∈ X` yields `∑ x ∈ X, ∑ p, φ p (proj p x) = d₂ * (∑ x ∈ X, g x) + X.card * S`. -/
theorem sum_subset_div_lineSum_proj {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (X : Finset (AffinePts l₀))
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S : R) (hd₁_ne : d₁ ≠ 0) (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ y : AffinePts l₀, g y) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    (∑ x ∈ X, ∑ p : { pt : P // pt ∈ l₀ }, φ p (proj l₀ p.1 p.2 x)) =
      d₂ * (∑ x ∈ X, g x) + (X.card : R) * S := by
  have hpt : ∀ x ∈ X, (∑ p : { pt : P // pt ∈ l₀ }, φ p (proj l₀ p.1 p.2 x)) = d₂ * g x + S :=
    fun x _ => sum_div_lineSum_proj g φ d₁ d₂ S hd₁_ne hd hsum hφ x
  rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

/-- Opposite-Lift Carry Difference Identity: If `g₁` and `g₂` are opposite lifts of `g` and `-g`
on a support `K` in the sense that `g₁ x * (d₁ - g₁ x) = g₂ x * (d₁ - g₂ x)` at every point `x`,
then `∑ p, ∑ l, (φ₁ p l * (φ₁ p l - 1) - φ₂ p l * (φ₂ p l - 1)) = S₁ * (S₁ - 1) - S₂ * (S₂ - 1)`
with all factors of `d₁` and `d₂` completely eliminated. -/
theorem sum_div_lineSum_mul_sub_one_sub {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (g₁ g₂ : AffinePts l₀ → R)
    (φ₁ φ₂ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S₁ S₂ : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum₁ : (∑ x : AffinePts l₀, g₁ x) = d₁ * S₁)
    (hsum₂ : (∑ x : AffinePts l₀, g₂ x) = d₁ * S₂)
    (hφ₁ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g₁ l = d₁ * φ₁ p l)
    (hφ₂ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g₂ l = d₁ * φ₂ p l)
    (hopp : ∀ x : AffinePts l₀, g₁ x * (d₁ - g₁ x) = g₂ x * (d₁ - g₂ x)) :
    (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1,
        (φ₁ p l * (φ₁ p l - 1) - φ₂ p l * (φ₂ p l - 1))) =
      S₁ * (S₁ - 1) - S₂ * (S₂ - 1) := by
  apply mul_left_cancel₀ hd₁_ne
  have h₁ := sum_div_lineSum_mul_sub_one g₁ φ₁ d₁ d₂ S₁ hd₁_ne hd hsum₁ hφ₁
  have h₂ := sum_div_lineSum_mul_sub_one g₂ φ₂ d₁ d₂ S₂ hd₁_ne hd hsum₂ hφ₂
  have h_eq_g :
      (∑ x : AffinePts l₀, g₁ x * (d₁ - g₁ x)) =
        ∑ x : AffinePts l₀, g₂ x * (d₁ - g₂ x) :=
    sum_congr rfl fun x _ => hopp x
  have h_sub_φ :
      (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1,
          (φ₁ p l * (φ₁ p l - 1) - φ₂ p l * (φ₂ p l - 1))) =
        (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ₁ p l * (φ₁ p l - 1)) -
          ∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ₂ p l * (φ₂ p l - 1) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun p _ => sum_sub_distrib _ _
  rw [h_sub_φ]
  rw [h_eq_g] at h₁
  linear_combination h₁ - h₂

/- ### Part 4: Minimum Support Bounds, Transversal Rigidity & Coprime Subgrid Unimodularity -/

/-- For any finite subset `X : Finset (AffinePts l₀)` and any point `x : AffinePts l₀`, summing the
coincidence count of `proj p x = proj p y` over `p ∈ l₀` and `y ∈ X.erase x` equals `(X.erase x).card`. -/
lemma sum_boole_proj_eq_proj_erase {l₀ : L}
    (X : Finset (AffinePts l₀)) (x : AffinePts l₀) :
    (∑ p : { pt : P // pt ∈ l₀ }, ∑ y ∈ X.erase x,
        if proj l₀ p.1 p.2 x = proj l₀ p.1 p.2 y then (1 : ℕ) else 0) =
      (X.erase x).card := by
  rw [sum_comm]
  have hterm : ∀ y ∈ X.erase x,
      (∑ p : { pt : P // pt ∈ l₀ },
          if proj l₀ p.1 p.2 x = proj l₀ p.1 p.2 y then (1 : ℕ) else 0) = 1 := by
    intro y hy
    have hxy : x ≠ y := (mem_erase.mp hy).1.symm
    have h := sum_boole_proj_eq_proj (R := ℕ) x y
    rw [if_neg hxy, zero_add] at h
    exact h
  rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_one]

/-- Pigeonhole Isolation Lemma: For any finite subset `X : Finset (AffinePts l₀)`, any subset of
pencils `S : Finset { pt : P // pt ∈ l₀ }`, and any `x ∈ X` with `(X.erase x).card < S.card`, there
exists a pencil `p ∈ S` whose line `proj p x` through `x` meets `X` only at `x`. Consequently, for
any `g` vanishing outside `X`, `lineSum p g (proj p x) = g x`. -/
theorem exists_pencil_lineSum_eq_self {R : Type*} [AddCommMonoid R] {l₀ : L}
    (X : Finset (AffinePts l₀)) (S : Finset { pt : P // pt ∈ l₀ })
    (g : AffinePts l₀ → R) (hsupp : ∀ y : AffinePts l₀, y ∉ X → g y = 0)
    (x : AffinePts l₀) (hx : x ∈ X) (hcard : (X.erase x).card < S.card) :
    ∃ p ∈ S, (∀ y ∈ X, proj l₀ p.1 p.2 y = proj l₀ p.1 p.2 x → y = x) ∧
      lineSum p g (proj l₀ p.1 p.2 x) = g x := by
  have hsum_le :
      (∑ p ∈ S, ∑ y ∈ X.erase x,
          if proj l₀ p.1 p.2 x = proj l₀ p.1 p.2 y then (1 : ℕ) else 0) ≤
        (X.erase x).card := by
    rw [← sum_boole_proj_eq_proj_erase X x]
    exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hex : ∃ p ∈ S,
      (∑ y ∈ X.erase x,
          if proj l₀ p.1 p.2 x = proj l₀ p.1 p.2 y then (1 : ℕ) else 0) = 0 := by
    by_contra! hpos
    have hge : S.card ≤
        ∑ p ∈ S, ∑ y ∈ X.erase x,
          if proj l₀ p.1 p.2 x = proj l₀ p.1 p.2 y then (1 : ℕ) else 0 := by
      simpa using sum_le_sum fun p hp => Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hpos p hp))
    omega
  rcases hex with ⟨p, hpS, hp0⟩
  rw [sum_eq_zero_iff] at hp0
  have hinj : ∀ y ∈ X, proj l₀ p.1 p.2 y = proj l₀ p.1 p.2 x → y = x := by
    intro y hy hproj
    by_contra hyx
    have h1 := hp0 y (mem_erase.mpr ⟨hyx, hy⟩)
    rw [if_pos hproj.symm] at h1
    exact one_ne_zero h1
  refine ⟨p, hpS, hinj, ?_⟩
  unfold lineSum
  trans (∑ y : AffinePts l₀, if y = x then g y else 0)
  · refine sum_congr rfl fun y _ => ?_
    by_cases hyx : y = x
    · subst hyx
      simp
    · rw [if_neg hyx]
      split_ifs with hproj
      · by_cases hyX : y ∈ X
        · exact False.elim (hyx (hinj y hyX hproj))
        · exact hsupp y hyX
      · rfl
  · simp

/-- Minimum Support Theorem for `K₀(R)`: Any `g : AffinePts l₀ → R` with all line-sums zero and
support contained in a set `X` of size `X.card ≤ n + 1` is identically zero. -/
theorem eq_zero_of_lineSum_eq_zero_of_card_le {R : Type*} [AddCommMonoid R] {l₀ : L}
    (X : Finset (AffinePts l₀)) (g : AffinePts l₀ → R)
    (hsupp : ∀ y : AffinePts l₀, y ∉ X → g y = 0)
    (hcard : X.card ≤ ProjectivePlane.order P L + 1)
    (hline : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = 0) :
    ∀ x : AffinePts l₀, g x = 0 := by
  intro x
  by_cases hx : x ∈ X
  · have hlt : (X.erase x).card < (univ : Finset { pt : P // pt ∈ l₀ }).card := by
      rw [card_univ, card_on_line, card_erase_of_mem hx]
      have hx_pos : 0 < X.card := card_pos.mpr ⟨x, hx⟩
      omega
    rcases exists_pencil_lineSum_eq_self X univ g hsupp x hx hlt with ⟨p, _, _, hp_eq⟩
    rw [← hp_eq, hline p]
  · exact hsupp x hx

/-- Universal `≤ n`-Support Rigidity for `K₁(R)`: If `g : AffinePts l₀ → R` vanishes outside a set
`X` with `X.card ≤ n` and has constant line-sums `lineSum p g l = c p` on every pencil `p ∈ l₀`,
then `g` is constant on `X`. -/
theorem eq_const_on_of_lineSum_const_of_card_le {R : Type*} [AddCommMonoid R] {l₀ : L}
    (X : Finset (AffinePts l₀)) (g : AffinePts l₀ → R)
    (c : { pt : P // pt ∈ l₀ } → R)
    (hsupp : ∀ y : AffinePts l₀, y ∉ X → g y = 0)
    (hcard : X.card ≤ ProjectivePlane.order P L)
    (hline : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = c p) :
    ∃ c₀ : R, ∀ x ∈ X, g x = c₀ := by
  by_cases hsurj : ∃ p : { pt : P // pt ∈ l₀ }, X.image (proj l₀ p.1 p.2) = univ
  · rcases hsurj with ⟨p, hp_univ⟩
    refine ⟨c p, fun x hx => ?_⟩
    have hcard_img : (X.image (proj l₀ p.1 p.2)).card = X.card := by
      have hge : ProjectivePlane.order P L ≤ (X.image (proj l₀ p.1 p.2)).card := by
        rw [hp_univ, card_univ, card_pencil p.2]
      have hle : (X.image (proj l₀ p.1 p.2)).card ≤ X.card := card_image_le
      omega
    have hinj := card_image_iff.mp hcard_img
    rw [← hline p (proj l₀ p.1 p.2 x)]
    unfold lineSum
    symm
    trans (∑ y : AffinePts l₀, if y = x then g y else 0)
    · refine sum_congr rfl fun y _ => ?_
      by_cases hyx : y = x
      · subst hyx
        simp
      · rw [if_neg hyx]
        split_ifs with hproj
        · by_cases hyX : y ∈ X
          · exact False.elim (hyx (hinj hyX hx hproj))
          · exact hsupp y hyX
        · rfl
    · simp
  · push Not at hsurj
    have hc0 : ∀ p : { pt : P // pt ∈ l₀ }, c p = 0 := by
      intro p
      have hne := hsurj p
      obtain ⟨l, _, hl⟩ : ∃ l ∈ (univ : Finset (Pencil l₀ p.1)),
          l ∉ X.image (proj l₀ p.1 p.2) := by
        by_contra! hall
        exact hne (eq_univ_iff_forall.mpr fun l => hall l (mem_univ l))
      rw [← hline p l]
      unfold lineSum
      refine sum_eq_zero fun y _ => ?_
      split_ifs with hproj
      · refine hsupp y fun hyX => hl ?_
        exact mem_image.mpr ⟨y, hyX, hproj⟩
      · rfl
    refine ⟨0, fun x _ => ?_⟩
    exact eq_zero_of_lineSum_eq_zero_of_card_le X g hsupp (by omega)
      (fun p l => by rw [hline p l, hc0 p]) x

/-- Factorized Line-Sum along the First Pencil: For `p₁ ≠ p₂`, the line-sum along `p₁` of a product
`f₁ (proj p₁ x) * f₂ (proj p₂ x)` at `l₁` is `f₁ l₁ * ∑ l₂, f₂ l₂`. -/
lemma lineSum_mul_proj_left {R : Type*} [CommSemiring R] {l₀ : L}
    (p₁ p₂ : { pt : P // pt ∈ l₀ }) (hne : p₁.1 ≠ p₂.1)
    (f₁ : Pencil l₀ p₁.1 → R) (f₂ : Pencil l₀ p₂.1 → R) (l₁ : Pencil l₀ p₁.1) :
    lineSum p₁ (fun x => f₁ (proj l₀ p₁.1 p₁.2 x) * f₂ (proj l₀ p₂.1 p₂.2 x)) l₁ =
      f₁ l₁ * ∑ l₂ : Pencil l₀ p₂.1, f₂ l₂ := by
  unfold lineSum
  have h := sum_mul_proj p₁.2 p₂.2 hne (fun l => if l = l₁ then f₁ l else 0) f₂
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at h
  exact h

/-- Cardinality of a subgrid `A × B` in `AffinePts l₀` defined by two pencils `p₁ ≠ p₂`. -/
lemma card_subgrid {l₀ : L}
    (p₁ p₂ : { pt : P // pt ∈ l₀ }) (hne : p₁.1 ≠ p₂.1)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1)) :
    (univ.filter fun x : AffinePts l₀ =>
        proj l₀ p₁.1 p₁.2 x ∈ A ∧ proj l₀ p₂.1 p₂.2 x ∈ B).card =
      A.card * B.card := by
  have h := sum_mul_proj p₁.2 p₂.2 hne
    (fun l₁ => if l₁ ∈ A then (1 : ℕ) else 0)
    (fun l₂ => if l₂ ∈ B then (1 : ℕ) else 0)
  simp only [ite_mul, one_mul, zero_mul, ← ite_and, ← card_filter, filter_mem_eq_inter,
    univ_inter] at h
  exact h

/-- Universal Coprime Subgrid Unimodularity (`K₁(R) ∩ R^{A × B} = {0}`): Over any commutative ring `R`,
if `A ⊂ Pencil l₀ p₁` and `B ⊂ Pencil l₀ p₂` (`p₁ ≠ p₂`) are proper nonempty subsets with
`A.card * B.card ≤ n` and `u * A.card + v * B.card = 1` in `R`, then any `g : AffinePts l₀ → R`
supported on `A × B` with constant line-sums on every pencil `p ∈ l₀` is identically zero. -/
theorem eq_zero_of_subgrid_coprime {R : Type*} [CommRing R] {l₀ : L}
    (p₁ p₂ : { pt : P // pt ∈ l₀ }) (hne : p₁.1 ≠ p₂.1)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_pos : 0 < A.card) (hA_lt : A.card < ProjectivePlane.order P L)
    (hB_pos : 0 < B.card) (hB_lt : B.card < ProjectivePlane.order P L)
    (hAB_le : A.card * B.card ≤ ProjectivePlane.order P L)
    (u v : R) (hcop : u * (A.card : R) + v * (B.card : R) = 1)
    (g : AffinePts l₀ → R) (c : { pt : P // pt ∈ l₀ } → R)
    (hsupp : ∀ y : AffinePts l₀,
        ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → g y = 0)
    (hline : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = c p) :
    ∀ x : AffinePts l₀, g x = 0 := by
  let X := univ.filter fun x : AffinePts l₀ =>
    proj l₀ p₁.1 p₁.2 x ∈ A ∧ proj l₀ p₂.1 p₂.2 x ∈ B
  have hsuppX : ∀ y : AffinePts l₀, y ∉ X → g y = 0 := by
    intro y hy
    exact hsupp y (by simpa [X] using hy)
  have hcardX : X.card ≤ ProjectivePlane.order P L := by
    rw [card_subgrid p₁ p₂ hne A B]
    exact hAB_le
  rcases eq_const_on_of_lineSum_const_of_card_le X g c hsuppX hcardX hline with ⟨c₀, hc₀⟩
  have hg_prod1 : g = fun x =>
      (if proj l₀ p₁.1 p₁.2 x ∈ A then c₀ else 0) *
        (if proj l₀ p₂.1 p₂.2 x ∈ B then (1 : R) else 0) := by
    ext x
    by_cases hx : proj l₀ p₁.1 p₁.2 x ∈ A ∧ proj l₀ p₂.1 p₂.2 x ∈ B
    · rw [if_pos hx.1, if_pos hx.2, mul_one]
      exact hc₀ x (mem_filter.mpr ⟨mem_univ x, hx⟩)
    · rw [hsupp x hx]
      rcases not_and_or.mp hx with h1 | h2
      · rw [if_neg h1, zero_mul]
      · rw [if_neg h2, mul_zero]
  have hg_prod2 : g = fun x =>
      (if proj l₀ p₂.1 p₂.2 x ∈ B then c₀ else 0) *
        (if proj l₀ p₁.1 p₁.2 x ∈ A then (1 : R) else 0) := by
    ext x
    rw [hg_prod1]
    dsimp only
    split_ifs <;> simp
  have hline_p₁ : ∀ l₁ : Pencil l₀ p₁.1,
      c p₁ = (if l₁ ∈ A then c₀ else 0) * (B.card : R) := by
    intro l₁
    rw [← hline p₁ l₁, hg_prod1,
      lineSum_mul_proj_left p₁ p₂ hne
        (fun l => if l ∈ A then c₀ else 0)
        (fun l => if l ∈ B then (1 : R) else 0) l₁]
    congr 1
    simp
  have hline_p₂ : ∀ l₂ : Pencil l₀ p₂.1,
      c p₂ = (if l₂ ∈ B then c₀ else 0) * (A.card : R) := by
    intro l₂
    rw [← hline p₂ l₂, hg_prod2,
      lineSum_mul_proj_left p₂ p₁ hne.symm
        (fun l => if l ∈ B then c₀ else 0)
        (fun l => if l ∈ A then (1 : R) else 0) l₂]
    congr 1
    simp
  obtain ⟨a₁, ha₁⟩ := card_pos.mp hA_pos
  obtain ⟨a₀, _, ha₀⟩ : ∃ l ∈ (univ : Finset (Pencil l₀ p₁.1)), l ∉ A := by
    by_contra! hall
    have heq : A = univ := eq_univ_iff_forall.mpr fun l => hall l (mem_univ l)
    rw [heq, card_univ, card_pencil p₁.2] at hA_lt
    exact lt_irrefl _ hA_lt
  obtain ⟨b₁, hb₁⟩ := card_pos.mp hB_pos
  obtain ⟨b₀, _, hb₀⟩ : ∃ l ∈ (univ : Finset (Pencil l₀ p₂.1)), l ∉ B := by
    by_contra! hall
    have heq : B = univ := eq_univ_iff_forall.mpr fun l => hall l (mem_univ l)
    rw [heq, card_univ, card_pencil p₂.2] at hB_lt
    exact lt_irrefl _ hB_lt
  have hc₀B : c₀ * (B.card : R) = 0 := by
    have h1 := hline_p₁ a₁
    have h0 := hline_p₁ a₀
    rw [if_pos ha₁] at h1
    rw [if_neg ha₀, zero_mul] at h0
    exact h1.symm.trans h0
  have hc₀A : c₀ * (A.card : R) = 0 := by
    have h1 := hline_p₂ b₁
    have h0 := hline_p₂ b₀
    rw [if_pos hb₁] at h1
    rw [if_neg hb₀, zero_mul] at h0
    exact h1.symm.trans h0
  have hc₀_zero : c₀ = 0 := by
    linear_combination -c₀ * hcop + u * hc₀A + v * hc₀B
  intro x
  simp [hg_prod1, hc₀_zero]

/- ### Part 5: Composite Order Hall Factorization & Strip Rigidity -/

/-- Any integer `n > 1` that is not a prime power admits a coprime factorization `n = d₁ * d₂`
with `1 < d₂ < d₁`. -/
theorem exists_coprime_mul_eq_of_not_isPrimePow {n : ℕ} (hn : 1 < n) (hnp : ¬ IsPrimePow n) :
    ∃ d₁ d₂ : ℕ, d₁ * d₂ = n ∧ Nat.Coprime d₁ d₂ ∧ 1 < d₂ ∧ d₂ < d₁ := by
  let p := n.minFac
  have hp : Nat.Prime p := Nat.minFac_prime (ne_of_gt hn)
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hn0 : n ≠ 0 := by omega
  let a := p ^ n.factorization p
  let b := n / a
  have hab : a * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hcop : Nat.Coprime a b := (Nat.coprime_ordCompl hp hn0).pow_left (n.factorization p)
  have hk : 0 < n.factorization p := hp.factorization_pos_of_dvd hn0 hpdvd
  have ha1 : 1 < a := one_lt_pow₀ hp.one_lt (ne_of_gt hk)
  have hb1 : 1 < b := by
    by_contra! hle
    interval_cases b
    · simp only [mul_zero] at hab
      omega
    · simp only [mul_one] at hab
      exact hnp ((isPrimePow_nat_iff n).mpr ⟨p, n.factorization p, hp, hk, hab⟩)
  have hne : a ≠ b := by
    intro hab_eq
    have h1 := hcop.gcd_eq_one
    rw [hab_eq, Nat.gcd_self] at h1
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨b, a, by rw [mul_comm, hab], hcop.symm, ha1, hlt⟩
  · exact ⟨a, b, hab, hcop, hb1, hgt⟩

/-- Bézout's Identity in any commutative ring `R` for coprime natural numbers `d₁, d₂`. -/
lemma exists_bezout_of_coprime (R : Type*) [CommRing R] {d₁ d₂ : ℕ} (hcop : Nat.Coprime d₁ d₂) :
    ∃ u v : R, u * (d₁ : R) + v * (d₂ : R) = 1 := by
  refine ⟨(d₁.gcdA d₂ : R), (d₁.gcdB d₂ : R), ?_⟩
  have h := congrArg (Int.cast : ℤ → R) (Nat.gcd_eq_gcd_ab d₁ d₂)
  rw [hcop.gcd_eq_one] at h
  push_cast at h
  linear_combination -h

/-- Every line `l` of a pencil `p ≠ p₂` meets the strip `proj p₂ x ∈ B` in `B.card` points. -/
lemma lineSum_boole_mem_strip {R : Type*} [CommSemiring R] {l₀ : L}
    (p p₂ : { pt : P // pt ∈ l₀ }) (hne : p.1 ≠ p₂.1)
    (B : Finset (Pencil l₀ p₂.1)) (l : Pencil l₀ p.1) :
    lineSum p (fun x => if proj l₀ p₂.1 p₂.2 x ∈ B then (1 : R) else 0) l = (B.card : R) := by
  have h := lineSum_mul_proj_left p p₂ hne
    (fun _ => (1 : R)) (fun l₂ => if l₂ ∈ B then (1 : R) else 0) l
  simp only [one_mul, sum_boole, filter_mem_eq_inter, univ_inter] at h
  exact h

/-- `d₂ < d₁` Strip Lifting & Line-Constancy Theorem: If `B ⊂ Pencil l₀ p₂` has `B.card < d₁`, and
`h : AffinePts l₀ → ℤ` vanishes outside the strip `proj p₂ x ∈ B`, satisfies `-1 ≤ h x ≤ 1`, and has
`d₁ ∣ lineSum p h l` for all pencils `p ≠ p₂`, then `lineSum p h l = 0` in `ℤ` for all `p ≠ p₂`,
`∑ y, h y = 0`, and `lineSum p₂ h (proj p₂ x) = n * h x` at every affine point `x`. -/
theorem lineSum_eq_mul_order_of_strip_dvd {l₀ : L}
    (p₂ : { pt : P // pt ∈ l₀ }) (B : Finset (Pencil l₀ p₂.1))
    (d₁ : ℤ) (hB_lt : (B.card : ℤ) < d₁)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ x : AffinePts l₀, proj l₀ p₂.1 p₂.2 x ∉ B → h x = 0)
    (hbdd : ∀ x : AffinePts l₀, -1 ≤ h x ∧ h x ≤ 1)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    (∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = 0) ∧
      (∑ y : AffinePts l₀, h y) = 0 ∧
      ∀ x : AffinePts l₀,
        lineSum p₂ h (proj l₀ p₂.1 p₂.2 x) = (ProjectivePlane.order P L : ℤ) * h x := by
  have hline_zero : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1,
      lineSum p h l = 0 := by
    intro p hp l
    have hne : p.1 ≠ p₂.1 := fun heq => hp (Subtype.ext heq)
    have hle_pt : ∀ x : AffinePts l₀,
        (if proj l₀ p.1 p.2 x = l then h x else 0) ≤
          if proj l₀ p.1 p.2 x = l then (if proj l₀ p₂.1 p₂.2 x ∈ B then (1 : ℤ) else 0) else 0 := by
      intro x
      split_ifs with h1 h2
      · exact (hbdd x).2
      · rw [hsupp x h2]
      · rfl
    have hge_pt : ∀ x : AffinePts l₀,
        -(if proj l₀ p.1 p.2 x = l then (if proj l₀ p₂.1 p₂.2 x ∈ B then (1 : ℤ) else 0) else 0) ≤
          if proj l₀ p.1 p.2 x = l then h x else 0 := by
      intro x
      split_ifs with h1 h2
      · exact (hbdd x).1
      · rw [hsupp x h2, neg_zero]
      · simp
    have h_upper : lineSum p h l ≤ (B.card : ℤ) := by
      rw [← lineSum_boole_mem_strip p p₂ hne B l]
      exact sum_le_sum fun x _ => hle_pt x
    have h_lower : -(B.card : ℤ) ≤ lineSum p h l := by
      rw [← lineSum_boole_mem_strip p p₂ hne B l]
      unfold lineSum
      rw [← sum_neg_distrib]
      exact sum_le_sum fun x _ => hge_pt x
    rcases hdvd p hp l with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk, hk0, mul_zero]
  have hsum_zero : (∑ y : AffinePts l₀, h y) = 0 := by
    obtain ⟨p₁, hp₁, hne₁⟩ := exists_ne_on_line l₀ p₂.1
    let q₁ : { pt : P // pt ∈ l₀ } := ⟨p₁, hp₁⟩
    have hq₁ : q₁ ≠ p₂ := fun heq => hne₁ (congrArg Subtype.val heq).symm
    rw [← sum_lineSum q₁ h]
    exact sum_eq_zero fun l _ => hline_zero q₁ hq₁ l
  refine ⟨hline_zero, hsum_zero, fun x => ?_⟩
  have htot := sum_lineSum_proj h x
  rw [← sum_erase_add _ _ (mem_univ p₂), hsum_zero, add_zero] at htot
  have herase_zero :
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          lineSum p h (proj l₀ p.1 p.2 x)) = 0 :=
    sum_eq_zero fun p hp => hline_zero p (mem_erase.mp hp).1 _
  rw [herase_zero, zero_add] at htot
  exact htot

/-- General `M`-Bounded Syzygy Carry Identity: For any `M : R`, if `∑ l, f p l = d₁ * m p` for
`p ∈ S` and `∑ p ∈ S, f p (proj p x) = d₁ * α x` (`d₁ * d₂ = n`), then
`d₁ * ∑ x, α x * (α x - 1) + d₂ * ∑ p ∈ S, ∑ l, f p l * (M - f p l) =
 d₁ * ((∑ p ∈ S, m p)^2 - ∑ p ∈ S, (m p)^2 - d₂ * (d₁ - M) * ∑ p ∈ S, m p)`. -/
theorem sum_mul_sub_of_sum_proj_eq_gen {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (S : Finset { pt : P // pt ∈ l₀ })
    (f : ∀ pt : { pt : P // pt ∈ l₀ }, Pencil l₀ pt.1 → R)
    (m : { pt : P // pt ∈ l₀ } → R) (α : AffinePts l₀ → R)
    (d₁ d₂ M : R) (hd₁_ne : d₁ ≠ 0) (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hm : ∀ p ∈ S, (∑ l : Pencil l₀ p.1, f p l) = d₁ * m p)
    (hα : ∀ x : AffinePts l₀, (∑ p ∈ S, f p (proj l₀ p.1 p.2 x)) = d₁ * α x) :
    d₁ * (∑ x : AffinePts l₀, α x * (α x - 1)) +
      d₂ * (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l * (M - f p l)) =
    d₁ * ((∑ p ∈ S, m p) ^ 2 - (∑ p ∈ S, (m p) ^ 2) - d₂ * (d₁ - M) * ∑ p ∈ S, m p) := by
  have hbase := sum_mul_sub_one_of_sum_proj_eq S f m α d₁ d₂ hd₁_ne hd hm hα
  have hshift :
      (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l * (d₁ - f p l)) =
        (∑ p ∈ S, ∑ l : Pencil l₀ p.1, f p l * (M - f p l)) +
          (d₁ - M) * d₁ * ∑ p ∈ S, m p := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [mul_assoc, ← hm p hp, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => by ring
  rw [hshift] at hbase
  linear_combination hbase

/-- General `M`-Bounded Dual Codeword Carry Identity: For any `M : R`, if `lineSum p g l = d₁ * φ p l`
and `∑ x, g x = d₁ * S` (`d₁ * d₂ = n`), then
`d₁ * ∑ p, ∑ l, φ p l * (φ p l - 1) + d₂ * ∑ x, g x * (M - g x) =
 d₁ * (S * (S - 1 - d₂ * (d₁ - M)))`. -/
theorem sum_div_lineSum_mul_sub_gen {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S M : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₁ * (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) +
      d₂ * (∑ x : AffinePts l₀, g x * (M - g x)) =
    d₁ * (S * (S - 1 - d₂ * (d₁ - M))) := by
  have hbase := sum_div_lineSum_mul_sub_one g φ d₁ d₂ S hd₁_ne hd hsum hφ
  have hshift :
      (∑ x : AffinePts l₀, g x * (d₁ - g x)) =
        (∑ x : AffinePts l₀, g x * (M - g x)) + (d₁ - M) * (d₁ * S) := by
    rw [← hsum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => by ring
  rw [hshift] at hbase
  linear_combination hbase

/-- For any integer `z : ℤ`, `z * (z - 1) ≥ 0`. -/
lemma int_mul_sub_one_nonneg (z : ℤ) : 0 ≤ z * (z - 1) := by
  rcases le_or_gt z 0 with hz | hz
  · nlinarith
  · have hz1 : 1 ≤ z := hz
    nlinarith

/-- Non-negativity Corollary for Bounded Dual Codeword Lifts over `ℤ`: If `0 ≤ g x ≤ M` for all `x`,
`d₁ > 0`, `d₂ ≥ 0`, `d₁ * d₂ = n`, `lineSum p g l = d₁ * φ p l`, and `∑ x, g x = d₁ * S`, then
`0 ≤ S * (S - 1 - d₂ * (d₁ - M))`. -/
theorem mul_sub_nonneg_of_div_lineSum_bdd {l₀ : L}
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (d₁ d₂ S M : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hbdd : ∀ x : AffinePts l₀, 0 ≤ g x ∧ g x ≤ M)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    0 ≤ S * (S - 1 - d₂ * (d₁ - M)) := by
  have hid := sum_div_lineSum_mul_sub_gen g φ d₁ d₂ S M (ne_of_gt hd₁_pos) hd hsum hφ
  have h1 : 0 ≤ ∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1) :=
    sum_nonneg fun p _ => sum_nonneg fun l _ => int_mul_sub_one_nonneg (φ p l)
  have h2 : 0 ≤ ∑ x : AffinePts l₀, g x * (M - g x) :=
    sum_nonneg fun x _ => mul_nonneg (hbdd x).1 (sub_nonneg.mpr (hbdd x).2)
  have h_lhs : 0 ≤ d₁ * (S * (S - 1 - d₂ * (d₁ - M))) := by
    rw [← hid]
    exact add_nonneg (mul_nonneg (le_of_lt hd₁_pos) h1) (mul_nonneg hd₂_nonneg h2)
  exact nonneg_of_mul_nonneg_right h_lhs hd₁_pos

/-- Universal 2-Line Secant Evaluation Lemma: If `g : AffinePts l₀ → R` vanishes outside two distinct
lines `l₁ ≠ l₂` of `Pencil l₀ p₂`, then for any `x₁` on `l₁` and `x₂` on `l₂`, the line `x₁x₂` in
pencil `p = dirPt hx₁₂` (`p ≠ p₂`) meets `l₁ ∪ l₂` only at `{x₁, x₂}`, so
`lineSum p g (proj p x₁) = g x₁ + g x₂`. -/
theorem lineSum_dirPt_of_two_lines {R : Type*} [AddCommMonoid R] {l₀ : L}
    (p₂ : { pt : P // pt ∈ l₀ }) (l₁ l₂ : Pencil l₀ p₂.1) (hl₁₂ : l₁ ≠ l₂)
    (g : AffinePts l₀ → R)
    (hsupp : ∀ y : AffinePts l₀,
        proj l₀ p₂.1 p₂.2 y ≠ l₁ → proj l₀ p₂.1 p₂.2 y ≠ l₂ → g y = 0)
    (x₁ x₂ : AffinePts l₀)
    (hx₁ : proj l₀ p₂.1 p₂.2 x₁ = l₁) (hx₂ : proj l₀ p₂.1 p₂.2 x₂ = l₂) :
    ∃ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ ∧
      proj l₀ p.1 p.2 x₁ = proj l₀ p.1 p.2 x₂ ∧
      lineSum p g (proj l₀ p.1 p.2 x₁) = g x₁ + g x₂ := by
  have hx_ne : x₁ ≠ x₂ := fun h => hl₁₂ (hx₁.symm.trans ((congrArg (proj l₀ p₂.1 p₂.2) h).trans hx₂))
  have hx₁₂ : x₁.1 ≠ x₂.1 := fun h => hx_ne (Subtype.ext h)
  let p := dirPt hx₁₂
  have hp_proj : proj l₀ p.1 p.2 x₁ = proj l₀ p.1 p.2 x₂ :=
    (proj_eq_proj_iff_of_ne hx₁₂ p).mpr rfl
  have hp_ne : p ≠ p₂ := by
    intro hp_eq
    have hproj₂ : proj l₀ p₂.1 p₂.2 x₁ = proj l₀ p₂.1 p₂.2 x₂ :=
      (proj_eq_proj_iff_of_ne hx₁₂ p₂).mpr hp_eq.symm
    exact hl₁₂ (hx₁.symm.trans (hproj₂.trans hx₂))
  have hp_val_ne : p.1 ≠ p₂.1 := fun h => hp_ne (Subtype.ext h)
  refine ⟨p, hp_ne, hp_proj, ?_⟩
  unfold lineSum
  have h_only : ∀ y : AffinePts l₀,
      (if proj l₀ p.1 p.2 y = proj l₀ p.1 p.2 x₁ then g y else 0) =
        if y = x₁ then g x₁ else if y = x₂ then g x₂ else 0 := by
    intro y
    by_cases hy₁ : y = x₁
    · subst hy₁
      simp
    · by_cases hy₂ : y = x₂
      · subst hy₂
        rw [if_neg hx_ne.symm, if_pos rfl, if_pos hp_proj.symm]
      · rw [if_neg hy₁, if_neg hy₂]
        split_ifs with hpy
        · refine hsupp y (fun hyl₁ => hy₁ ?_) (fun hyl₂ => hy₂ ?_)
          · exact (gridEquiv p.2 p₂.2 hp_val_ne).injective
              (Prod.ext hpy (hyl₁.trans hx₁.symm))
          · exact (gridEquiv p.2 p₂.2 hp_val_ne).injective
              (Prod.ext (hpy.trans hp_proj) (hyl₂.trans hx₂.symm))
        · rfl
  simp_rw [h_only]
  rw [← sum_erase_add univ _ (mem_univ x₁), if_pos rfl]
  have hx₂_er : x₂ ∈ (univ : Finset (AffinePts l₀)).erase x₁ :=
    mem_erase.mpr ⟨hx_ne.symm, mem_univ x₂⟩
  rw [← sum_erase_add (univ.erase x₁) _ hx₂_er, if_neg hx_ne.symm, if_pos rfl]
  have hrest :
      (∑ y ∈ ((univ : Finset (AffinePts l₀)).erase x₁).erase x₂,
          if y = x₁ then g x₁ else if y = x₂ then g x₂ else 0) = 0 := by
    refine sum_eq_zero fun y hy => ?_
    have hy₂ : y ≠ x₂ := (mem_erase.mp hy).1
    have hy₁ : y ≠ x₁ := (mem_erase.mp (mem_erase.mp hy).2).1
    rw [if_neg hy₁, if_neg hy₂]
  rw [hrest, zero_add, add_comm]

/-- Universal 2-Line Rigidity over any `AddCommGroup R`: If `g : AffinePts l₀ → R` vanishes outside
two distinct lines `l₁ ≠ l₂` of `Pencil l₀ p₂` and has `lineSum p g l = 0` for all `p ≠ p₂`, then
`g x₁ + g x₂ = 0` for all `x₁ ∈ l₁` and `x₂ ∈ l₂`. -/
theorem add_eq_zero_of_two_lines_lineSum_eq_zero {R : Type*} [AddCommGroup R] {l₀ : L}
    (p₂ : { pt : P // pt ∈ l₀ }) (l₁ l₂ : Pencil l₀ p₂.1) (hl₁₂ : l₁ ≠ l₂)
    (g : AffinePts l₀ → R)
    (hsupp : ∀ y : AffinePts l₀,
        proj l₀ p₂.1 p₂.2 y ≠ l₁ → proj l₀ p₂.1 p₂.2 y ≠ l₂ → g y = 0)
    (hline : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p g l = 0)
    (x₁ x₂ : AffinePts l₀)
    (hx₁ : proj l₀ p₂.1 p₂.2 x₁ = l₁) (hx₂ : proj l₀ p₂.1 p₂.2 x₂ = l₂) :
    g x₁ + g x₂ = 0 := by
  rcases lineSum_dirPt_of_two_lines p₂ l₁ l₂ hl₁₂ g hsupp x₁ x₂ hx₁ hx₂ with
    ⟨p, hp_ne, _, hsum_eq⟩
  rw [← hsum_eq, hline p hp_ne]

/-- Upper-Bound Carry Positivity Identity: For any pencil-dependent bound `M₂ : { pt // pt ∈ l₀ } → R`,
if `lineSum p g l = d₁ * φ p l` and `∑ x, g x = d₁ * S` (`d₁ * d₂ = n`), then
`d₂ * ∑ x, g x * (g x - 1) + d₁ * ∑ p, ∑ l, φ p l * (M₂ p - φ p l) =
 d₁ * (S * ((∑ p, M₂ p) - d₂ - S))`. -/
theorem sum_mul_sub_one_add_div_lineSum_mul_sub {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (M₂ : { pt : P // pt ∈ l₀ } → R)
    (d₁ d₂ S : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₂ * (∑ x : AffinePts l₀, g x * (g x - 1)) +
      d₁ * (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (M₂ p - φ p l)) =
    d₁ * (S * ((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - d₂ - S)) := by
  have hbase := sum_div_lineSum_mul_sub_gen g φ d₁ d₂ S 1 hd₁_ne hd hsum hφ
  have hg_neg :
      (∑ x : AffinePts l₀, g x * (g x - 1)) = -∑ x : AffinePts l₀, g x * (1 - g x) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => by ring
  have hφ_sum : ∀ p : { pt : P // pt ∈ l₀ }, (∑ l : Pencil l₀ p.1, φ p l) = S := by
    intro p
    apply mul_left_cancel₀ hd₁_ne
    rw [← hsum, ← sum_lineSum p, mul_sum]
    exact sum_congr rfl fun l _ => (hφ p l).symm
  have hφ_shift :
      (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (M₂ p - φ p l)) =
        S * (∑ p : { pt : P // pt ∈ l₀ }, M₂ p) -
          (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) -
          ((ProjectivePlane.order P L : R) + 1) * S := by
    have h1 :
        (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1,
            (φ p l * (M₂ p - φ p l) + φ p l * (φ p l - 1))) =
          (∑ p : { pt : P // pt ∈ l₀ }, (M₂ p - 1) * S) := by
      refine sum_congr rfl fun p _ => ?_
      rw [← hφ_sum p, mul_sum]
      refine sum_congr rfl fun l _ => by ring
    have h2 :
        (∑ p : { pt : P // pt ∈ l₀ }, (M₂ p - 1) * S) =
          S * (∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - ((ProjectivePlane.order P L : R) + 1) * S := by
      simp_rw [sub_mul, one_mul]
      rw [sum_sub_distrib, ← sum_mul, mul_comm S, sum_const, card_univ, card_on_line, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
    have h3 :
        (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1,
            (φ p l * (M₂ p - φ p l) + φ p l * (φ p l - 1))) =
          (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (M₂ p - φ p l)) +
            (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => sum_add_distrib
    linear_combination h1 - h3 + h2
  rw [hg_neg, hφ_shift, ← hd]
  linear_combination -hbase

/-- Non-negativity Corollary for Bounded Carries over `ℤ`: If `φ p l ≤ M₂ p` for all `p, l` and
`g x ≥ 0`, then `0 ≤ S * ((∑ p, M₂ p) - d₂ - S)`. -/
theorem mul_sub_nonneg_of_carry_bdd {l₀ : L}
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (M₂ : { pt : P // pt ∈ l₀ } → ℤ)
    (d₁ d₂ S : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hφ_bdd : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), 0 ≤ φ p l ∧ φ p l ≤ M₂ p)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    0 ≤ S * ((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - d₂ - S) := by
  have hid := sum_mul_sub_one_add_div_lineSum_mul_sub g φ M₂ d₁ d₂ S (ne_of_gt hd₁_pos) hd hsum hφ
  have h1 : 0 ≤ ∑ x : AffinePts l₀, g x * (g x - 1) :=
    sum_nonneg fun x _ => int_mul_sub_one_nonneg (g x)
  have h2 : 0 ≤ ∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (M₂ p - φ p l) :=
    sum_nonneg fun p _ => sum_nonneg fun l _ =>
      mul_nonneg (hφ_bdd p l).1 (sub_nonneg.mpr (hφ_bdd p l).2)
  have h_lhs : 0 ≤ d₁ * (S * ((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - d₂ - S)) := by
    rw [← hid]
    exact add_nonneg (mul_nonneg hd₂_nonneg h1) (mul_nonneg (le_of_lt hd₁_pos) h2)
  exact nonneg_of_mul_nonneg_right h_lhs hd₁_pos

/-- Two-Sided Carry Sandwich Theorem: For any nonzero integer codeword lift `0 ≤ g x ≤ M₁` with
carries `0 ≤ φ p l ≤ M₂ p` (`S > 0`), `S` is sandwiched between `d₂ * (d₁ - M₁) + 1` and
`(∑ p, M₂ p) - d₂`, forcing `d₂ * (d₁ - M₁ + 1) + 1 ≤ ∑ p, M₂ p`. -/
theorem le_sum_carry_bound_of_div_lineSum_bdd {l₀ : L}
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (M₁ : ℤ) (M₂ : { pt : P // pt ∈ l₀ } → ℤ)
    (d₁ d₂ S : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂) (hS_pos : 0 < S)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hg_bdd : ∀ x : AffinePts l₀, 0 ≤ g x ∧ g x ≤ M₁)
    (hφ_bdd : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), 0 ≤ φ p l ∧ φ p l ≤ M₂ p)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₂ * (d₁ - M₁) + 1 ≤ S ∧
      S ≤ (∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - d₂ ∧
      d₂ * (d₁ - M₁ + 1) + 1 ≤ ∑ p : { pt : P // pt ∈ l₀ }, M₂ p := by
  have hlow_mul := mul_sub_nonneg_of_div_lineSum_bdd g φ d₁ d₂ S M₁ hd₁_pos hd₂_nonneg hd hg_bdd hsum hφ
  have hhigh_mul := mul_sub_nonneg_of_carry_bdd g φ M₂ d₁ d₂ S hd₁_pos hd₂_nonneg hd hφ_bdd hsum hφ
  have hlow : d₂ * (d₁ - M₁) + 1 ≤ S := by
    have h := nonneg_of_mul_nonneg_right hlow_mul hS_pos
    linarith
  have hhigh : S ≤ (∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - d₂ := by
    have h := nonneg_of_mul_nonneg_right hhigh_mul hS_pos
    linarith
  refine ⟨hlow, hhigh, by linarith⟩

/-- 1-Pencil Split Carry Identity: Separating a distinguished pencil `p₂ ∈ l₀` in
`sum_div_lineSum_mul_sub_gen` cancels the `-S` linear term against `∑ l, φ p₂ l = S`, yielding
`d₁ * ∑ p ∈ univ.erase p₂, ∑ l, φ p l * (φ p l - 1) + d₂ * ∑ x, g x * (M₁ - g x) =
 d₁ * (S^2 - (∑ l, (φ p₂ l)^2) - d₂ * (d₁ - M₁) * S)`. -/
theorem sum_div_lineSum_erase_mul_sub_gen {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (p₂ : { pt : P // pt ∈ l₀ })
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S M₁ : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₁ * (∑ p ∈ univ.erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) +
      d₂ * (∑ x : AffinePts l₀, g x * (M₁ - g x)) =
    d₁ * (S ^ 2 - (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) - d₂ * (d₁ - M₁) * S) := by
  have hbase := sum_div_lineSum_mul_sub_gen g φ d₁ d₂ S M₁ hd₁_ne hd hsum hφ
  rw [← sum_erase_add univ _ (mem_univ p₂)] at hbase
  have hφ₂_sum : (∑ l : Pencil l₀ p₂.1, φ p₂ l) = S := by
    apply mul_left_cancel₀ hd₁_ne
    rw [← hsum, ← sum_lineSum p₂, mul_sum]
    exact sum_congr rfl fun l _ => (hφ p₂ l).symm
  have hφ₂_sq :
      (∑ l : Pencil l₀ p₂.1, φ p₂ l * (φ p₂ l - 1)) =
        (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) - S := by
    rw [← hφ₂_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => by ring
  rw [hφ₂_sq] at hbase
  linear_combination hbase

/-- Upper 1-Pencil Split Carry Identity: Separating `p₂ ∈ l₀` with uniform bound `M₂` on `p ≠ p₂` gives
`d₂ * ∑ x, g x * (g x - 1) + d₁ * ∑ p ∈ univ.erase p₂, ∑ l, φ p l * (M₂ - φ p l) =
 d₁ * ((∑ l, (φ p₂ l)^2) - S^2 + d₂ * (d₁ * M₂ - 1) * S)`. -/
theorem sum_mul_sub_one_add_div_lineSum_erase_mul_sub {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (p₂ : { pt : P // pt ∈ l₀ })
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S M₂ : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₂ * (∑ x : AffinePts l₀, g x * (g x - 1)) +
      d₁ * (∑ p ∈ univ.erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (M₂ - φ p l)) =
    d₁ * ((∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) - S ^ 2 + d₂ * (d₁ * M₂ - 1) * S) := by
  have hbase := sum_div_lineSum_erase_mul_sub_gen p₂ g φ d₁ d₂ S 1 hd₁_ne hd hsum hφ
  have hg_neg :
      (∑ x : AffinePts l₀, g x * (g x - 1)) = -∑ x : AffinePts l₀, g x * (1 - g x) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => by ring
  have hφ_sum : ∀ p : { pt : P // pt ∈ l₀ }, (∑ l : Pencil l₀ p.1, φ p l) = S := by
    intro p
    apply mul_left_cancel₀ hd₁_ne
    rw [← hsum, ← sum_lineSum p, mul_sum]
    exact sum_congr rfl fun l _ => (hφ p l).symm
  have hcard : ((univ : Finset { pt : P // pt ∈ l₀ }).erase p₂).card =
      ProjectivePlane.order P L := by
    rw [card_erase_of_mem (mem_univ p₂), card_univ, card_on_line]
    omega
  have hφ_shift :
      (∑ p ∈ univ.erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (M₂ - φ p l)) =
        (ProjectivePlane.order P L : R) * (M₂ - 1) * S -
          (∑ p ∈ univ.erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) := by
    have h1 :
        (∑ p ∈ univ.erase p₂, ∑ l : Pencil l₀ p.1,
            (φ p l * (M₂ - φ p l) + φ p l * (φ p l - 1))) =
          (ProjectivePlane.order P L : R) * (M₂ - 1) * S := by
      have hp_each : ∀ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          (∑ l : Pencil l₀ p.1, (φ p l * (M₂ - φ p l) + φ p l * (φ p l - 1))) = (M₂ - 1) * S := by
        intro p _
        rw [← hφ_sum p, mul_sum]
        refine sum_congr rfl fun l _ => by ring
      rw [sum_congr rfl hp_each, sum_const, hcard, nsmul_eq_mul, mul_assoc]
    have h2 :
        (∑ p ∈ univ.erase p₂, ∑ l : Pencil l₀ p.1,
            (φ p l * (M₂ - φ p l) + φ p l * (φ p l - 1))) =
          (∑ p ∈ univ.erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (M₂ - φ p l)) +
            (∑ p ∈ univ.erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => sum_add_distrib
    linear_combination h1 - h2
  rw [hg_neg, hφ_shift, ← hd]
  linear_combination -hbase

/-- 1-Pencil Split Carry Sandwich over `ℤ`: For `0 ≤ g x ≤ M₁` and `0 ≤ φ p l ≤ M₂` on `p ≠ p₂`,
`d₂ * (d₁ - M₁) * S ≤ S^2 - ∑ l, (φ p₂ l)^2 ≤ d₂ * (d₁ * M₂ - 1) * S`. -/
theorem le_sub_sq_of_div_lineSum_erase_bdd {l₀ : L}
    (p₂ : { pt : P // pt ∈ l₀ })
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (d₁ d₂ S M₁ M₂ : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hg_bdd : ∀ x : AffinePts l₀, 0 ≤ g x ∧ g x ≤ M₁)
    (hφ_bdd : ∀ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
        ∀ l : Pencil l₀ p.1, 0 ≤ φ p l ∧ φ p l ≤ M₂)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₂ * (d₁ - M₁) * S ≤ S ^ 2 - (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) ∧
      S ^ 2 - (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) ≤ d₂ * (d₁ * M₂ - 1) * S := by
  have hid₁ := sum_div_lineSum_erase_mul_sub_gen p₂ g φ d₁ d₂ S M₁ (ne_of_gt hd₁_pos) hd hsum hφ
  have hid₂ := sum_mul_sub_one_add_div_lineSum_erase_mul_sub p₂ g φ d₁ d₂ S M₂
    (ne_of_gt hd₁_pos) hd hsum hφ
  have h1_nonneg :
      0 ≤ d₁ * (S ^ 2 - (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) - d₂ * (d₁ - M₁) * S) := by
    rw [← hid₁]
    refine add_nonneg (mul_nonneg (le_of_lt hd₁_pos) ?_) (mul_nonneg hd₂_nonneg ?_)
    · exact sum_nonneg fun p _ => sum_nonneg fun l _ => int_mul_sub_one_nonneg (φ p l)
    · exact sum_nonneg fun x _ => mul_nonneg (hg_bdd x).1 (sub_nonneg.mpr (hg_bdd x).2)
  have h2_nonneg :
      0 ≤ d₁ * ((∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) - S ^ 2 + d₂ * (d₁ * M₂ - 1) * S) := by
    rw [← hid₂]
    refine add_nonneg (mul_nonneg hd₂_nonneg ?_) (mul_nonneg (le_of_lt hd₁_pos) ?_)
    · exact sum_nonneg fun x _ => int_mul_sub_one_nonneg (g x)
    · exact sum_nonneg fun p hp => sum_nonneg fun l _ =>
        mul_nonneg (hφ_bdd p hp l).1 (sub_nonneg.mpr (hφ_bdd p hp l).2)
  have hlow := nonneg_of_mul_nonneg_right h1_nonneg hd₁_pos
  have hhigh := nonneg_of_mul_nonneg_right h2_nonneg hd₁_pos
  exact ⟨by linarith, by linarith⟩

/-- Cauchy–Schwarz Strip Lower Bound: If `g` vanishes outside `B ⊂ Pencil l₀ p₂` (`φ p₂ l = 0` for
`l ∉ B`) with `0 ≤ g x ≤ M₁`, `lineSum p g l = d₁ * φ p l`, and `∑ x, g x = d₁ * S`, then
`B.card * d₂ * (d₁ - M₁) * S ≤ (B.card - 1) * S^2`. -/
theorem card_mul_le_of_strip_div_lineSum_bdd {l₀ : L}
    (p₂ : { pt : P // pt ∈ l₀ }) (B : Finset (Pencil l₀ p₂.1))
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (d₁ d₂ S M₁ : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hg_bdd : ∀ x : AffinePts l₀, 0 ≤ g x ∧ g x ≤ M₁)
    (hφ₂_supp : ∀ l : Pencil l₀ p₂.1, l ∉ B → φ p₂ l = 0)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    (B.card : ℤ) * d₂ * (d₁ - M₁) * S ≤ ((B.card : ℤ) - 1) * S ^ 2 := by
  have hid₁ := sum_div_lineSum_erase_mul_sub_gen p₂ g φ d₁ d₂ S M₁ (ne_of_gt hd₁_pos) hd hsum hφ
  have h1_nonneg :
      0 ≤ d₁ * (S ^ 2 - (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) - d₂ * (d₁ - M₁) * S) := by
    rw [← hid₁]
    refine add_nonneg (mul_nonneg (le_of_lt hd₁_pos) ?_) (mul_nonneg hd₂_nonneg ?_)
    · exact sum_nonneg fun p _ => sum_nonneg fun l _ => int_mul_sub_one_nonneg (φ p l)
    · exact sum_nonneg fun x _ => mul_nonneg (hg_bdd x).1 (sub_nonneg.mpr (hg_bdd x).2)
  have hlow := nonneg_of_mul_nonneg_right h1_nonneg hd₁_pos
  have hφ₂_sum : (∑ l ∈ B, φ p₂ l) = S := by
    have htot : (∑ l : Pencil l₀ p₂.1, φ p₂ l) = S := by
      apply mul_left_cancel₀ (ne_of_gt hd₁_pos)
      rw [← hsum, ← sum_lineSum p₂, mul_sum]
      exact sum_congr rfl fun l _ => (hφ p₂ l).symm
    rw [← htot]
    exact sum_subset (subset_univ B) fun l _ hlB => hφ₂_supp l hlB
  have hφ₂_sq_eq : (∑ l ∈ B, (φ p₂ l) ^ 2) = ∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2 := by
    refine sum_subset (subset_univ B) fun l _ hlB => ?_
    rw [hφ₂_supp l hlB, sq, mul_zero]
  have hcs : S ^ 2 ≤ (B.card : ℤ) * ∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2 := by
    rw [← hφ₂_sum, ← hφ₂_sq_eq]
    exact sq_sum_le_card_mul_sum_sq
  have hB_nonneg : (0 : ℤ) ≤ (B.card : ℤ) := Nat.cast_nonneg B.card
  have hmul := mul_nonneg hB_nonneg hlow
  nlinarith

/-- Cauchy–Schwarz Syzygy Pencil-Support Bound: If `0 ≤ f p l ≤ M` for `p ∈ S`, `∑ l, f p l = d₁ * m p`,
and `∑ p ∈ S, f p (proj p x) = d₁ * α x`, then
`S.card * d₂ * (d₁ - M) * (∑ p ∈ S, m p) ≤ (S.card - 1) * (∑ p ∈ S, m p)^2`. -/
theorem card_mul_le_of_sum_proj_eq_bdd {l₀ : L}
    (S : Finset { pt : P // pt ∈ l₀ })
    (f : ∀ pt : { pt : P // pt ∈ l₀ }, Pencil l₀ pt.1 → ℤ)
    (m : { pt : P // pt ∈ l₀ } → ℤ) (α : AffinePts l₀ → ℤ)
    (d₁ d₂ M : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hf_bdd : ∀ p ∈ S, ∀ l : Pencil l₀ p.1, 0 ≤ f p l ∧ f p l ≤ M)
    (hm : ∀ p ∈ S, (∑ l : Pencil l₀ p.1, f p l) = d₁ * m p)
    (hα : ∀ x : AffinePts l₀, (∑ p ∈ S, f p (proj l₀ p.1 p.2 x)) = d₁ * α x) :
    (S.card : ℤ) * d₂ * (d₁ - M) * (∑ p ∈ S, m p) ≤
      ((S.card : ℤ) - 1) * (∑ p ∈ S, m p) ^ 2 := by
  have hid := sum_mul_sub_of_sum_proj_eq_gen S f m α d₁ d₂ M (ne_of_gt hd₁_pos) hd hm hα
  have h_nonneg :
      0 ≤ d₁ * ((∑ p ∈ S, m p) ^ 2 - (∑ p ∈ S, (m p) ^ 2) - d₂ * (d₁ - M) * ∑ p ∈ S, m p) := by
    rw [← hid]
    refine add_nonneg (mul_nonneg (le_of_lt hd₁_pos) ?_) (mul_nonneg hd₂_nonneg ?_)
    · exact sum_nonneg fun x _ => int_mul_sub_one_nonneg (α x)
    · exact sum_nonneg fun p hp => sum_nonneg fun l _ =>
        mul_nonneg (hf_bdd p hp l).1 (sub_nonneg.mpr (hf_bdd p hp l).2)
  have hlow := nonneg_of_mul_nonneg_right h_nonneg hd₁_pos
  have hcs : (∑ p ∈ S, m p) ^ 2 ≤ (S.card : ℤ) * ∑ p ∈ S, (m p) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hS_nonneg : (0 : ℤ) ≤ (S.card : ℤ) := Nat.cast_nonneg S.card
  have hmul := mul_nonneg hS_nonneg hlow
  nlinarith

/-- Master Strip Carry Sandwich Theorem: If `g` vanishes outside `B ⊂ Pencil l₀ p₂` (`φ p₂ l = 0` for
`l ∉ B`) with `0 ≤ g x ≤ M₁`, `0 ≤ φ p l ≤ M₂` for `p ≠ p₂`, `0 ≤ φ p₂ l ≤ K₂` for `l ∈ B`, and
`S > 0`, then:
1. `B.card * d₂ * (d₁ - M₁) ≤ (B.card - 1) * S`, and
2. `S ≤ K₂ + d₂ * (d₁ * M₂ - 1)`. -/
theorem strip_carry_sandwich_of_div_lineSum_bdd {l₀ : L}
    (p₂ : { pt : P // pt ∈ l₀ }) (B : Finset (Pencil l₀ p₂.1))
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (d₁ d₂ S M₁ M₂ K₂ : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂) (hS_pos : 0 < S)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hg_bdd : ∀ x : AffinePts l₀, 0 ≤ g x ∧ g x ≤ M₁)
    (hφ_bdd : ∀ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
        ∀ l : Pencil l₀ p.1, 0 ≤ φ p l ∧ φ p l ≤ M₂)
    (hφ₂_bdd : ∀ l : Pencil l₀ p₂.1, 0 ≤ φ p₂ l ∧ φ p₂ l ≤ K₂)
    (hφ₂_supp : ∀ l : Pencil l₀ p₂.1, l ∉ B → φ p₂ l = 0)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    (B.card : ℤ) * d₂ * (d₁ - M₁) ≤ ((B.card : ℤ) - 1) * S ∧
      S ≤ K₂ + d₂ * (d₁ * M₂ - 1) := by
  have hcs_strip := card_mul_le_of_strip_div_lineSum_bdd p₂ B g φ d₁ d₂ S M₁
    hd₁_pos hd₂_nonneg hd hg_bdd hφ₂_supp hsum hφ
  have hlow : (B.card : ℤ) * d₂ * (d₁ - M₁) ≤ ((B.card : ℤ) - 1) * S := by
    have h : 0 ≤ S * (((B.card : ℤ) - 1) * S - (B.card : ℤ) * d₂ * (d₁ - M₁)) := by
      nlinarith
    have h' := nonneg_of_mul_nonneg_right h hS_pos
    linarith
  have hsplit := (le_sub_sq_of_div_lineSum_erase_bdd p₂ g φ d₁ d₂ S M₁ M₂
    hd₁_pos hd₂_nonneg hd hg_bdd hφ_bdd hsum hφ).2
  have hφ₂_sum : (∑ l : Pencil l₀ p₂.1, φ p₂ l) = S := by
    apply mul_left_cancel₀ (ne_of_gt hd₁_pos)
    rw [← hsum, ← sum_lineSum p₂, mul_sum]
    exact sum_congr rfl fun l _ => (hφ p₂ l).symm
  have hφ₂_sq_le : (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) ≤ K₂ * S := by
    rw [← hφ₂_sum, mul_sum]
    refine sum_le_sum fun l _ => ?_
    have hnonneg : 0 ≤ φ p₂ l * (K₂ - φ p₂ l) :=
      mul_nonneg (hφ₂_bdd l).1 (sub_nonneg.mpr (hφ₂_bdd l).2)
    nlinarith
  have hhigh_mul : 0 ≤ S * (K₂ + d₂ * (d₁ * M₂ - 1) - S) := by
    nlinarith
  have hhigh' := nonneg_of_mul_nonneg_right hhigh_mul hS_pos
  exact ⟨hlow, by linarith⟩

/-- 2-Pencil Split Carry Identity: Separating two distinct pencils `p₁ ≠ p₂ ∈ l₀` in
`sum_div_lineSum_mul_sub_gen` yields
`d₁ * ∑ p ∈ (univ.erase p₁).erase p₂, ∑ l, φ p l * (φ p l - 1) + d₂ * ∑ x, g x * (M₁ - g x) =
 d₁ * (S^2 - (∑ l, (φ p₁ l)^2) - (∑ l, (φ p₂ l)^2) + (1 - d₂ * (d₁ - M₁)) * S)`. -/
theorem sum_div_lineSum_erase_two_mul_sub_gen {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S M₁ : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₁ * (∑ p ∈ (univ.erase p₁).erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) +
      d₂ * (∑ x : AffinePts l₀, g x * (M₁ - g x)) =
    d₁ * (S ^ 2 - (∑ l : Pencil l₀ p₁.1, (φ p₁ l) ^ 2) -
      (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) + (1 - d₂ * (d₁ - M₁)) * S) := by
  have hbase := sum_div_lineSum_erase_mul_sub_gen p₁ g φ d₁ d₂ S M₁ hd₁_ne hd hsum hφ
  have hp₂_mem : p₂ ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₁ :=
    mem_erase.mpr ⟨hne.symm, mem_univ p₂⟩
  rw [← sum_erase_add (univ.erase p₁) _ hp₂_mem] at hbase
  have hφ₂_sum : (∑ l : Pencil l₀ p₂.1, φ p₂ l) = S := by
    apply mul_left_cancel₀ hd₁_ne
    rw [← hsum, ← sum_lineSum p₂, mul_sum]
    exact sum_congr rfl fun l _ => (hφ p₂ l).symm
  have hφ₂_sq :
      (∑ l : Pencil l₀ p₂.1, φ p₂ l * (φ p₂ l - 1)) =
        (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) - S := by
    rw [← hφ₂_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => by ring
  rw [hφ₂_sq] at hbase
  linear_combination hbase

/-- 2-Pencil Cauchy–Schwarz Subgrid Lower Bound: If `φ p₁` is supported on `A ⊂ Pencil l₀ p₁` and
`φ p₂` is supported on `B ⊂ Pencil l₀ p₂` (`p₁ ≠ p₂`), with `0 ≤ g x ≤ M₁`, `lineSum p g l = d₁ * φ p l`,
and `∑ x, g x = d₁ * S`, then
`A.card * B.card * (d₂ * (d₁ - M₁) - 1) * S ≤ (A.card * B.card - A.card - B.card) * S^2`. -/
theorem subgrid_card_mul_le_of_div_lineSum_bdd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (d₁ d₂ S M₁ : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hg_bdd : ∀ x : AffinePts l₀, 0 ≤ g x ∧ g x ≤ M₁)
    (hφ₁_supp : ∀ l : Pencil l₀ p₁.1, l ∉ A → φ p₁ l = 0)
    (hφ₂_supp : ∀ l : Pencil l₀ p₂.1, l ∉ B → φ p₂ l = 0)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    (A.card : ℤ) * (B.card : ℤ) * (d₂ * (d₁ - M₁) - 1) * S ≤
      ((A.card : ℤ) * (B.card : ℤ) - (A.card : ℤ) - (B.card : ℤ)) * S ^ 2 := by
  have hid := sum_div_lineSum_erase_two_mul_sub_gen hne g φ d₁ d₂ S M₁ (ne_of_gt hd₁_pos) hd hsum hφ
  have h_nonneg :
      0 ≤ d₁ * (S ^ 2 - (∑ l : Pencil l₀ p₁.1, (φ p₁ l) ^ 2) -
        (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) + (1 - d₂ * (d₁ - M₁)) * S) := by
    rw [← hid]
    refine add_nonneg (mul_nonneg (le_of_lt hd₁_pos) ?_) (mul_nonneg hd₂_nonneg ?_)
    · exact sum_nonneg fun p _ => sum_nonneg fun l _ => int_mul_sub_one_nonneg (φ p l)
    · exact sum_nonneg fun x _ => mul_nonneg (hg_bdd x).1 (sub_nonneg.mpr (hg_bdd x).2)
  have hlow := nonneg_of_mul_nonneg_right h_nonneg hd₁_pos
  have hφ₁_sum : (∑ l ∈ A, φ p₁ l) = S := by
    have htot : (∑ l : Pencil l₀ p₁.1, φ p₁ l) = S := by
      apply mul_left_cancel₀ (ne_of_gt hd₁_pos)
      rw [← hsum, ← sum_lineSum p₁, mul_sum]
      exact sum_congr rfl fun l _ => (hφ p₁ l).symm
    rw [← htot]
    exact sum_subset (subset_univ A) fun l _ hlA => hφ₁_supp l hlA
  have hφ₁_sq_eq : (∑ l ∈ A, (φ p₁ l) ^ 2) = ∑ l : Pencil l₀ p₁.1, (φ p₁ l) ^ 2 := by
    refine sum_subset (subset_univ A) fun l _ hlA => ?_
    rw [hφ₁_supp l hlA, sq, mul_zero]
  have hcs₁ : S ^ 2 ≤ (A.card : ℤ) * ∑ l : Pencil l₀ p₁.1, (φ p₁ l) ^ 2 := by
    rw [← hφ₁_sum, ← hφ₁_sq_eq]
    exact sq_sum_le_card_mul_sum_sq
  have hφ₂_sum : (∑ l ∈ B, φ p₂ l) = S := by
    have htot : (∑ l : Pencil l₀ p₂.1, φ p₂ l) = S := by
      apply mul_left_cancel₀ (ne_of_gt hd₁_pos)
      rw [← hsum, ← sum_lineSum p₂, mul_sum]
      exact sum_congr rfl fun l _ => (hφ p₂ l).symm
    rw [← htot]
    exact sum_subset (subset_univ B) fun l _ hlB => hφ₂_supp l hlB
  have hφ₂_sq_eq : (∑ l ∈ B, (φ p₂ l) ^ 2) = ∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2 := by
    refine sum_subset (subset_univ B) fun l _ hlB => ?_
    rw [hφ₂_supp l hlB, sq, mul_zero]
  have hcs₂ : S ^ 2 ≤ (B.card : ℤ) * ∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2 := by
    rw [← hφ₂_sum, ← hφ₂_sq_eq]
    exact sq_sum_le_card_mul_sum_sq
  have hA_nonneg : (0 : ℤ) ≤ (A.card : ℤ) := Nat.cast_nonneg A.card
  have hB_nonneg : (0 : ℤ) ≤ (B.card : ℤ) := Nat.cast_nonneg B.card
  have hAB_low := mul_nonneg (mul_nonneg hA_nonneg hB_nonneg) hlow
  have hB_cs₁ := mul_nonneg hB_nonneg (sub_nonneg.mpr hcs₁)
  have hA_cs₂ := mul_nonneg hA_nonneg (sub_nonneg.mpr hcs₂)
  nlinarith

/-- Upper 2-Pencil Split Carry Identity: Separating `p₁ ≠ p₂ ∈ l₀` with uniform bound `M₂` on
`p ∉ {p₁, p₂}` gives
`d₂ * ∑ x, g x * (g x - 1) + d₁ * ∑ p ∈ (univ.erase p₁).erase p₂, ∑ l, φ p l * (M₂ - φ p l) =
 d₁ * ((∑ l, (φ p₁ l)^2) + (∑ l, (φ p₂ l)^2) - S^2 + ((d₁ * d₂ - 1) * M₂ - d₂) * S)`. -/
theorem sum_mul_sub_one_add_div_lineSum_erase_two_mul_sub {R : Type*} [CommRing R] [IsDomain R]
    {l₀ : L} {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S M₂ : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₂ * (∑ x : AffinePts l₀, g x * (g x - 1)) +
      d₁ * (∑ p ∈ (univ.erase p₁).erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (M₂ - φ p l)) =
    d₁ * ((∑ l : Pencil l₀ p₁.1, (φ p₁ l) ^ 2) + (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) - S ^ 2 +
      ((d₁ * d₂ - 1) * M₂ - d₂) * S) := by
  have hbase := sum_div_lineSum_erase_two_mul_sub_gen hne g φ d₁ d₂ S 1 hd₁_ne hd hsum hφ
  have hg_neg :
      (∑ x : AffinePts l₀, g x * (g x - 1)) = -∑ x : AffinePts l₀, g x * (1 - g x) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => by ring
  have hφ_sum : ∀ p : { pt : P // pt ∈ l₀ }, (∑ l : Pencil l₀ p.1, φ p l) = S := by
    intro p
    apply mul_left_cancel₀ hd₁_ne
    rw [← hsum, ← sum_lineSum p, mul_sum]
    exact sum_congr rfl fun l _ => (hφ p l).symm
  have hp₂_mem : p₂ ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₁ :=
    mem_erase.mpr ⟨hne.symm, mem_univ p₂⟩
  have hcard : (((univ : Finset { pt : P // pt ∈ l₀ }).erase p₁).erase p₂).card =
      ProjectivePlane.order P L - 1 := by
    rw [card_erase_of_mem hp₂_mem, card_erase_of_mem (mem_univ p₁), card_univ, card_on_line]
    omega
  have hpos : 1 ≤ ProjectivePlane.order P L := le_of_lt (ProjectivePlane.one_lt_order P L)
  have hφ_shift :
      (∑ p ∈ (univ.erase p₁).erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (M₂ - φ p l)) =
        (d₁ * d₂ - 1) * (M₂ - 1) * S -
          (∑ p ∈ (univ.erase p₁).erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) := by
    have h1 :
        (∑ p ∈ (univ.erase p₁).erase p₂, ∑ l : Pencil l₀ p.1,
            (φ p l * (M₂ - φ p l) + φ p l * (φ p l - 1))) =
          (d₁ * d₂ - 1) * (M₂ - 1) * S := by
      have hp_each : ∀ p ∈ ((univ : Finset { pt : P // pt ∈ l₀ }).erase p₁).erase p₂,
          (∑ l : Pencil l₀ p.1, (φ p l * (M₂ - φ p l) + φ p l * (φ p l - 1))) = (M₂ - 1) * S := by
        intro p _
        rw [← hφ_sum p, mul_sum]
        refine sum_congr rfl fun l _ => by ring
      rw [sum_congr rfl hp_each, sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one,
        ← hd, mul_assoc]
    have h2 :
        (∑ p ∈ (univ.erase p₁).erase p₂, ∑ l : Pencil l₀ p.1,
            (φ p l * (M₂ - φ p l) + φ p l * (φ p l - 1))) =
          (∑ p ∈ (univ.erase p₁).erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (M₂ - φ p l)) +
            (∑ p ∈ (univ.erase p₁).erase p₂, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun p _ => sum_add_distrib
    linear_combination h1 - h2
  rw [hg_neg, hφ_shift]
  linear_combination -hbase

/-- Master 2-Pencil Subgrid Carry Sandwich Theorem: If `φ p₁` is supported on `A ⊂ Pencil l₀ p₁` and
`φ p₂` is supported on `B ⊂ Pencil l₀ p₂` (`p₁ ≠ p₂`), with `0 ≤ g x ≤ M₁`, `0 ≤ φ p l ≤ M₂` for
`p ∉ {p₁, p₂}`, `0 ≤ φ p₁ l ≤ K₁`, `0 ≤ φ p₂ l ≤ K₂`, and `S > 0`, then:
1. `A.card * B.card * (d₂ * (d₁ - M₁) - 1) ≤ (A.card * B.card - A.card - B.card) * S`, and
2. `S ≤ K₁ + K₂ + (d₁ * d₂ - 1) * M₂ - d₂`. -/
theorem subgrid_carry_sandwich_of_div_lineSum_bdd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (d₁ d₂ S M₁ M₂ K₁ K₂ : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂) (hS_pos : 0 < S)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hg_bdd : ∀ x : AffinePts l₀, 0 ≤ g x ∧ g x ≤ M₁)
    (hφ_bdd : ∀ p ∈ ((univ : Finset { pt : P // pt ∈ l₀ }).erase p₁).erase p₂,
        ∀ l : Pencil l₀ p.1, 0 ≤ φ p l ∧ φ p l ≤ M₂)
    (hφ₁_bdd : ∀ l : Pencil l₀ p₁.1, 0 ≤ φ p₁ l ∧ φ p₁ l ≤ K₁)
    (hφ₂_bdd : ∀ l : Pencil l₀ p₂.1, 0 ≤ φ p₂ l ∧ φ p₂ l ≤ K₂)
    (hφ₁_supp : ∀ l : Pencil l₀ p₁.1, l ∉ A → φ p₁ l = 0)
    (hφ₂_supp : ∀ l : Pencil l₀ p₂.1, l ∉ B → φ p₂ l = 0)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    (A.card : ℤ) * (B.card : ℤ) * (d₂ * (d₁ - M₁) - 1) ≤
        ((A.card : ℤ) * (B.card : ℤ) - (A.card : ℤ) - (B.card : ℤ)) * S ∧
      S ≤ K₁ + K₂ + (d₁ * d₂ - 1) * M₂ - d₂ := by
  have hcs_sub := subgrid_card_mul_le_of_div_lineSum_bdd hne A B g φ d₁ d₂ S M₁
    hd₁_pos hd₂_nonneg hd hg_bdd hφ₁_supp hφ₂_supp hsum hφ
  have hlow : (A.card : ℤ) * (B.card : ℤ) * (d₂ * (d₁ - M₁) - 1) ≤
      ((A.card : ℤ) * (B.card : ℤ) - (A.card : ℤ) - (B.card : ℤ)) * S := by
    have h : 0 ≤ S * (((A.card : ℤ) * (B.card : ℤ) - (A.card : ℤ) - (B.card : ℤ)) * S -
        (A.card : ℤ) * (B.card : ℤ) * (d₂ * (d₁ - M₁) - 1)) := by
      nlinarith
    have h' := nonneg_of_mul_nonneg_right h hS_pos
    linarith
  have hid₂ := sum_mul_sub_one_add_div_lineSum_erase_two_mul_sub hne g φ d₁ d₂ S M₂
    (ne_of_gt hd₁_pos) hd hsum hφ
  have h2_nonneg :
      0 ≤ d₁ * ((∑ l : Pencil l₀ p₁.1, (φ p₁ l) ^ 2) + (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) - S ^ 2 +
        ((d₁ * d₂ - 1) * M₂ - d₂) * S) := by
    rw [← hid₂]
    refine add_nonneg (mul_nonneg hd₂_nonneg ?_) (mul_nonneg (le_of_lt hd₁_pos) ?_)
    · exact sum_nonneg fun x _ => int_mul_sub_one_nonneg (g x)
    · exact sum_nonneg fun p hp => sum_nonneg fun l _ =>
        mul_nonneg (hφ_bdd p hp l).1 (sub_nonneg.mpr (hφ_bdd p hp l).2)
  have hsplit := nonneg_of_mul_nonneg_right h2_nonneg hd₁_pos
  have hφ_sum : ∀ p : { pt : P // pt ∈ l₀ }, (∑ l : Pencil l₀ p.1, φ p l) = S := by
    intro p
    apply mul_left_cancel₀ (ne_of_gt hd₁_pos)
    rw [← hsum, ← sum_lineSum p, mul_sum]
    exact sum_congr rfl fun l _ => (hφ p l).symm
  have hφ₁_sq_le : (∑ l : Pencil l₀ p₁.1, (φ p₁ l) ^ 2) ≤ K₁ * S := by
    rw [← hφ_sum p₁, mul_sum]
    refine sum_le_sum fun l _ => ?_
    have hnonneg : 0 ≤ φ p₁ l * (K₁ - φ p₁ l) :=
      mul_nonneg (hφ₁_bdd l).1 (sub_nonneg.mpr (hφ₁_bdd l).2)
    nlinarith
  have hφ₂_sq_le : (∑ l : Pencil l₀ p₂.1, (φ p₂ l) ^ 2) ≤ K₂ * S := by
    rw [← hφ_sum p₂, mul_sum]
    refine sum_le_sum fun l _ => ?_
    have hnonneg : 0 ≤ φ p₂ l * (K₂ - φ p₂ l) :=
      mul_nonneg (hφ₂_bdd l).1 (sub_nonneg.mpr (hφ₂_bdd l).2)
    nlinarith
  have hhigh_mul : 0 ≤ S * (K₁ + K₂ + (d₁ * d₂ - 1) * M₂ - d₂ - S) := by
    nlinarith
  have hhigh' := nonneg_of_mul_nonneg_right hhigh_mul hS_pos
  exact ⟨hlow, by linarith⟩

/-- Cauchy–Schwarz Support-Scaled Carry Upper Bound: If `g : AffinePts l₀ → ℤ` vanishes outside
`X : Finset (AffinePts l₀)` with `0 ≤ φ p l ≤ M₂ p`, `lineSum p g l = d₁ * φ p l`, and
`∑ x, g x = d₁ * S`, then `(X.card + n) * S^2 ≤ X.card * S * ∑ p, M₂ p`. -/
theorem card_add_order_mul_le_of_carry_bdd {l₀ : L}
    (X : Finset (AffinePts l₀))
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (M₂ : { pt : P // pt ∈ l₀ } → ℤ)
    (d₁ d₂ S : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hsupp : ∀ x : AffinePts l₀, x ∉ X → g x = 0)
    (hφ_bdd : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), 0 ≤ φ p l ∧ φ p l ≤ M₂ p)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    ((X.card : ℤ) + (ProjectivePlane.order P L : ℤ)) * S ^ 2 ≤
      (X.card : ℤ) * S * ∑ p : { pt : P // pt ∈ l₀ }, M₂ p := by
  have hsq := sum_sq_lineSum g
  simp_rw [hφ] at hsq
  have hsq_lhs :
      (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, (d₁ * φ p l) ^ 2) =
        d₁ ^ 2 * ∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => by ring
  rw [hsq_lhs, hsum, ← hd] at hsq
  have hparseval :
      d₁ * (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2) =
        d₂ * (∑ x : AffinePts l₀, (g x) ^ 2) + d₁ * S ^ 2 := by
    apply mul_left_cancel₀ (ne_of_gt hd₁_pos)
    linear_combination hsq
  have hg_sum : (∑ x ∈ X, g x) = d₁ * S := by
    rw [← hsum]
    exact sum_subset (subset_univ X) fun x _ hxX => hsupp x hxX
  have hg_sq_eq : (∑ x ∈ X, (g x) ^ 2) = ∑ x : AffinePts l₀, (g x) ^ 2 := by
    refine sum_subset (subset_univ X) fun x _ hxX => ?_
    rw [hsupp x hxX, sq, mul_zero]
  have hcs : (d₁ * S) ^ 2 ≤ (X.card : ℤ) * ∑ x : AffinePts l₀, (g x) ^ 2 := by
    rw [← hg_sum, ← hg_sq_eq]
    exact sq_sum_le_card_mul_sum_sq
  have hφ_sum : ∀ p : { pt : P // pt ∈ l₀ }, (∑ l : Pencil l₀ p.1, φ p l) = S := by
    intro p
    apply mul_left_cancel₀ (ne_of_gt hd₁_pos)
    rw [← hsum, ← sum_lineSum p, mul_sum]
    exact sum_congr rfl fun l _ => (hφ p l).symm
  have hφ_sq_le :
      (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2) ≤
        S * ∑ p : { pt : P // pt ∈ l₀ }, M₂ p := by
    rw [mul_comm S, sum_mul]
    refine sum_le_sum fun p _ => ?_
    rw [← hφ_sum p, mul_sum]
    refine sum_le_sum fun l _ => ?_
    have hnonneg : 0 ≤ φ p l * (M₂ p - φ p l) :=
      mul_nonneg (hφ_bdd p l).1 (sub_nonneg.mpr (hφ_bdd p l).2)
    nlinarith
  have hX_nonneg : (0 : ℤ) ≤ (X.card : ℤ) := Nat.cast_nonneg X.card
  have h_cs_d₂ := mul_nonneg hd₂_nonneg (sub_nonneg.mpr hcs)
  have h_φ_d₁ := mul_nonneg (mul_nonneg hX_nonneg (le_of_lt hd₁_pos)) (sub_nonneg.mpr hφ_sq_le)
  have h_comb :
      0 ≤ d₁ * ((X.card : ℤ) * S * (∑ p : { pt : P // pt ∈ l₀ }, M₂ p) -
        ((X.card : ℤ) + (ProjectivePlane.order P L : ℤ)) * S ^ 2) := by
    nlinarith
  have h_res := nonneg_of_mul_nonneg_right h_comb hd₁_pos
  linarith

/-- Support-Refined Bhatia–Davis Carry Identity: If `g` vanishes outside `X : Finset (AffinePts l₀)`,
`lineSum p g l = d₁ * φ p l`, and `∑ x, g x = d₁ * S` (`d₁ * d₂ = n`), then
`d₁ * ∑ p, ∑ l, φ p l * (φ p l - 1) + d₂ * ∑ x ∈ X, (g x - 1) * (M₁ - g x) =
 d₁ * (S * (S - 1 - d₂ * (d₁ - M₁ - 1))) - d₂ * M₁ * X.card`. -/
theorem sum_div_lineSum_mul_sub_one_add_supp_mul_sub {R : Type*} [CommRing R] [IsDomain R] {l₀ : L}
    (X : Finset (AffinePts l₀))
    (g : AffinePts l₀ → R) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → R)
    (d₁ d₂ S M₁ : R) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : R))
    (hsupp : ∀ x : AffinePts l₀, x ∉ X → g x = 0)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₁ * (∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1)) +
      d₂ * (∑ x ∈ X, (g x - 1) * (M₁ - g x)) =
    d₁ * (S * (S - 1 - d₂ * (d₁ - M₁ - 1))) - d₂ * M₁ * (X.card : R) := by
  have hbase := sum_div_lineSum_mul_sub_gen g φ d₁ d₂ S (M₁ + 1) hd₁_ne hd hsum hφ
  have hg_sub : (∑ x ∈ X, g x * (M₁ + 1 - g x)) = ∑ x : AffinePts l₀, g x * (M₁ + 1 - g x) := by
    refine sum_subset (subset_univ X) fun x _ hxX => ?_
    rw [hsupp x hxX, zero_mul]
  have hg_shift :
      (∑ x ∈ X, (g x - 1) * (M₁ - g x)) =
        (∑ x : AffinePts l₀, g x * (M₁ + 1 - g x)) - M₁ * (X.card : R) := by
    rw [← hg_sub]
    have hcard : M₁ * (X.card : R) = ∑ x ∈ X, M₁ := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
    rw [hcard, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => by ring
  rw [hg_shift]
  linear_combination hbase

/-- Support Cardinality Upper Bound from Carry Non-negativity: If `1 ≤ g x ≤ M₁` for `x ∈ X` and
`g x = 0` for `x ∉ X`, with `lineSum p g l = d₁ * φ p l` and `∑ x, g x = d₁ * S`, then
`d₂ * M₁ * X.card ≤ d₁ * S * (S - 1 - d₂ * (d₁ - M₁ - 1))`. -/
theorem card_supp_mul_le_of_div_lineSum_bdd {l₀ : L}
    (X : Finset (AffinePts l₀))
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (d₁ d₂ S M₁ : ℤ) (hd₁_pos : 0 < d₁) (hd₂_nonneg : 0 ≤ d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hsupp : ∀ x : AffinePts l₀, x ∉ X → g x = 0)
    (hg_bdd : ∀ x ∈ X, 1 ≤ g x ∧ g x ≤ M₁)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₂ * M₁ * (X.card : ℤ) ≤ d₁ * S * (S - 1 - d₂ * (d₁ - M₁ - 1)) := by
  have hid := sum_div_lineSum_mul_sub_one_add_supp_mul_sub X g φ d₁ d₂ S M₁
    (ne_of_gt hd₁_pos) hd hsupp hsum hφ
  have h1 : 0 ≤ ∑ p : { pt : P // pt ∈ l₀ }, ∑ l : Pencil l₀ p.1, φ p l * (φ p l - 1) :=
    sum_nonneg fun p _ => sum_nonneg fun l _ => int_mul_sub_one_nonneg (φ p l)
  have h2 : 0 ≤ ∑ x ∈ X, (g x - 1) * (M₁ - g x) :=
    sum_nonneg fun x hx =>
      mul_nonneg (sub_nonneg.mpr (hg_bdd x hx).1) (sub_nonneg.mpr (hg_bdd x hx).2)
  have h_lhs : 0 ≤ d₁ * (S * (S - 1 - d₂ * (d₁ - M₁ - 1))) - d₂ * M₁ * (X.card : ℤ) := by
    rw [← hid]
    exact add_nonneg (mul_nonneg (le_of_lt hd₁_pos) h1) (mul_nonneg hd₂_nonneg h2)
  linarith

/-- Support- and Sum-Eliminated Quadratic Carry Bound: Combining `card_supp_mul_le_of_div_lineSum_bdd`
and `card_add_order_mul_le_of_carry_bdd` eliminates both `X.card` and `S`, proving
`d₂^2 * M₁ ≤ ((∑ p, M₂ p) - S) * (S - 1 - d₂ * (d₁ - M₁ - 1))` and
`4 * d₂^2 * M₁ ≤ ((∑ p, M₂ p) - 1 - d₂ * (d₁ - M₁ - 1))^2`. -/
theorem four_mul_sq_mul_le_sq_sum_carry_bound {l₀ : L}
    (X : Finset (AffinePts l₀))
    (g : AffinePts l₀ → ℤ) (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (M₁ : ℤ) (M₂ : { pt : P // pt ∈ l₀ } → ℤ)
    (d₁ d₂ S : ℤ) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂) (hS_pos : 0 < S)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hsupp : ∀ x : AffinePts l₀, x ∉ X → g x = 0)
    (hg_bdd : ∀ x ∈ X, 1 ≤ g x ∧ g x ≤ M₁)
    (hφ_bdd : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), 0 ≤ φ p l ∧ φ p l ≤ M₂ p)
    (hsum : (∑ x : AffinePts l₀, g x) = d₁ * S)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p g l = d₁ * φ p l) :
    d₂ ^ 2 * M₁ ≤
        ((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - S) * (S - 1 - d₂ * (d₁ - M₁ - 1)) ∧
      4 * d₂ ^ 2 * M₁ ≤ ((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - 1 - d₂ * (d₁ - M₁ - 1)) ^ 2 := by
  have hd₂_nonneg : 0 ≤ d₂ := le_of_lt hd₂_pos
  have hsupp_le := card_supp_mul_le_of_div_lineSum_bdd X g φ d₁ d₂ S M₁
    hd₁_pos hd₂_nonneg hd hsupp hg_bdd hsum hφ
  have hcs_le := card_add_order_mul_le_of_carry_bdd X g φ M₂ d₁ d₂ S
    hd₁_pos hd₂_nonneg hd hsupp hφ_bdd hsum hφ
  rw [← hd] at hcs_le
  have hcs_div : d₁ * d₂ * S ≤ (X.card : ℤ) * ((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - S) := by
    have h : 0 ≤ S * ((X.card : ℤ) * ((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - S) - d₁ * d₂ * S) := by
      nlinarith
    have h' := nonneg_of_mul_nonneg_right h hS_pos
    linarith
  have hX_nonneg : (0 : ℤ) ≤ (X.card : ℤ) := Nat.cast_nonneg X.card
  have hM₁_nonneg : 0 ≤ M₁ := by
    have hX_pos : 0 < X.card := by
      by_contra! hX0
      have hX_empty : X = ∅ := card_eq_zero.mp (Nat.le_zero.mp hX0)
      have hsum0 : (∑ x : AffinePts l₀, g x) = 0 :=
        sum_eq_zero fun x _ => hsupp x (by simp [hX_empty])
      nlinarith
    obtain ⟨x₀, hx₀⟩ := card_pos.mp hX_pos
    exact le_trans (by norm_num) (le_trans (hg_bdd x₀ hx₀).1 (hg_bdd x₀ hx₀).2)
  have hsum_sub_nonneg : 0 ≤ (∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - S := by
    by_contra! hneg
    have hle0 : (X.card : ℤ) * ((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - S) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hX_nonneg (le_of_lt hneg)
    have hpos_lhs : 0 < d₁ * d₂ * S := mul_pos (mul_pos hd₁_pos hd₂_pos) hS_pos
    linarith
  have hprod_mul :
      0 ≤ ((((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - S) * (S - 1 - d₂ * (d₁ - M₁ - 1)) -
        d₂ ^ 2 * M₁) * (d₁ * S)) := by
    have hm1 := mul_nonneg (mul_nonneg hd₂_nonneg hM₁_nonneg) (sub_nonneg.mpr hcs_div)
    have hm2 := mul_nonneg hsum_sub_nonneg (sub_nonneg.mpr hsupp_le)
    nlinarith
  have hd₁S_pos : 0 < d₁ * S := mul_pos hd₁_pos hS_pos
  have hprod := nonneg_of_mul_nonneg_left hprod_mul hd₁S_pos
  have hprod' :
      d₂ ^ 2 * M₁ ≤ ((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - S) * (S - 1 - d₂ * (d₁ - M₁ - 1)) := by
    linarith
  have hamgm :
      4 * (((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - S) * (S - 1 - d₂ * (d₁ - M₁ - 1))) ≤
        ((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - 1 - d₂ * (d₁ - M₁ - 1)) ^ 2 := by
    have hsq_nonneg :
        0 ≤ (((∑ p : { pt : P // pt ∈ l₀ }, M₂ p) - S) - (S - 1 - d₂ * (d₁ - M₁ - 1))) ^ 2 :=
      sq_nonneg _
    nlinarith
  exact ⟨hprod', by linarith⟩

/-- Generalized `M * B.card < d₁` Strip Lifting & Line-Constancy Theorem: If `B ⊂ Pencil l₀ p₂`
and `M` satisfy `M * B.card < d₁`, and `h : AffinePts l₀ → ℤ` vanishes outside the strip
`proj p₂ x ∈ B`, satisfies `-M ≤ h x ≤ M`, and has `d₁ ∣ lineSum p h l` for all pencils `p ≠ p₂`,
then `lineSum p h l = 0` in `ℤ` for all `p ≠ p₂`, `∑ y, h y = 0`, and
`lineSum p₂ h (proj p₂ x) = n * h x` at every affine point `x`. -/
theorem lineSum_eq_mul_order_of_strip_dvd_gen {l₀ : L}
    (p₂ : { pt : P // pt ∈ l₀ }) (B : Finset (Pencil l₀ p₂.1))
    (M d₁ : ℤ) (hB_lt : M * (B.card : ℤ) < d₁)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ x : AffinePts l₀, proj l₀ p₂.1 p₂.2 x ∉ B → h x = 0)
    (hbdd : ∀ x : AffinePts l₀, -M ≤ h x ∧ h x ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    (∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = 0) ∧
      (∑ y : AffinePts l₀, h y) = 0 ∧
      ∀ x : AffinePts l₀,
        lineSum p₂ h (proj l₀ p₂.1 p₂.2 x) = (ProjectivePlane.order P L : ℤ) * h x := by
  have hline_zero : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1,
      lineSum p h l = 0 := by
    intro p hp l
    have hne : p.1 ≠ p₂.1 := fun heq => hp (Subtype.ext heq)
    have hle_pt : ∀ x : AffinePts l₀,
        (if proj l₀ p.1 p.2 x = l then h x else 0) ≤
          M * (if proj l₀ p.1 p.2 x = l then (if proj l₀ p₂.1 p₂.2 x ∈ B then (1 : ℤ) else 0) else 0) := by
      intro x
      split_ifs with h1 h2
      · linarith [(hbdd x).2]
      · rw [hsupp x h2, mul_zero]
      · simp
    have hge_pt : ∀ x : AffinePts l₀,
        -(M * (if proj l₀ p.1 p.2 x = l then (if proj l₀ p₂.1 p₂.2 x ∈ B then (1 : ℤ) else 0) else 0)) ≤
          if proj l₀ p.1 p.2 x = l then h x else 0 := by
      intro x
      split_ifs with h1 h2
      · linarith [(hbdd x).1]
      · rw [hsupp x h2, mul_zero, neg_zero]
      · simp
    have h_upper : lineSum p h l ≤ M * (B.card : ℤ) := by
      rw [← lineSum_boole_mem_strip p p₂ hne B l]
      unfold lineSum
      rw [mul_sum]
      exact sum_le_sum fun x _ => hle_pt x
    have h_lower : -(M * (B.card : ℤ)) ≤ lineSum p h l := by
      rw [← lineSum_boole_mem_strip p p₂ hne B l]
      unfold lineSum
      rw [mul_sum, ← sum_neg_distrib]
      exact sum_le_sum fun x _ => hge_pt x
    rcases hdvd p hp l with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk, hk0, mul_zero]
  have hsum_zero : (∑ y : AffinePts l₀, h y) = 0 := by
    obtain ⟨p₁, hp₁, hne₁⟩ := exists_ne_on_line l₀ p₂.1
    let q₁ : { pt : P // pt ∈ l₀ } := ⟨p₁, hp₁⟩
    have hq₁ : q₁ ≠ p₂ := fun heq => hne₁ (congrArg Subtype.val heq).symm
    rw [← sum_lineSum q₁ h]
    exact sum_eq_zero fun l _ => hline_zero q₁ hq₁ l
  refine ⟨hline_zero, hsum_zero, fun x => ?_⟩
  have htot := sum_lineSum_proj h x
  rw [← sum_erase_add _ _ (mem_univ p₂), hsum_zero, add_zero] at htot
  have herase_zero :
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          lineSum p h (proj l₀ p.1 p.2 x)) = 0 :=
    sum_eq_zero fun p hp => hline_zero p (mem_erase.mp hp).1 _
  rw [herase_zero, zero_add] at htot
  exact htot

/-- Bounded Subgrid Strip Vanishing Theorem: If `p₁ ≠ p₂` on `l₀`, `A ⊂ Pencil l₀ p₁` has
`A.card < n`, `B ⊂ Pencil l₀ p₂` and `M` satisfy `M * B.card < d₁`, and `h : AffinePts l₀ → ℤ`
vanishes outside `A × B`, satisfies `-M ≤ h x ≤ M`, and has `d₁ ∣ lineSum p h l` for all `p ≠ p₂`,
then `h` is identically zero on `AffinePts l₀`. -/
theorem eq_zero_of_subgrid_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L)
    (M d₁ : ℤ) (hB_lt : M * (B.card : ℤ) < d₁)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ x : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 x ∈ A ∧ proj l₀ p₂.1 p₂.2 x ∈ B) → h x = 0)
    (hbdd : ∀ x : AffinePts l₀, -M ≤ h x ∧ h x ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    ∀ x : AffinePts l₀, h x = 0 := by
  have hsupp_B : ∀ x : AffinePts l₀, proj l₀ p₂.1 p₂.2 x ∉ B → h x = 0 :=
    fun x hxB => hsupp x (fun hAB => hxB hAB.2)
  have hstrip := (lineSum_eq_mul_order_of_strip_dvd_gen p₂ B M d₁ hB_lt h hsupp_B hbdd hdvd).2.2
  obtain ⟨a₀, _, ha₀⟩ : ∃ l ∈ (univ : Finset (Pencil l₀ p₁.1)), l ∉ A := by
    by_contra! hall
    have heq : A = univ := eq_univ_iff_forall.mpr fun l => hall l (mem_univ l)
    rw [heq, card_univ, card_pencil p₁.2] at hA_lt
    exact lt_irrefl _ hA_lt
  have hne_val : p₁.1 ≠ p₂.1 := fun heq => hne (Subtype.ext heq)
  intro x
  let x₀ := (gridEquiv p₁.2 p₂.2 hne_val).symm (a₀, proj l₀ p₂.1 p₂.2 x)
  have hx₀ := (gridEquiv p₁.2 p₂.2 hne_val).apply_symm_apply (a₀, proj l₀ p₂.1 p₂.2 x)
  have hx₀_p₁ : proj l₀ p₁.1 p₁.2 x₀ = a₀ := (Prod.mk.inj hx₀).1
  have hx₀_p₂ : proj l₀ p₂.1 p₂.2 x₀ = proj l₀ p₂.1 p₂.2 x := (Prod.mk.inj hx₀).2
  have hx₀_zero : h x₀ = 0 :=
    hsupp x₀ (fun hAB => ha₀ (hx₀_p₁ ▸ hAB.1))
  have h_eq := hstrip x
  have h_eq₀ := hstrip x₀
  rw [hx₀_p₂, hx₀_zero, mul_zero] at h_eq₀
  have hn_pos : (0 : ℤ) < (ProjectivePlane.order P L : ℤ) :=
    Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (ProjectivePlane.one_lt_order P L))
  nlinarith

/-- Critical Strip Width Zero-Point Propagation Theorem: If `B ⊂ Pencil l₀ p₂` and `M, d₁` satisfy
`M * B.card ≤ d₁`, and `h : AffinePts l₀ → ℤ` vanishes outside `proj p₂ y ∈ B`, satisfies
`-M ≤ h y ≤ M`, and has `d₁ ∣ lineSum p h l` for all `p ≠ p₂`, then at any point `x` in the strip
`proj p₂ x ∈ B` with strict inequality `-M < h x < M` (in particular, where `h x = 0` for `M > 0`),
every pencil `p ≠ p₂` has `lineSum p h (proj p x) = 0`, and `lineSum p₂ h (proj p₂ x) = (∑ y, h y) + n * h x`. -/
theorem lineSum_eq_zero_of_strip_dvd_of_lt {l₀ : L}
    (p₂ : { pt : P // pt ∈ l₀ }) (B : Finset (Pencil l₀ p₂.1))
    (M d₁ : ℤ) (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, proj l₀ p₂.1 p₂.2 y ∉ B → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l)
    (x : AffinePts l₀) (hxB : proj l₀ p₂.1 p₂.2 x ∈ B) (hx_lt : -M < h x ∧ h x < M) :
    (∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → lineSum p h (proj l₀ p.1 p.2 x) = 0) ∧
      lineSum p₂ h (proj l₀ p₂.1 p₂.2 x) =
        (∑ y : AffinePts l₀, h y) + (ProjectivePlane.order P L : ℤ) * h x := by
  have hline_zero : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ →
      lineSum p h (proj l₀ p.1 p.2 x) = 0 := by
    intro p hp
    let l := proj l₀ p.1 p.2 x
    have hne : p.1 ≠ p₂.1 := fun heq => hp (Subtype.ext heq)
    have hle_pt : ∀ y ∈ (univ : Finset (AffinePts l₀)).erase x,
        (if proj l₀ p.1 p.2 y = l then h y else 0) ≤
          M * (if proj l₀ p.1 p.2 y = l then (if proj l₀ p₂.1 p₂.2 y ∈ B then (1 : ℤ) else 0) else 0) := by
      intro y _
      split_ifs with h1 h2
      · linarith [(hbdd y).2]
      · rw [hsupp y h2, mul_zero]
      · simp
    have hge_pt : ∀ y ∈ (univ : Finset (AffinePts l₀)).erase x,
        -(M * (if proj l₀ p.1 p.2 y = l then (if proj l₀ p₂.1 p₂.2 y ∈ B then (1 : ℤ) else 0) else 0)) ≤
          if proj l₀ p.1 p.2 y = l then h y else 0 := by
      intro y _
      split_ifs with h1 h2
      · linarith [(hbdd y).1]
      · rw [hsupp y h2, mul_zero, neg_zero]
      · simp
    have h_strip := lineSum_boole_mem_strip (R := ℤ) p p₂ hne B l
    unfold lineSum at h_strip ⊢
    rw [← sum_erase_add univ _ (mem_univ x)] at h_strip ⊢
    have hxl : proj l₀ p.1 p.2 x = l := rfl
    simp only [hxl, ↓reduceIte, hxB] at h_strip ⊢
    have h_er_up := sum_le_sum hle_pt
    rw [← mul_sum] at h_er_up
    have h_er_lo := sum_le_sum hge_pt
    rw [sum_neg_distrib, ← mul_sum] at h_er_lo
    rcases hdvd p hp l with ⟨k, hk⟩
    unfold lineSum at hk
    rw [← sum_erase_add univ _ (mem_univ x)] at hk
    simp only [hxl, ↓reduceIte] at hk
    have hd₁_pos : 0 < d₁ := by
      have hB_pos : (1 : ℤ) ≤ (B.card : ℤ) := Nat.one_le_cast.mpr (card_pos.mpr ⟨_, hxB⟩)
      nlinarith
    have hk0 : k = 0 := by nlinarith
    rw [hk, hk0, mul_zero]
  refine ⟨hline_zero, ?_⟩
  have htot := sum_lineSum_proj h x
  rw [← sum_erase_add _ _ (mem_univ p₂)] at htot
  have herase_zero :
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          lineSum p h (proj l₀ p.1 p.2 x)) = 0 :=
    sum_eq_zero fun p hp => hline_zero p (mem_erase.mp hp).1
  rw [herase_zero, zero_add] at htot
  linarith

/-- Critical Subgrid Strip Line-Sum Vanishing Theorem: If `p₁ ≠ p₂` on `l₀`, `A ⊂ Pencil l₀ p₁` has
`A.card < n`, `B ⊂ Pencil l₀ p₂` has `1 < B.card` and `M * (B.card - 1) < d₁` (`0 ≤ M`), and
`h : AffinePts l₀ → ℤ` vanishes outside `A × B`, satisfies `-M ≤ h y ≤ M`, and has
`d₁ ∣ lineSum p h l` for all `p ≠ p₂`, then `∑ y, h y = 0` and `lineSum p₂ h l₂ = 0` for all `l₂`. -/
theorem lineSum_eq_zero_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ : ℤ) (hB_le : M * ((B.card : ℤ) - 1) < d₁)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    (∑ y : AffinePts l₀, h y) = 0 ∧ ∀ l₂ : Pencil l₀ p₂.1, lineSum p₂ h l₂ = 0 := by
  have hsupp_B : ∀ y : AffinePts l₀, proj l₀ p₂.1 p₂.2 y ∉ B → h y = 0 :=
    fun y hyB => hsupp y (fun hAB => hyB hAB.2)
  obtain ⟨a₀, _, ha₀⟩ : ∃ l ∈ (univ : Finset (Pencil l₀ p₁.1)), l ∉ A := by
    by_contra! hall
    have heq : A = univ := eq_univ_iff_forall.mpr fun l => hall l (mem_univ l)
    rw [heq, card_univ, card_pencil p₁.2] at hA_lt
    exact lt_irrefl _ hA_lt
  have hne_val : p₁.1 ≠ p₂.1 := fun heq => hne (Subtype.ext heq)
  have hl₂_in_B : ∀ l₂ ∈ B, lineSum p₂ h l₂ = ∑ y : AffinePts l₀, h y := by
    intro l₂ hl₂
    let x₀ := (gridEquiv p₁.2 p₂.2 hne_val).symm (a₀, l₂)
    have hx₀ := (gridEquiv p₁.2 p₂.2 hne_val).apply_symm_apply (a₀, l₂)
    have hx₀_p₁ : proj l₀ p₁.1 p₁.2 x₀ = a₀ := (Prod.mk.inj hx₀).1
    have hx₀_p₂ : proj l₀ p₂.1 p₂.2 x₀ = l₂ := (Prod.mk.inj hx₀).2
    have hx₀_zero : h x₀ = 0 := hsupp x₀ (fun hAB => ha₀ (hx₀_p₁ ▸ hAB.1))
    have hx₀_B : proj l₀ p₂.1 p₂.2 x₀ ∈ B := hx₀_p₂ ▸ hl₂
    have hM_nonneg : 0 ≤ M := by linarith [(hbdd x₀).1, (hbdd x₀).2]
    have hline_zero : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ →
        lineSum p h (proj l₀ p.1 p.2 x₀) = 0 := by
      intro p hp
      let l := proj l₀ p.1 p.2 x₀
      have hne_p : p.1 ≠ p₂.1 := fun heq => hp (Subtype.ext heq)
      have hle_pt : ∀ y ∈ (univ : Finset (AffinePts l₀)).erase x₀,
          (if proj l₀ p.1 p.2 y = l then h y else 0) ≤
            M * (if proj l₀ p.1 p.2 y = l then (if proj l₀ p₂.1 p₂.2 y ∈ B then (1 : ℤ) else 0) else 0) := by
        intro y _
        split_ifs with h1 h2
        · linarith [(hbdd y).2]
        · rw [hsupp_B y h2, mul_zero]
        · simp
      have hge_pt : ∀ y ∈ (univ : Finset (AffinePts l₀)).erase x₀,
          -(M * (if proj l₀ p.1 p.2 y = l then (if proj l₀ p₂.1 p₂.2 y ∈ B then (1 : ℤ) else 0) else 0)) ≤
            if proj l₀ p.1 p.2 y = l then h y else 0 := by
        intro y _
        split_ifs with h1 h2
        · linarith [(hbdd y).1]
        · rw [hsupp_B y h2, mul_zero, neg_zero]
        · simp
      have h_strip := lineSum_boole_mem_strip (R := ℤ) p p₂ hne_p B l
      unfold lineSum at h_strip ⊢
      rw [← sum_erase_add univ _ (mem_univ x₀)] at h_strip ⊢
      have hxl : proj l₀ p.1 p.2 x₀ = l := rfl
      simp only [hxl, ↓reduceIte, hx₀_B, hx₀_zero, add_zero] at h_strip ⊢
      have h_er_up := sum_le_sum hle_pt
      rw [← mul_sum] at h_er_up
      have h_er_lo := sum_le_sum hge_pt
      rw [sum_neg_distrib, ← mul_sum] at h_er_lo
      rcases hdvd p hp l with ⟨k, hk⟩
      unfold lineSum at hk
      rw [← sum_erase_add univ _ (mem_univ x₀)] at hk
      simp only [hxl, ↓reduceIte, hx₀_zero, add_zero] at hk
      have hd₁_pos : 0 < d₁ := by
        have hB_gt' : (1 : ℤ) < (B.card : ℤ) := Nat.one_lt_cast.mpr hB_gt
        nlinarith
      have hk0 : k = 0 := by nlinarith
      rw [hk, hk0, mul_zero]
    have htot := sum_lineSum_proj h x₀
    rw [← sum_erase_add _ _ (mem_univ p₂)] at htot
    have herase_zero :
        (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
            lineSum p h (proj l₀ p.1 p.2 x₀)) = 0 :=
      sum_eq_zero fun p hp => hline_zero p (mem_erase.mp hp).1
    rw [herase_zero, zero_add, hx₀_p₂, hx₀_zero, mul_zero, zero_add] at htot
    exact htot
  have hl₂_not_B : ∀ l₂ : Pencil l₀ p₂.1, l₂ ∉ B → lineSum p₂ h l₂ = 0 := by
    intro l₂ hl₂
    unfold lineSum
    refine sum_eq_zero fun y _ => ?_
    split_ifs with hy
    · exact hsupp_B y (hy ▸ hl₂)
    · rfl
  have hsum_eq : (∑ y : AffinePts l₀, h y) = (B.card : ℤ) * (∑ y : AffinePts l₀, h y) := by
    have h_split : (∑ y : AffinePts l₀, h y) =
        (∑ l₂ ∈ filter (· ∈ B) univ, lineSum p₂ h l₂) +
          (∑ l₂ ∈ filter (fun l₂ => ¬l₂ ∈ B) univ, lineSum p₂ h l₂) := by
      rw [← sum_lineSum p₂ h, ← sum_filter_add_sum_filter_not univ (· ∈ B)]
    have h1 : (∑ l₂ ∈ filter (· ∈ B) univ, lineSum p₂ h l₂) =
        (B.card : ℤ) * (∑ y : AffinePts l₀, h y) := by
      rw [filter_mem_eq_inter, univ_inter, sum_congr rfl hl₂_in_B, sum_const, nsmul_eq_mul]
    have h2 : (∑ l₂ ∈ filter (fun l₂ => ¬l₂ ∈ B) univ, lineSum p₂ h l₂) = 0 :=
      sum_eq_zero fun l₂ hl₂ => hl₂_not_B l₂ (mem_filter.mp hl₂).2
    rw [h1, h2, add_zero] at h_split
    exact h_split
  have hB_gt' : (1 : ℤ) < (B.card : ℤ) := Nat.one_lt_cast.mpr hB_gt
  have hsum_zero : (∑ y : AffinePts l₀, h y) = 0 := by nlinarith
  refine ⟨hsum_zero, fun l₂ => ?_⟩
  by_cases hl₂ : l₂ ∈ B
  · rw [hl₂_in_B l₂ hl₂, hsum_zero]
  · exact hl₂_not_B l₂ hl₂

/-- Nonnegative Subgrid Critical Strip Vanishing Theorem: If `p₁ ≠ p₂` on `l₀`, `A ⊂ Pencil l₀ p₁`
has `A.card < n`, `B ⊂ Pencil l₀ p₂` has `1 < B.card` and `M * (B.card - 1) < d₁`, and a nonnegative
function `0 ≤ g y ≤ M` vanishes outside `A × B` and has `d₁ ∣ lineSum p g l` for all `p ≠ p₂`,
then `g` is identically zero on `AffinePts l₀`. -/
theorem eq_zero_of_nonneg_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ : ℤ) (hB_le : M * ((B.card : ℤ) - 1) < d₁)
    (g : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → g y = 0)
    (hbdd : ∀ y : AffinePts l₀, 0 ≤ g y ∧ g y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p g l) :
    ∀ x : AffinePts l₀, g x = 0 := by
  have hbdd_symm : ∀ y : AffinePts l₀, -M ≤ g y ∧ g y ≤ M :=
    fun y => ⟨by linarith [(hbdd y).1, (hbdd y).2], (hbdd y).2⟩
  have hsum_zero := (lineSum_eq_zero_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hB_le g hsupp hbdd_symm hdvd).1
  intro x
  exact (sum_eq_zero_iff_of_nonneg fun y _ => (hbdd y).1).mp hsum_zero x (mem_univ x)

/-- Critical Subgrid 3-Value Quantization Theorem: Under the hypotheses of
`lineSum_eq_zero_of_subgrid_critical_strip_dvd` with `M * B.card ≤ d₁` (`A.card < n`, `1 < B.card`,
`0 < M`, `-M ≤ h y ≤ M`), no intermediate value `-M < h x < M` with `h x ≠ 0` can occur anywhere:
every affine point `x` satisfies `h x = 0 ∨ h x = M ∨ h x = -M`. -/
theorem eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ : ℤ) (hM_pos : 0 < M) (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l)
    (x : AffinePts l₀) :
    h x = 0 ∨ h x = M ∨ h x = -M := by
  have hsupp_B : ∀ y : AffinePts l₀, proj l₀ p₂.1 p₂.2 y ∉ B → h y = 0 :=
    fun y hyB => hsupp y (fun hAB => hyB hAB.2)
  have hB_lt : M * ((B.card : ℤ) - 1) < d₁ := by linarith
  by_cases hxB : proj l₀ p₂.1 p₂.2 x ∈ B
  · rcases eq_or_lt_of_le (hbdd x).1 with h_eq_neg | h_gt_neg
    · exact Or.inr (Or.inr h_eq_neg.symm)
    · rcases lt_or_eq_of_le (hbdd x).2 with h_lt_pos | h_eq_pos
      · left
        have hcrit := lineSum_eq_zero_of_subgrid_critical_strip_dvd
          hne A B hA_lt hB_gt M d₁ hB_lt h hsupp hbdd hdvd
        have hpt := (lineSum_eq_zero_of_strip_dvd_of_lt
          p₂ B M d₁ hB_le h hsupp_B hbdd hdvd x hxB ⟨h_gt_neg, h_lt_pos⟩).2
        rw [hcrit.1, hcrit.2 (proj l₀ p₂.1 p₂.2 x), zero_add] at hpt
        have hn_pos : (0 : ℤ) < (ProjectivePlane.order P L : ℤ) :=
          Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (ProjectivePlane.one_lt_order P L))
        nlinarith
      · exact Or.inr (Or.inl h_eq_pos)
  · exact Or.inl (hsupp_B x hxB)

/-- Critical Subgrid Divided Line-Sum Reconstruction & Parseval Theorem: If `p₁ ≠ p₂` on `l₀`,
`A ⊂ Pencil l₀ p₁` has `A.card < n`, `B ⊂ Pencil l₀ p₂` has `1 < B.card` and `M * (B.card - 1) < d₁`,
and `h : AffinePts l₀ → ℤ` vanishes outside `A × B`, satisfies `-M ≤ h y ≤ M`, and has
`lineSum p h l = d₁ * φ p l` for all `p ≠ p₂` (`d₁ * d₂ = n`, `d₁ ≠ 0`), then:
1. `∀ x, (∑ p ∈ univ.erase p₂, φ p (proj p x)) = d₂ * h x`, and
2. `d₁ * (∑ p ∈ univ.erase p₂, ∑ l, (φ p l)^2) = d₂ * ∑ x, (h x)^2`. -/
theorem sum_sq_div_lineSum_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hd₁_ne : d₁ ≠ 0)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * ((B.card : ℤ) - 1) < d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l) :
    (∀ x : AffinePts l₀,
        (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, φ p (proj l₀ p.1 p.2 x)) = d₂ * h x) ∧
      d₁ * (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2) =
        d₂ * ∑ x : AffinePts l₀, (h x) ^ 2 := by
  have hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l :=
    fun p hp l => ⟨φ p l, hφ p hp l⟩
  have hcrit := lineSum_eq_zero_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hB_le h hsupp hbdd hdvd
  let φ' : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ :=
    fun p l => if p = p₂ then 0 else φ p l
  have hφ' : ∀ (p : { pt : P // pt ∈ l₀ }) (l : Pencil l₀ p.1), lineSum p h l = d₁ * φ' p l := by
    intro p l
    dsimp only [φ']
    split_ifs with hp
    · subst hp
      rw [hcrit.2 l, mul_zero]
    · exact hφ p hp l
  have hsum' : (∑ y : AffinePts l₀, h y) = d₁ * 0 := by rw [hcrit.1, mul_zero]
  have hproj : ∀ x : AffinePts l₀,
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, φ p (proj l₀ p.1 p.2 x)) = d₂ * h x := by
    intro x
    have hdiv := sum_div_lineSum_proj h φ' d₁ d₂ 0 hd₁_ne hd hsum' hφ' x
    rw [← sum_erase_add univ _ (mem_univ p₂)] at hdiv
    have her : (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, φ' p (proj l₀ p.1 p.2 x)) =
        ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, φ p (proj l₀ p.1 p.2 x) :=
      sum_congr rfl fun p hp => if_neg (mem_erase.mp hp).1
    have hp₂ : φ' p₂ (proj l₀ p₂.1 p₂.2 x) = 0 := if_pos rfl
    rw [her, hp₂, add_zero, add_zero] at hdiv
    exact hdiv
  refine ⟨hproj, ?_⟩
  have hparseval := sum_mul_div_lineSum_same h h φ' φ' d₁ d₂ 0 0 hd₁_ne hd hsum' hsum' hφ' hφ'
  rw [← sum_erase_add univ _ (mem_univ p₂)] at hparseval
  have her_sq : (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, φ' p l * φ' p l) =
      ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2 := by
    refine sum_congr rfl fun p hp => sum_congr rfl fun l _ => ?_
    dsimp only [φ']
    rw [if_neg (mem_erase.mp hp).1, sq]
  have hp₂_sq : (∑ l : Pencil l₀ p₂.1, φ' p₂ l * φ' p₂ l) = 0 := by
    refine sum_eq_zero fun l _ => ?_
    dsimp only [φ']
    rw [if_pos rfl, mul_zero]
  have h_rhs_sq : (∑ x : AffinePts l₀, h x * h x) = ∑ x : AffinePts l₀, (h x) ^ 2 :=
    sum_congr rfl fun x _ => (sq (h x)).symm
  rw [her_sq, hp₂_sq, add_zero, h_rhs_sq] at hparseval
  linarith

/-- Critical Strip Positive Carry Saturation Lemma: If `p ≠ p₂`, `M * B.card ≤ d₁` (`0 < M`),
`h` vanishes outside `proj p₂ z ∈ B` with `h z ≤ M`, and `lineSum p h (proj p y) = d₁ * φ p (proj p y)`
with `1 ≤ φ p (proj p y)` at a point `y` in the strip `proj p₂ y ∈ B`, then
`φ p (proj p y) = 1` and `h y = M`. -/
lemma eq_one_and_eq_of_div_lineSum_pos {l₀ : L}
    {p p₂ : { pt : P // pt ∈ l₀ }} (hp : p ≠ p₂)
    (B : Finset (Pencil l₀ p₂.1))
    (M d₁ : ℤ) (hM_pos : 0 < M) (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ q : { pt : P // pt ∈ l₀ }, Pencil l₀ q.1 → ℤ)
    (hsupp_B : ∀ z : AffinePts l₀, proj l₀ p₂.1 p₂.2 z ∉ B → h z = 0)
    (hbdd_up : ∀ z : AffinePts l₀, h z ≤ M)
    (y : AffinePts l₀)
    (hφ : lineSum p h (proj l₀ p.1 p.2 y) = d₁ * φ p (proj l₀ p.1 p.2 y))
    (hyB : proj l₀ p₂.1 p₂.2 y ∈ B)
    (hφ_pos : 1 ≤ φ p (proj l₀ p.1 p.2 y)) :
    φ p (proj l₀ p.1 p.2 y) = 1 ∧ h y = M := by
  let l := proj l₀ p.1 p.2 y
  have hne : p.1 ≠ p₂.1 := fun heq => hp (Subtype.ext heq)
  have hle_pt : ∀ z ∈ (univ : Finset (AffinePts l₀)).erase y,
      (if proj l₀ p.1 p.2 z = l then h z else 0) ≤
        M * (if proj l₀ p.1 p.2 z = l then (if proj l₀ p₂.1 p₂.2 z ∈ B then (1 : ℤ) else 0) else 0) := by
    intro z _
    split_ifs with h1 h2
    · linarith [hbdd_up z]
    · rw [hsupp_B z h2, mul_zero]
    · simp
  have h_strip := lineSum_boole_mem_strip (R := ℤ) p p₂ hne B l
  unfold lineSum at h_strip hφ
  rw [← sum_erase_add univ _ (mem_univ y)] at h_strip hφ
  have hyl : proj l₀ p.1 p.2 y = l := rfl
  simp only [hyl, ↓reduceIte, hyB] at h_strip hφ
  have h_er_up := sum_le_sum hle_pt
  rw [← mul_sum] at h_er_up
  have hd₁_pos : 0 < d₁ := by
    have hB_pos : (1 : ℤ) ≤ (B.card : ℤ) := Nat.one_le_cast.mpr (card_pos.mpr ⟨_, hyB⟩)
    nlinarith
  have hy_le : h y ≤ M := hbdd_up y
  constructor <;> nlinarith

/-- Critical Subgrid Transversal Degree Bound: Under the hypotheses of
`sum_sq_div_lineSum_of_subgrid_critical_strip_dvd` with `M * B.card ≤ d₁` (`0 < M`, `0 < d₁`),
every affine point `x₀` satisfies `2 * d₂ * h x₀ ≤ A.card`. -/
theorem two_mul_le_card_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    (x₀ : AffinePts l₀) :
    2 * d₂ * h x₀ ≤ (A.card : ℤ) := by
  have hsupp_B : ∀ y : AffinePts l₀, proj l₀ p₂.1 p₂.2 y ∉ B → h y = 0 :=
    fun y hyB => hsupp y (fun hAB => hyB hAB.2)
  have hB_lt : M * ((B.card : ℤ) - 1) < d₁ := by linarith
  have hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l :=
    fun p hp l => ⟨φ p l, hφ p hp l⟩
  have hcrit := lineSum_eq_zero_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hB_lt h hsupp hbdd hdvd
  have hproj := (sum_sq_div_lineSum_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ (ne_of_gt hd₁_pos) hd hB_lt h φ hsupp hbdd hφ).1 x₀
  obtain ⟨l₂, hl₂B, hl₂_ne⟩ : ∃ l₂ ∈ B, l₂ ≠ proj l₀ p₂.1 p₂.2 x₀ := by
    by_contra! hall
    have hsub : B ⊆ {proj l₀ p₂.1 p₂.2 x₀} := fun l hl => mem_singleton.mpr (hall l hl)
    have hle := card_le_card hsub
    rw [card_singleton] at hle
    omega
  let I : { pt : P // pt ∈ l₀ } → AffinePts l₀ → ℤ := fun p y =>
    (if proj l₀ p.1 p.2 y = proj l₀ p.1 p.2 x₀ then 1 else 0) *
      (if proj l₀ p₂.1 p₂.2 y = l₂ then 1 else 0)
  have hI_nonneg : ∀ (p : { pt : P // pt ∈ l₀ }) (y : AffinePts l₀), 0 ≤ I p y := by
    intro p y
    dsimp only [I]
    split_ifs <;> norm_num
  have h_pt : ∀ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∀ y : AffinePts l₀,
      I p y * (2 * M * φ p (proj l₀ p.1 p.2 x₀)) ≤
        I p y * ((h y + M) * (if proj l₀ p₁.1 p₁.2 y ∈ A then 1 else 0)) := by
    intro p hp y
    dsimp only [I]
    by_cases h1 : proj l₀ p.1 p.2 y = proj l₀ p.1 p.2 x₀
    · by_cases h2 : proj l₀ p₂.1 p₂.2 y = l₂
      · simp only [h1, h2, ↓reduceIte, mul_one, one_mul]
        rcases le_or_gt (φ p (proj l₀ p.1 p.2 x₀)) 0 with hφ_le | hφ_gt
        · have h_lhs : 2 * M * φ p (proj l₀ p.1 p.2 x₀) ≤ 0 := by nlinarith
          have h_rhs : 0 ≤ (h y + M) * (if proj l₀ p₁.1 p₁.2 y ∈ A then (1 : ℤ) else 0) := by
            refine mul_nonneg (by linarith [(hbdd y).1]) ?_
            split_ifs <;> norm_num
          linarith
        · have hφ_ge : 1 ≤ φ p (proj l₀ p.1 p.2 y) := by rw [h1]; omega
          have hyB : proj l₀ p₂.1 p₂.2 y ∈ B := h2 ▸ hl₂B
          have hsat := eq_one_and_eq_of_div_lineSum_pos (mem_erase.mp hp).1 B M d₁ hM_pos hB_le
            h φ hsupp_B (fun z => (hbdd z).2) y (hφ p (mem_erase.mp hp).1 (proj l₀ p.1 p.2 y)) hyB hφ_ge
          rw [h1] at hsat
          have hyA : proj l₀ p₁.1 p₁.2 y ∈ A := by
            by_contra hyA
            have hz := hsupp y (fun hAB => hyA hAB.1)
            linarith [hsat.2]
          rw [hsat.1, hsat.2, if_pos hyA]
          ring_nf
          rfl
      · simp [h2]
    · simp [h1]
  have hsum_I_y : ∀ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
      (∑ y : AffinePts l₀, I p y) = 1 := by
    intro p hp
    have hne_p : p.1 ≠ p₂.1 := fun heq => (mem_erase.mp hp).1 (Subtype.ext heq)
    have hm := sum_mul_proj p.2 p₂.2 hne_p
      (fun l => if l = proj l₀ p.1 p.2 x₀ then (1 : ℤ) else 0)
      (fun l => if l = l₂ then (1 : ℤ) else 0)
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, mul_one] at hm
    exact hm
  have hsum_I_p : ∀ y : AffinePts l₀,
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, I p y) =
        if proj l₀ p₂.1 p₂.2 y = l₂ then 1 else 0 := by
    intro y
    dsimp only [I]
    rw [← sum_mul]
    by_cases hy : proj l₀ p₂.1 p₂.2 y = l₂
    · rw [if_pos hy, mul_one]
      have hyx : y ≠ x₀ := fun heq => hl₂_ne (heq ▸ hy).symm
      have hb := sum_boole_proj_eq_proj (R := ℤ) y x₀
      rw [← sum_erase_add univ _ (mem_univ p₂), if_neg (hy.trans_ne hl₂_ne),
        add_zero, if_neg hyx, zero_add] at hb
      exact hb
    · rw [if_neg hy, mul_zero]
  have h_lhs_eq :
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          ∑ y : AffinePts l₀, I p y * (2 * M * φ p (proj l₀ p.1 p.2 x₀))) =
        2 * M * (d₂ * h x₀) := by
    calc
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          ∑ y : AffinePts l₀, I p y * (2 * M * φ p (proj l₀ p.1 p.2 x₀))) =
        ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          (∑ y : AffinePts l₀, I p y) * (2 * M * φ p (proj l₀ p.1 p.2 x₀)) :=
        sum_congr rfl fun p _ => (sum_mul _ _ _).symm
      _ = ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          2 * M * φ p (proj l₀ p.1 p.2 x₀) := by
        refine sum_congr rfl fun p hp => ?_
        rw [hsum_I_y p hp, one_mul]
      _ = 2 * M * ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, φ p (proj l₀ p.1 p.2 x₀) := by
        rw [mul_sum]
      _ = 2 * M * (d₂ * h x₀) := by rw [hproj]
  have h_rhs_eq :
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          ∑ y : AffinePts l₀, I p y * ((h y + M) * (if proj l₀ p₁.1 p₁.2 y ∈ A then 1 else 0))) =
        M * (A.card : ℤ) := by
    rw [sum_comm]
    calc
      (∑ y : AffinePts l₀,
          ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
            I p y * ((h y + M) * (if proj l₀ p₁.1 p₁.2 y ∈ A then 1 else 0))) =
        ∑ y : AffinePts l₀,
          (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, I p y) *
            ((h y + M) * (if proj l₀ p₁.1 p₁.2 y ∈ A then 1 else 0)) :=
        sum_congr rfl fun y _ => (sum_mul _ _ _).symm
      _ = (∑ y : AffinePts l₀, if proj l₀ p₂.1 p₂.2 y = l₂ then h y else 0) +
          M * (∑ y : AffinePts l₀,
            if proj l₀ p₂.1 p₂.2 y = l₂ then (if proj l₀ p₁.1 p₁.2 y ∈ A then (1 : ℤ) else 0) else 0) := by
        simp_rw [hsum_I_p]
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy2 : proj l₀ p₂.1 p₂.2 y = l₂
        · by_cases hy1 : proj l₀ p₁.1 p₁.2 y ∈ A
          · simp [hy2, hy1]
          · have hz : h y = 0 := hsupp y (fun hAB => hy1 hAB.1)
            simp [hy2, hy1, hz]
        · simp [hy2]
      _ = lineSum p₂ h l₂ +
          M * lineSum p₂ (fun y => if proj l₀ p₁.1 p₁.2 y ∈ A then (1 : ℤ) else 0) l₂ := rfl
      _ = M * (A.card : ℤ) := by
        have hne21 : p₂.1 ≠ p₁.1 := fun heq => hne (Subtype.ext heq.symm)
        rw [hcrit.2 l₂, lineSum_boole_mem_strip p₂ p₁ hne21 A l₂, zero_add]
  have h_tot_le :
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          ∑ y : AffinePts l₀, I p y * (2 * M * φ p (proj l₀ p.1 p.2 x₀))) ≤
        ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          ∑ y : AffinePts l₀, I p y * ((h y + M) * (if proj l₀ p₁.1 p₁.2 y ∈ A then 1 else 0)) :=
    sum_le_sum fun p hp => sum_le_sum fun y _ => h_pt p hp y
  rw [h_lhs_eq, h_rhs_eq] at h_tot_le
  nlinarith

/-- Critical Subgrid `A.card < 2 * d₂` Vanishing Theorem: If `p₁ ≠ p₂` on `l₀`, `A ⊂ Pencil l₀ p₁`
has `A.card < 2 * d₂` (and `A.card < n`), `B ⊂ Pencil l₀ p₂` has `1 < B.card` and `M * B.card ≤ d₁`
(`0 < M`, `0 < d₁`, `d₁ * d₂ = n`), and `h : AffinePts l₀ → ℤ` vanishes outside `A × B`, satisfies
`-M ≤ h y ≤ M`, and has `d₁ ∣ lineSum p h l` for all `p ≠ p₂`, then `h` is identically zero. -/
theorem eq_zero_of_subgrid_critical_strip_dvd_of_card_lt {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (hA_lt_two : (A.card : ℤ) < 2 * d₂ * M)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    ∀ x : AffinePts l₀, h x = 0 := by
  classical
  let φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ :=
    fun p l => if hp : p ≠ p₂ then Classical.choose (hdvd p hp l) else 0
  have hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l := by
    intro p hp l
    dsimp only [φ]
    rw [dif_pos hp]
    exact Classical.choose_spec (hdvd p hp l)
  have hφ_neg : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1,
      lineSum p (fun y => -h y) l = d₁ * (-φ p l) := by
    intro p hp l
    have h1 : lineSum p (fun y => -h y) l = -lineSum p h l := by
      unfold lineSum
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [h1, hφ p hp l]
    ring
  have hsupp_neg : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → (-h y) = 0 := by
    intro y hy
    rw [hsupp y hy, neg_zero]
  have hbdd_neg : ∀ y : AffinePts l₀, -M ≤ -h y ∧ -h y ≤ M :=
    fun y => ⟨by linarith [(hbdd y).2], by linarith [(hbdd y).1]⟩
  intro x
  have hquant := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd x
  have h_up := two_mul_le_card_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le h φ hsupp hbdd hφ x
  have h_lo := two_mul_le_card_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le (fun y => -h y) (fun p l => -φ p l)
    hsupp_neg hbdd_neg hφ_neg x
  rcases hquant with h0 | hM | hnegM
  · exact h0
  · rw [hM] at h_up
    linarith
  · rw [hnegM, neg_neg] at h_lo
    linarith

/-- Dual-Pencil Critical Subgrid Vanishing Theorem: If `p₁ ≠ p₂` on `l₀`, `A ⊂ Pencil l₀ p₁` has
`A.card < n` and `M * A.card < d₁`, `B ⊂ Pencil l₀ p₂` has `1 < B.card < n` and
`M * (B.card - 1) < d₁`, and `h : AffinePts l₀ → ℤ` vanishes outside `A × B`, satisfies
`-M ≤ h y ≤ M`, and has `d₁ ∣ lineSum p h l` for all `p ≠ p₂`, then `h` is identically zero. -/
theorem eq_zero_of_subgrid_critical_strip_dvd_of_mul_card_lt {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L)
    (hB_gt : 1 < B.card) (hB_lt_n : B.card < ProjectivePlane.order P L)
    (M d₁ : ℤ) (hA_mul_lt : M * (A.card : ℤ) < d₁) (hB_le : M * ((B.card : ℤ) - 1) < d₁)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    ∀ x : AffinePts l₀, h x = 0 := by
  have hcrit := lineSum_eq_zero_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hB_le h hsupp hbdd hdvd
  have hdvd_all : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₁ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l := by
    intro p _ l
    by_cases hp₂ : p = p₂
    · subst hp₂
      rw [hcrit.2 l]
      exact dvd_zero d₁
    · exact hdvd p hp₂ l
  have hsupp_swap : ∀ y : AffinePts l₀, ¬(proj l₀ p₂.1 p₂.2 y ∈ B ∧ proj l₀ p₁.1 p₁.2 y ∈ A) → h y = 0 :=
    fun y hy => hsupp y (fun hAB => hy ⟨hAB.2, hAB.1⟩)
  exact eq_zero_of_subgrid_strip_dvd hne.symm B A hB_lt_n M d₁ hA_mul_lt h hsupp_swap hbdd hdvd_all

/-- Symmetric Critical Subgrid Line-Sum Vanishing Theorem: If `p₁ ≠ p₂` on `l₀`,
`1 < A.card < n`, `1 < B.card < n`, `M * (A.card - 1) < d₁`, and `M * (B.card - 1) < d₁`,
and `h : AffinePts l₀ → ℤ` vanishes outside `A × B`, satisfies `-M ≤ h y ≤ M`, and has
`d₁ ∣ lineSum p h l` for all `p ≠ p₂`, then `∑ y, h y = 0`, `lineSum p₁ h l₁ = 0` for all `l₁`,
and `lineSum p₂ h l₂ = 0` for all `l₂`. -/
theorem lineSum_eq_zero_both_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_gt : 1 < A.card) (hA_lt : A.card < ProjectivePlane.order P L)
    (hB_gt : 1 < B.card) (hB_lt : B.card < ProjectivePlane.order P L)
    (M d₁ : ℤ) (hA_le : M * ((A.card : ℤ) - 1) < d₁) (hB_le : M * ((B.card : ℤ) - 1) < d₁)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    (∑ y : AffinePts l₀, h y) = 0 ∧
      (∀ l₁ : Pencil l₀ p₁.1, lineSum p₁ h l₁ = 0) ∧
      (∀ l₂ : Pencil l₀ p₂.1, lineSum p₂ h l₂ = 0) := by
  have hcrit₂ := lineSum_eq_zero_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hB_le h hsupp hbdd hdvd
  have hdvd_all : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₁ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l := by
    intro p _ l
    by_cases hp₂ : p = p₂
    · subst hp₂
      rw [hcrit₂.2 l]
      exact dvd_zero d₁
    · exact hdvd p hp₂ l
  have hsupp_swap : ∀ y : AffinePts l₀, ¬(proj l₀ p₂.1 p₂.2 y ∈ B ∧ proj l₀ p₁.1 p₁.2 y ∈ A) → h y = 0 :=
    fun y hy => hsupp y (fun hAB => hy ⟨hAB.2, hAB.1⟩)
  have hcrit₁ := lineSum_eq_zero_of_subgrid_critical_strip_dvd
    hne.symm B A hB_lt hA_gt M d₁ hA_le h hsupp_swap hbdd hdvd_all
  exact ⟨hcrit₂.1, hcrit₁.2, hcrit₂.2⟩

/-- Line-by-Line `L²` Energy Lower Bound on Critical Subgrids: Under the hypotheses of
`two_mul_le_card_of_subgrid_critical_strip_dvd`, for any affine point `x₀` and any line `l₂ ∈ B`
with `l₂ ≠ proj p₂ x₀`, `2 * d₂ * M^2 * h x₀ ≤ lineSum p₂ (fun y => (h y)^2) l₂`. -/
theorem two_mul_le_lineSum_sq_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    (x₀ : AffinePts l₀) (l₂ : Pencil l₀ p₂.1) (hl₂B : l₂ ∈ B) (hl₂_ne : l₂ ≠ proj l₀ p₂.1 p₂.2 x₀) :
    2 * d₂ * M ^ 2 * h x₀ ≤ lineSum p₂ (fun y => (h y) ^ 2) l₂ := by
  have hsupp_B : ∀ y : AffinePts l₀, proj l₀ p₂.1 p₂.2 y ∉ B → h y = 0 :=
    fun y hyB => hsupp y (fun hAB => hyB hAB.2)
  have hB_lt : M * ((B.card : ℤ) - 1) < d₁ := by linarith
  have hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l :=
    fun p hp l => ⟨φ p l, hφ p hp l⟩
  have hcrit := lineSum_eq_zero_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hB_lt h hsupp hbdd hdvd
  have hproj := (sum_sq_div_lineSum_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ (ne_of_gt hd₁_pos) hd hB_lt h φ hsupp hbdd hφ).1 x₀
  let I : { pt : P // pt ∈ l₀ } → AffinePts l₀ → ℤ := fun p y =>
    (if proj l₀ p.1 p.2 y = proj l₀ p.1 p.2 x₀ then 1 else 0) *
      (if proj l₀ p₂.1 p₂.2 y = l₂ then 1 else 0)
  have h_pt : ∀ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∀ y : AffinePts l₀,
      I p y * (2 * M ^ 2 * φ p (proj l₀ p.1 p.2 x₀)) ≤
        I p y * ((h y) ^ 2 + M * h y) := by
    intro p hp y
    dsimp only [I]
    by_cases h1 : proj l₀ p.1 p.2 y = proj l₀ p.1 p.2 x₀
    · by_cases h2 : proj l₀ p₂.1 p₂.2 y = l₂
      · simp only [h1, h2, ↓reduceIte, mul_one, one_mul]
        rcases le_or_gt (φ p (proj l₀ p.1 p.2 x₀)) 0 with hφ_le | hφ_gt
        · have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
          have h_lhs : 2 * M ^ 2 * φ p (proj l₀ p.1 p.2 x₀) ≤ 0 := by nlinarith
          have hquant := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
            hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd y
          have h_rhs : 0 ≤ (h y) ^ 2 + M * h y := by
            rcases hquant with h0 | hM | hnegM
            · rw [h0]; norm_num
            · rw [hM]; nlinarith
            · rw [hnegM]; ring_nf; rfl
          linarith
        · have hφ_ge : 1 ≤ φ p (proj l₀ p.1 p.2 y) := by rw [h1]; omega
          have hyB : proj l₀ p₂.1 p₂.2 y ∈ B := h2 ▸ hl₂B
          have hsat := eq_one_and_eq_of_div_lineSum_pos (mem_erase.mp hp).1 B M d₁ hM_pos hB_le
            h φ hsupp_B (fun z => (hbdd z).2) y (hφ p (mem_erase.mp hp).1 (proj l₀ p.1 p.2 y)) hyB hφ_ge
          rw [h1] at hsat
          rw [hsat.1, hsat.2]
          ring_nf
          rfl
      · simp [h2]
    · simp [h1]
  have hsum_I_y : ∀ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
      (∑ y : AffinePts l₀, I p y) = 1 := by
    intro p hp
    have hne_p : p.1 ≠ p₂.1 := fun heq => (mem_erase.mp hp).1 (Subtype.ext heq)
    have hm := sum_mul_proj p.2 p₂.2 hne_p
      (fun l => if l = proj l₀ p.1 p.2 x₀ then (1 : ℤ) else 0)
      (fun l => if l = l₂ then (1 : ℤ) else 0)
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, mul_one] at hm
    exact hm
  have hsum_I_p : ∀ y : AffinePts l₀,
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, I p y) =
        if proj l₀ p₂.1 p₂.2 y = l₂ then 1 else 0 := by
    intro y
    dsimp only [I]
    rw [← sum_mul]
    by_cases hy : proj l₀ p₂.1 p₂.2 y = l₂
    · rw [if_pos hy, mul_one]
      have hyx : y ≠ x₀ := fun heq => hl₂_ne (heq ▸ hy).symm
      have hb := sum_boole_proj_eq_proj (R := ℤ) y x₀
      rw [← sum_erase_add univ _ (mem_univ p₂), if_neg (hy.trans_ne hl₂_ne),
        add_zero, if_neg hyx, zero_add] at hb
      exact hb
    · rw [if_neg hy, mul_zero]
  have h_lhs_eq :
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          ∑ y : AffinePts l₀, I p y * (2 * M ^ 2 * φ p (proj l₀ p.1 p.2 x₀))) =
        2 * M ^ 2 * (d₂ * h x₀) := by
    calc
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          ∑ y : AffinePts l₀, I p y * (2 * M ^ 2 * φ p (proj l₀ p.1 p.2 x₀))) =
        ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          (∑ y : AffinePts l₀, I p y) * (2 * M ^ 2 * φ p (proj l₀ p.1 p.2 x₀)) :=
        sum_congr rfl fun p _ => (sum_mul _ _ _).symm
      _ = ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          2 * M ^ 2 * φ p (proj l₀ p.1 p.2 x₀) := by
        refine sum_congr rfl fun p hp => ?_
        rw [hsum_I_y p hp, one_mul]
      _ = 2 * M ^ 2 * ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, φ p (proj l₀ p.1 p.2 x₀) := by
        rw [mul_sum]
      _ = 2 * M ^ 2 * (d₂ * h x₀) := by rw [hproj]
  have h_rhs_eq :
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          ∑ y : AffinePts l₀, I p y * ((h y) ^ 2 + M * h y)) =
        lineSum p₂ (fun y => (h y) ^ 2) l₂ := by
    rw [sum_comm]
    calc
      (∑ y : AffinePts l₀,
          ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
            I p y * ((h y) ^ 2 + M * h y)) =
        ∑ y : AffinePts l₀,
          (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, I p y) *
            ((h y) ^ 2 + M * h y) :=
        sum_congr rfl fun y _ => (sum_mul _ _ _).symm
      _ = (∑ y : AffinePts l₀, if proj l₀ p₂.1 p₂.2 y = l₂ then (h y) ^ 2 else 0) +
          M * (∑ y : AffinePts l₀, if proj l₀ p₂.1 p₂.2 y = l₂ then h y else 0) := by
        simp_rw [hsum_I_p]
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      _ = lineSum p₂ (fun y => (h y) ^ 2) l₂ + M * lineSum p₂ h l₂ := rfl
      _ = lineSum p₂ (fun y => (h y) ^ 2) l₂ := by rw [hcrit.2 l₂, mul_zero, add_zero]
  have h_tot_le :
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          ∑ y : AffinePts l₀, I p y * (2 * M ^ 2 * φ p (proj l₀ p.1 p.2 x₀))) ≤
        ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          ∑ y : AffinePts l₀, I p y * ((h y) ^ 2 + M * h y) :=
    sum_le_sum fun p hp => sum_le_sum fun y _ => h_pt p hp y
  rw [h_lhs_eq, h_rhs_eq] at h_tot_le
  linarith

/-- Global `L²` Energy Lower Bound on Critical Subgrids: Under the hypotheses of
`two_mul_le_lineSum_sq_of_subgrid_critical_strip_dvd` (`0 < d₂`), if `h x₀ ≠ 0` at some point `x₀`,
then every line `l₂ ∈ B` satisfies `2 * d₂ * M^3 ≤ lineSum p₂ (fun y => (h y)^2) l₂`, and globally
`2 * B.card * d₂ * M^3 ≤ ∑ y, (h y)^2`. -/
theorem le_sum_sq_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    (x₀ : AffinePts l₀) (hx₀ : h x₀ ≠ 0) :
    (∀ l₂ ∈ B, 2 * d₂ * M ^ 3 ≤ lineSum p₂ (fun y => (h y) ^ 2) l₂) ∧
      2 * (B.card : ℤ) * d₂ * M ^ 3 ≤ ∑ y : AffinePts l₀, (h y) ^ 2 := by
  have hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l :=
    fun p hp l => ⟨φ p l, hφ p hp l⟩
  have hφ_neg : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1,
      lineSum p (fun y => -h y) l = d₁ * (-φ p l) := by
    intro p hp l
    have h1 : lineSum p (fun y => -h y) l = -lineSum p h l := by
      unfold lineSum
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [h1, hφ p hp l]
    ring
  have hsupp_neg : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → (-h y) = 0 := by
    intro y hy
    rw [hsupp y hy, neg_zero]
  have hbdd_neg : ∀ y : AffinePts l₀, -M ≤ -h y ∧ -h y ≤ M :=
    fun y => ⟨by linarith [(hbdd y).2], by linarith [(hbdd y).1]⟩
  have h_ne_line : ∀ (x : AffinePts l₀), h x ≠ 0 → ∀ l₂ ∈ B, l₂ ≠ proj l₀ p₂.1 p₂.2 x →
      2 * d₂ * M ^ 3 ≤ lineSum p₂ (fun y => (h y) ^ 2) l₂ := by
    intro x hx l₂ hl₂B hl₂_ne
    have hquant := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
      hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd x
    rcases hquant with h0 | hM | hnegM
    · exact absurd h0 hx
    · have h1 := two_mul_le_lineSum_sq_of_subgrid_critical_strip_dvd
        hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le h φ hsupp hbdd hφ x l₂ hl₂B hl₂_ne
      rw [hM] at h1
      linarith [show 2 * d₂ * M ^ 2 * M = 2 * d₂ * M ^ 3 by ring]
    · have h1 := two_mul_le_lineSum_sq_of_subgrid_critical_strip_dvd
        hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le
        (fun y => -h y) (fun p l => -φ p l) hsupp_neg hbdd_neg hφ_neg x l₂ hl₂B hl₂_ne
      have hsq_eq : (fun y : AffinePts l₀ => (-h y) ^ 2) = (fun y => (h y) ^ 2) :=
        funext fun y => neg_sq (h y)
      rw [hnegM, neg_neg, hsq_eq] at h1
      linarith [show 2 * d₂ * M ^ 2 * M = 2 * d₂ * M ^ 3 by ring]
  have hall_B : ∀ l₂ ∈ B, 2 * d₂ * M ^ 3 ≤ lineSum p₂ (fun y => (h y) ^ 2) l₂ := by
    intro l₂ hl₂B
    by_cases hl₂_ne : l₂ ≠ proj l₀ p₂.1 p₂.2 x₀
    · exact h_ne_line x₀ hx₀ l₂ hl₂B hl₂_ne
    · rw [not_ne_iff] at hl₂_ne
      obtain ⟨l₂', hl₂'B, hl₂'_ne⟩ : ∃ l₂' ∈ B, l₂' ≠ proj l₀ p₂.1 p₂.2 x₀ := by
        by_contra! hall
        have hsub : B ⊆ {proj l₀ p₂.1 p₂.2 x₀} := fun l hl => mem_singleton.mpr (hall l hl)
        have hle := card_le_card hsub
        rw [card_singleton] at hle
        omega
      have hl₂'_pos : 0 < lineSum p₂ (fun y => (h y) ^ 2) l₂' := by
        have h1 := h_ne_line x₀ hx₀ l₂' hl₂'B hl₂'_ne
        have hM3_pos : 0 < M ^ 3 := pow_pos hM_pos 3
        nlinarith
      obtain ⟨x₁, _, hx₁_pos⟩ : ∃ y ∈ (univ : Finset (AffinePts l₀)),
          0 < (if proj l₀ p₂.1 p₂.2 y = l₂' then (h y) ^ 2 else 0) := by
        by_contra! hle0
        have hsum_le0 : lineSum p₂ (fun y => (h y) ^ 2) l₂' ≤ 0 :=
          sum_nonpos hle0
        linarith
      by_cases hx₁_l₂' : proj l₀ p₂.1 p₂.2 x₁ = l₂'
      · rw [if_pos hx₁_l₂'] at hx₁_pos
        have hx₁_ne0 : h x₁ ≠ 0 := fun h0 => by rw [h0, sq, mul_zero] at hx₁_pos; omega
        have hl₂_ne_x₁ : l₂ ≠ proj l₀ p₂.1 p₂.2 x₁ := by
          rw [hl₂_ne, hx₁_l₂']
          exact hl₂'_ne.symm
        exact h_ne_line x₁ hx₁_ne0 l₂ hl₂B hl₂_ne_x₁
      · rw [if_neg hx₁_l₂'] at hx₁_pos
        omega
  refine ⟨hall_B, ?_⟩
  rw [← sum_lineSum p₂ (fun y => (h y) ^ 2), ← sum_filter_add_sum_filter_not univ (· ∈ B)]
  have h1 : 2 * (B.card : ℤ) * d₂ * M ^ 3 ≤
      ∑ l₂ ∈ filter (· ∈ B) univ, lineSum p₂ (fun y => (h y) ^ 2) l₂ := by
    rw [filter_mem_eq_inter, univ_inter]
    have hle := sum_le_sum hall_B
    rw [sum_const, nsmul_eq_mul] at hle
    linarith [show (B.card : ℤ) * (2 * d₂ * M ^ 3) = 2 * (B.card : ℤ) * d₂ * M ^ 3 by ring]
  have h2 : 0 ≤ ∑ l₂ ∈ filter (fun l₂ => ¬l₂ ∈ B) univ, lineSum p₂ (fun y => (h y) ^ 2) l₂ :=
    sum_nonneg fun l₂ _ => sum_nonneg fun y _ => by split_ifs <;> positivity
  linarith

/-- Global Carry `L²` Energy Lower Bound on Critical Subgrids: Under the hypotheses of
`le_sum_sq_of_subgrid_critical_strip_dvd`, if `h x₀ ≠ 0` at some point `x₀`, then the divided
line-sums `φ` satisfy `2 * B.card * d₂^2 * M^3 ≤ d₁ * ∑ p ∈ univ.erase p₂, ∑ l, (φ p l)^2`. -/
theorem le_sum_sq_div_lineSum_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    (x₀ : AffinePts l₀) (hx₀ : h x₀ ≠ 0) :
    2 * (B.card : ℤ) * d₂ ^ 2 * M ^ 3 ≤
      d₁ * ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2 := by
  have hB_lt : M * ((B.card : ℤ) - 1) < d₁ := by linarith
  have hparseval := (sum_sq_div_lineSum_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ (ne_of_gt hd₁_pos) hd hB_lt h φ hsupp hbdd hφ).2
  have hsq := (le_sum_sq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hB_le h φ hsupp hbdd hφ x₀ hx₀).2
  nlinarith

/-- Pointwise Carry-Value Alignment & Local `L²` Identity on Critical Subgrids: Under the hypotheses
of `sum_sq_div_lineSum_of_subgrid_critical_strip_dvd` with `M * B.card ≤ d₁` (`0 < M`, `0 < d₁`),
at every point `y` in the strip `proj p₂ y ∈ B`:
1. `∀ p ≠ p₂, h y * φ p (proj p y) = M * (φ p (proj p y))^2`, and
2. `M * ∑ p ∈ univ.erase p₂, (φ p (proj p y))^2 = d₂ * (h y)^2`. -/
theorem mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    (y : AffinePts l₀) (hyB : proj l₀ p₂.1 p₂.2 y ∈ B) :
    (∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ →
        h y * φ p (proj l₀ p.1 p.2 y) = M * (φ p (proj l₀ p.1 p.2 y)) ^ 2) ∧
      M * (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, (φ p (proj l₀ p.1 p.2 y)) ^ 2) =
        d₂ * (h y) ^ 2 := by
  have hsupp_B : ∀ z : AffinePts l₀, proj l₀ p₂.1 p₂.2 z ∉ B → h z = 0 :=
    fun z hzB => hsupp z (fun hAB => hzB hAB.2)
  have hsupp_B_neg : ∀ z : AffinePts l₀, proj l₀ p₂.1 p₂.2 z ∉ B → (-h z) = 0 := by
    intro z hzB
    rw [hsupp_B z hzB, neg_zero]
  have hφ_neg : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1,
      lineSum p (fun z => -h z) l = d₁ * (-φ p l) := by
    intro p hp l
    have h1 : lineSum p (fun z => -h z) l = -lineSum p h l := by
      unfold lineSum
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    rw [h1, hφ p hp l]
    ring
  have halign : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ →
      h y * φ p (proj l₀ p.1 p.2 y) = M * (φ p (proj l₀ p.1 p.2 y)) ^ 2 := by
    intro p hp
    rcases lt_trichotomy (φ p (proj l₀ p.1 p.2 y)) 0 with hneg | hzero | hpos
    · have hge1 : 1 ≤ -φ p (proj l₀ p.1 p.2 y) := by omega
      have hsat := eq_one_and_eq_of_div_lineSum_pos hp B M d₁ hM_pos hB_le
        (fun z => -h z) (fun q l => -φ q l) hsupp_B_neg (fun z => by linarith [(hbdd z).1])
        y (hφ_neg p hp (proj l₀ p.1 p.2 y)) hyB hge1
      have h1 : φ p (proj l₀ p.1 p.2 y) = -1 := by linarith [hsat.1]
      have h2 : h y = -M := by linarith [hsat.2]
      rw [h1, h2]
      ring
    · rw [hzero]
      ring
    · have hge1 : 1 ≤ φ p (proj l₀ p.1 p.2 y) := by omega
      have hsat := eq_one_and_eq_of_div_lineSum_pos hp B M d₁ hM_pos hB_le
        h φ hsupp_B (fun z => (hbdd z).2) y (hφ p hp (proj l₀ p.1 p.2 y)) hyB hge1
      rw [hsat.1, hsat.2]
      ring
  refine ⟨halign, ?_⟩
  have hB_lt : M * ((B.card : ℤ) - 1) < d₁ := by linarith
  have hproj := (sum_sq_div_lineSum_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ (ne_of_gt hd₁_pos) hd hB_lt h φ hsupp hbdd hφ).1 y
  calc
    M * (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, (φ p (proj l₀ p.1 p.2 y)) ^ 2) =
      ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, M * (φ p (proj l₀ p.1 p.2 y)) ^ 2 := by
        rw [mul_sum]
    _ = ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, h y * φ p (proj l₀ p.1 p.2 y) :=
      sum_congr rfl fun p hp => (halign p (mem_erase.mp hp).1).symm
    _ = h y * ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, φ p (proj l₀ p.1 p.2 y) := by
      rw [← mul_sum]
    _ = h y * (d₂ * h y) := by rw [hproj]
    _ = d₂ * (h y) ^ 2 := by ring

/-- Bichromatic Secant Carry Vanishing Theorem: Under the hypotheses of
`mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd`, if two points `y₁, y₂` in the strip
`proj p₂ yᵢ ∈ B` have different values `h y₁ ≠ h y₂` and lie on the same line `proj p y₁ = proj p y₂`
of a pencil `p ≠ p₂`, then `φ p (proj p y₁) = 0` and `lineSum p h (proj p y₁) = 0`. -/
theorem div_lineSum_eq_zero_of_ne_on_strip {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    {y₁ y₂ : AffinePts l₀} (hy₁B : proj l₀ p₂.1 p₂.2 y₁ ∈ B) (hy₂B : proj l₀ p₂.1 p₂.2 y₂ ∈ B)
    (hne_h : h y₁ ≠ h y₂) {p : { pt : P // pt ∈ l₀ }} (hp : p ≠ p₂)
    (hcol : proj l₀ p.1 p.2 y₁ = proj l₀ p.1 p.2 y₂) :
    φ p (proj l₀ p.1 p.2 y₁) = 0 ∧ lineSum p h (proj l₀ p.1 p.2 y₁) = 0 := by
  have h1 := (mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le h φ hsupp hbdd hφ y₁ hy₁B).1 p hp
  have h2 := (mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le h φ hsupp hbdd hφ y₂ hy₂B).1 p hp
  rw [← hcol] at h2
  have hdiff : (h y₁ - h y₂) * φ p (proj l₀ p.1 p.2 y₁) = 0 := by
    linear_combination h1 - h2
  have hφ0 : φ p (proj l₀ p.1 p.2 y₁) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne_h)
  refine ⟨hφ0, ?_⟩
  rw [hφ p hp (proj l₀ p.1 p.2 y₁), hφ0, mul_zero]

/-- Universal `2 * n * M^2` Energy Lower Bound on Critical Subgrids: Under the hypotheses of
`le_sum_sq_of_subgrid_critical_strip_dvd`, if `h x₀ ≠ 0` at some point `x₀`, then
`2 * d₁ * d₂ * M^2 ≤ ∑ y, (h y)^2` (independent of `B.card`). -/
theorem two_mul_order_mul_sq_le_sum_sq_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    (x₀ : AffinePts l₀) (hx₀ : h x₀ ≠ 0) :
    2 * d₁ * d₂ * M ^ 2 ≤ ∑ y : AffinePts l₀, (h y) ^ 2 := by
  have h_pos_case : ∀ (g : AffinePts l₀ → ℤ)
      (ψ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ),
      (∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → g y = 0) →
      (∀ y : AffinePts l₀, -M ≤ g y ∧ g y ≤ M) →
      (∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p g l = d₁ * ψ p l) →
      g x₀ = M →
      2 * d₁ * d₂ * M ^ 2 ≤ ∑ y : AffinePts l₀, (g y) ^ 2 := by
    intro g ψ hg_supp hg_bdd hψ hgx₀
    have hdvd_g : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p g l :=
      fun p hp l => ⟨ψ p l, hψ p hp l⟩
    have hx₀_ne : g x₀ ≠ 0 := by linarith
    have hx₀B : proj l₀ p₂.1 p₂.2 x₀ ∈ B := by
      by_contra hxB
      exact hx₀_ne (hg_supp x₀ (fun hAB => hxB hAB.2))
    have hp₂_le := (le_sum_sq_of_subgrid_critical_strip_dvd
      hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hB_le g ψ hg_supp hg_bdd hψ x₀ hx₀_ne).1
      (proj l₀ p₂.1 p₂.2 x₀) hx₀B
    have hB_lt : M * ((B.card : ℤ) - 1) < d₁ := by linarith
    have hproj := (sum_sq_div_lineSum_of_subgrid_critical_strip_dvd
      hne A B hA_lt hB_gt M d₁ d₂ (ne_of_gt hd₁_pos) hd hB_lt g ψ hg_supp hg_bdd hψ).1 x₀
    have halign := (mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd
      hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le g ψ hg_supp hg_bdd hψ x₀ hx₀B).1
    have h_line_ge : ∀ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
        2 * M ^ 2 + (d₁ * M - 2 * M ^ 2) * ψ p (proj l₀ p.1 p.2 x₀) ≤
          lineSum p (fun y => (g y) ^ 2) (proj l₀ p.1 p.2 x₀) := by
      intro p hp
      let l := proj l₀ p.1 p.2 x₀
      have hp_ne : p ≠ p₂ := (mem_erase.mp hp).1
      have h_al := halign p hp_ne
      rw [hgx₀] at h_al
      have hψ_01 : ψ p l = 0 ∨ ψ p l = 1 := by
        by_cases h0 : ψ p l = 0
        · exact Or.inl h0
        · right
          have hsub : M * ψ p l * (ψ p l - 1) = 0 := by linear_combination -h_al
          rcases mul_eq_zero.mp hsub with hMψ | hψ1
          · exact absurd ((mul_eq_zero.mp hMψ).resolve_left (ne_of_gt hM_pos)) h0
          · linarith
      rcases hψ_01 with hψ0 | hψ1
      · have hl_sum0 : lineSum p g l = 0 := by rw [hψ p hp_ne l, hψ0, mul_zero]
        have h_nonneg : ∀ y ∈ (univ : Finset (AffinePts l₀)).erase x₀,
            0 ≤ if proj l₀ p.1 p.2 y = l then (g y) ^ 2 + M * g y else 0 := by
          intro y _
          split_ifs with hy
          · have hq := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
              hne A B hA_lt hB_gt M d₁ hM_pos hB_le g hg_supp hg_bdd hdvd_g y
            rcases hq with h0 | hM | hnegM
            · rw [h0]; norm_num
            · rw [hM]; nlinarith [sq_pos_of_pos hM_pos]
            · rw [hnegM]; ring_nf; rfl
          · rfl
        have h_er := sum_nonneg h_nonneg
        have h_comb :
            (∑ y : AffinePts l₀, if proj l₀ p.1 p.2 y = l then (g y) ^ 2 + M * g y else 0) =
              lineSum p (fun y => (g y) ^ 2) l + M * lineSum p g l := by
          unfold lineSum
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
        rw [← sum_erase_add univ _ (mem_univ x₀)] at h_comb
        have hxl : proj l₀ p.1 p.2 x₀ = l := rfl
        simp only [hxl, ↓reduceIte, hgx₀, hl_sum0, mul_zero, add_zero] at h_comb
        change 2 * M ^ 2 + (d₁ * M - 2 * M ^ 2) * ψ p l ≤ lineSum p (fun y => (g y) ^ 2) l
        rw [hψ0]
        linarith
      · have hl_sum1 : lineSum p g l = d₁ := by rw [hψ p hp_ne l, hψ1, mul_one]
        have h_pt_le : ∀ y : AffinePts l₀,
            M * (if proj l₀ p.1 p.2 y = l then g y else 0) ≤
              if proj l₀ p.1 p.2 y = l then (g y) ^ 2 else 0 := by
          intro y
          split_ifs with hy
          · have hq := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
              hne A B hA_lt hB_gt M d₁ hM_pos hB_le g hg_supp hg_bdd hdvd_g y
            rcases hq with h0 | hM | hnegM
            · rw [h0]; norm_num
            · rw [hM]; linarith [sq (M)]
            · rw [hnegM]; nlinarith [sq_pos_of_pos hM_pos]
          · simp
        have h_sum_le := sum_le_sum fun y (_ : y ∈ univ) => h_pt_le y
        rw [← mul_sum] at h_sum_le
        change M * lineSum p g l ≤ lineSum p (fun y => (g y) ^ 2) l at h_sum_le
        rw [hl_sum1] at h_sum_le
        change 2 * M ^ 2 + (d₁ * M - 2 * M ^ 2) * ψ p l ≤ lineSum p (fun y => (g y) ^ 2) l
        rw [hψ1]
        linarith
    have h_sum_er := sum_le_sum h_line_ge
    have hcard_er : (((univ : Finset { pt : P // pt ∈ l₀ }).erase p₂).card : ℤ) = d₁ * d₂ := by
      rw [card_erase_of_mem (mem_univ p₂), card_univ, card_on_line, add_tsub_cancel_right, ← hd]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard_er, ← mul_sum, hproj, hgx₀] at h_sum_er
    have htot := sum_lineSum_proj (fun y => (g y) ^ 2) x₀
    rw [← sum_erase_add univ _ (mem_univ p₂), ← hd, hgx₀] at htot
    nlinarith
  have hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l :=
    fun p hp l => ⟨φ p l, hφ p hp l⟩
  have hquant := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd x₀
  rcases hquant with h0 | hM | hnegM
  · exact absurd h0 hx₀
  · exact h_pos_case h φ hsupp hbdd hφ hM
  · have hφ_neg : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1,
        lineSum p (fun y => -h y) l = d₁ * (-φ p l) := by
      intro p hp l
      have h1 : lineSum p (fun y => -h y) l = -lineSum p h l := by
        unfold lineSum
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      rw [h1, hφ p hp l]
      ring
    have hsupp_neg : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → (-h y) = 0 := by
      intro y hy
      rw [hsupp y hy, neg_zero]
    have hbdd_neg : ∀ y : AffinePts l₀, -M ≤ -h y ∧ -h y ≤ M :=
      fun y => ⟨by linarith [(hbdd y).2], by linarith [(hbdd y).1]⟩
    have h1 := h_pos_case (fun y => -h y) (fun p l => -φ p l)
      hsupp_neg hbdd_neg hφ_neg (by linarith)
    have hsq_eq : (∑ y : AffinePts l₀, (-h y) ^ 2) = ∑ y : AffinePts l₀, (h y) ^ 2 :=
      sum_congr rfl fun y _ => neg_sq (h y)
    rw [hsq_eq] at h1
    exact h1

/-- Subgrid Area `< 2 * n` Critical Strip Vanishing Theorem: Under the hypotheses of
`two_mul_order_mul_sq_le_sum_sq_of_subgrid_critical_strip_dvd`, if `A.card * B.card < 2 * n`,
then `h` is identically zero on `AffinePts l₀`. -/
theorem eq_zero_of_subgrid_critical_strip_dvd_of_card_mul_card_lt {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (hAB_lt : A.card * B.card < 2 * ProjectivePlane.order P L)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    ∀ x : AffinePts l₀, h x = 0 := by
  classical
  let φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ :=
    fun p l => if hp : p ≠ p₂ then Classical.choose (hdvd p hp l) else 0
  have hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l := by
    intro p hp l
    dsimp only [φ]
    rw [dif_pos hp]
    exact Classical.choose_spec (hdvd p hp l)
  intro x₀
  by_contra hx₀
  have h_lo := two_mul_order_mul_sq_le_sum_sq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hB_le h φ hsupp hbdd hφ x₀ hx₀
  have hne_val : p₁.1 ≠ p₂.1 := fun heq => hne (Subtype.ext heq)
  let X := filter (fun y : AffinePts l₀ => proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) univ
  have hX_card : X.card = A.card * B.card := card_subgrid p₁ p₂ hne_val A B
  have h_up : (∑ y : AffinePts l₀, (h y) ^ 2) ≤ (A.card : ℤ) * (B.card : ℤ) * M ^ 2 := by
    have h_split : (∑ y : AffinePts l₀, (h y) ^ 2) = ∑ y ∈ X, (h y) ^ 2 := by
      rw [← sum_filter_add_sum_filter_not univ
        (fun y : AffinePts l₀ => proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B)]
      have h0 : (∑ y ∈ filter (fun y : AffinePts l₀ =>
          ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B)) univ, (h y) ^ 2) = 0 := by
        refine sum_eq_zero fun y hy => ?_
        rw [hsupp y (mem_filter.mp hy).2, sq, mul_zero]
      rw [h0, add_zero]
    rw [h_split]
    have h_pt : ∀ y ∈ X, (h y) ^ 2 ≤ M ^ 2 := by
      intro y _
      have hq := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
        hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd y
      rcases hq with h0 | hM | hnegM
      · rw [h0, sq, mul_zero]; positivity
      · rw [hM]
      · rw [hnegM, neg_sq]
    have hle := sum_le_sum h_pt
    rw [sum_const, nsmul_eq_mul, hX_card, Nat.cast_mul] at hle
    exact hle
  have hAB_lt' : (A.card : ℤ) * (B.card : ℤ) < 2 * (d₁ * d₂) := by
    have h1 : ((A.card * B.card : ℕ) : ℤ) < ((2 * ProjectivePlane.order P L : ℕ) : ℤ) :=
      Nat.cast_lt.mpr hAB_lt
    push_cast at h1
    linarith [hd]
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  nlinarith

/-- Symmetric Critical Subgrid `2 * (n + d₂ * M - 1) * M^2` Energy Lower Bound: If both strips
`A ⊂ Pencil l₀ p₁` and `B ⊂ Pencil l₀ p₂` satisfy `1 < A.card < n`, `1 < B.card < n`,
`M * A.card ≤ d₁`, and `M * B.card ≤ d₁` (`0 < M`, `0 < d₁`, `0 < d₂`, `d₁ * d₂ = n`), and
`h x₀ ≠ 0` at some point `x₀`, then `2 * (d₁ * d₂ + d₂ * M - 1) * M^2 ≤ ∑ y, (h y)^2`. -/
theorem two_mul_order_add_le_sum_sq_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_gt : 1 < A.card) (hA_lt : A.card < ProjectivePlane.order P L)
    (hB_gt : 1 < B.card) (hB_lt : B.card < ProjectivePlane.order P L)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hA_le : M * (A.card : ℤ) ≤ d₁) (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    (x₀ : AffinePts l₀) (hx₀ : h x₀ ≠ 0) :
    2 * (d₁ * d₂ + d₂ * M - 1) * M ^ 2 ≤ ∑ y : AffinePts l₀, (h y) ^ 2 := by
  have h_pos_case : ∀ (g : AffinePts l₀ → ℤ)
      (ψ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ),
      (∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → g y = 0) →
      (∀ y : AffinePts l₀, -M ≤ g y ∧ g y ≤ M) →
      (∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p g l = d₁ * ψ p l) →
      g x₀ = M →
      2 * (d₁ * d₂ + d₂ * M - 1) * M ^ 2 ≤ ∑ y : AffinePts l₀, (g y) ^ 2 := by
    intro g ψ hg_supp hg_bdd hψ hgx₀
    have hdvd_g : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p g l :=
      fun p hp l => ⟨ψ p l, hψ p hp l⟩
    have hx₀_ne : g x₀ ≠ 0 := by linarith
    have hx₀A : proj l₀ p₁.1 p₁.2 x₀ ∈ A := by
      by_contra hxA
      exact hx₀_ne (hg_supp x₀ (fun hAB => hxA hAB.1))
    have hx₀B : proj l₀ p₂.1 p₂.2 x₀ ∈ B := by
      by_contra hxB
      exact hx₀_ne (hg_supp x₀ (fun hAB => hxB hAB.2))
    have hp₂_le := (le_sum_sq_of_subgrid_critical_strip_dvd
      hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hB_le g ψ hg_supp hg_bdd hψ x₀ hx₀_ne).1
      (proj l₀ p₂.1 p₂.2 x₀) hx₀B
    have hA_lt' : M * ((A.card : ℤ) - 1) < d₁ := by linarith
    have hB_lt' : M * ((B.card : ℤ) - 1) < d₁ := by linarith
    have hboth := lineSum_eq_zero_both_of_subgrid_critical_strip_dvd
      hne A B hA_gt hA_lt hB_gt hB_lt M d₁ hA_lt' hB_lt' g hg_supp hg_bdd hdvd_g
    let ψ' : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ :=
      fun p l => if p = p₂ then 0 else ψ p l
    have hψ' : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₁ → ∀ l : Pencil l₀ p.1, lineSum p g l = d₁ * ψ' p l := by
      intro p _ l
      dsimp only [ψ']
      split_ifs with hp₂
      · subst hp₂; rw [hboth.2.2 l, mul_zero]
      · exact hψ p hp₂ l
    have hg_supp_swap : ∀ y : AffinePts l₀, ¬(proj l₀ p₂.1 p₂.2 y ∈ B ∧ proj l₀ p₁.1 p₁.2 y ∈ A) → g y = 0 :=
      fun y hy => hg_supp y (fun hAB => hy ⟨hAB.2, hAB.1⟩)
    have hp₁_le := (le_sum_sq_of_subgrid_critical_strip_dvd
      hne.symm B A hB_lt hA_gt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hA_le g ψ' hg_supp_swap hg_bdd hψ' x₀ hx₀_ne).1
      (proj l₀ p₁.1 p₁.2 x₀) hx₀A
    have hψ_p₁_zero : ψ p₁ (proj l₀ p₁.1 p₁.2 x₀) = 0 := by
      have h1 := hψ p₁ hne (proj l₀ p₁.1 p₁.2 x₀)
      rw [hboth.2.1 (proj l₀ p₁.1 p₁.2 x₀)] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (ne_of_gt hd₁_pos)
    have hproj := (sum_sq_div_lineSum_of_subgrid_critical_strip_dvd
      hne A B hA_lt hB_gt M d₁ d₂ (ne_of_gt hd₁_pos) hd hB_lt' g ψ hg_supp hg_bdd hψ).1 x₀
    have hp₁_mem : p₁ ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂ :=
      mem_erase.mpr ⟨hne, mem_univ p₁⟩
    rw [← sum_erase_add _ _ hp₁_mem, hψ_p₁_zero, add_zero] at hproj
    have halign := (mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd
      hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le g ψ hg_supp hg_bdd hψ x₀ hx₀B).1
    have h_line_ge : ∀ p ∈ ((univ : Finset { pt : P // pt ∈ l₀ }).erase p₂).erase p₁,
        2 * M ^ 2 + (d₁ * M - 2 * M ^ 2) * ψ p (proj l₀ p.1 p.2 x₀) ≤
          lineSum p (fun y => (g y) ^ 2) (proj l₀ p.1 p.2 x₀) := by
      intro p hp
      let l := proj l₀ p.1 p.2 x₀
      have hp_ne : p ≠ p₂ := (mem_erase.mp (mem_erase.mp hp).2).1
      have h_al := halign p hp_ne
      rw [hgx₀] at h_al
      have hψ_01 : ψ p l = 0 ∨ ψ p l = 1 := by
        by_cases h0 : ψ p l = 0
        · exact Or.inl h0
        · right
          have hsub : M * ψ p l * (ψ p l - 1) = 0 := by linear_combination -h_al
          rcases mul_eq_zero.mp hsub with hMψ | hψ1
          · exact absurd ((mul_eq_zero.mp hMψ).resolve_left (ne_of_gt hM_pos)) h0
          · linarith
      rcases hψ_01 with hψ0 | hψ1
      · have hl_sum0 : lineSum p g l = 0 := by rw [hψ p hp_ne l, hψ0, mul_zero]
        have h_nonneg : ∀ y ∈ (univ : Finset (AffinePts l₀)).erase x₀,
            0 ≤ if proj l₀ p.1 p.2 y = l then (g y) ^ 2 + M * g y else 0 := by
          intro y _
          split_ifs with hy
          · have hq := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
              hne A B hA_lt hB_gt M d₁ hM_pos hB_le g hg_supp hg_bdd hdvd_g y
            rcases hq with h0 | hM | hnegM
            · rw [h0]; norm_num
            · rw [hM]; nlinarith [sq_pos_of_pos hM_pos]
            · rw [hnegM]; ring_nf; rfl
          · rfl
        have h_er := sum_nonneg h_nonneg
        have h_comb :
            (∑ y : AffinePts l₀, if proj l₀ p.1 p.2 y = l then (g y) ^ 2 + M * g y else 0) =
              lineSum p (fun y => (g y) ^ 2) l + M * lineSum p g l := by
          unfold lineSum
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun y _ => ?_
          split_ifs <;> ring
        rw [← sum_erase_add univ _ (mem_univ x₀)] at h_comb
        have hxl : proj l₀ p.1 p.2 x₀ = l := rfl
        simp only [hxl, ↓reduceIte, hgx₀, hl_sum0, mul_zero, add_zero] at h_comb
        change 2 * M ^ 2 + (d₁ * M - 2 * M ^ 2) * ψ p l ≤ lineSum p (fun y => (g y) ^ 2) l
        rw [hψ0]
        linarith
      · have hl_sum1 : lineSum p g l = d₁ := by rw [hψ p hp_ne l, hψ1, mul_one]
        have h_pt_le : ∀ y : AffinePts l₀,
            M * (if proj l₀ p.1 p.2 y = l then g y else 0) ≤
              if proj l₀ p.1 p.2 y = l then (g y) ^ 2 else 0 := by
          intro y
          split_ifs with hy
          · have hq := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
              hne A B hA_lt hB_gt M d₁ hM_pos hB_le g hg_supp hg_bdd hdvd_g y
            rcases hq with h0 | hM | hnegM
            · rw [h0]; norm_num
            · rw [hM]; linarith [sq (M)]
            · rw [hnegM]; nlinarith [sq_pos_of_pos hM_pos]
          · simp
        have h_sum_le := sum_le_sum fun y (_ : y ∈ univ) => h_pt_le y
        rw [← mul_sum] at h_sum_le
        change M * lineSum p g l ≤ lineSum p (fun y => (g y) ^ 2) l at h_sum_le
        rw [hl_sum1] at h_sum_le
        change 2 * M ^ 2 + (d₁ * M - 2 * M ^ 2) * ψ p l ≤ lineSum p (fun y => (g y) ^ 2) l
        rw [hψ1]
        linarith
    have h_sum_er := sum_le_sum h_line_ge
    have hcard_er : ((((univ : Finset { pt : P // pt ∈ l₀ }).erase p₂).erase p₁).card : ℤ) = d₁ * d₂ - 1 := by
      have hpos : 1 ≤ ProjectivePlane.order P L := le_of_lt (ProjectivePlane.one_lt_order P L)
      rw [card_erase_of_mem hp₁_mem, card_erase_of_mem (mem_univ p₂), card_univ, card_on_line,
        add_tsub_cancel_right, Nat.cast_sub hpos, Nat.cast_one, ← hd]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard_er, ← mul_sum, hproj, hgx₀] at h_sum_er
    have htot := sum_lineSum_proj (fun y => (g y) ^ 2) x₀
    rw [← sum_erase_add univ _ (mem_univ p₂), ← sum_erase_add _ _ hp₁_mem, ← hd, hgx₀] at htot
    nlinarith
  have hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l :=
    fun p hp l => ⟨φ p l, hφ p hp l⟩
  have hquant := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd x₀
  rcases hquant with h0 | hM | hnegM
  · exact absurd h0 hx₀
  · exact h_pos_case h φ hsupp hbdd hφ hM
  · have hφ_neg : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1,
        lineSum p (fun y => -h y) l = d₁ * (-φ p l) := by
      intro p hp l
      have h1 : lineSum p (fun y => -h y) l = -lineSum p h l := by
        unfold lineSum
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      rw [h1, hφ p hp l]
      ring
    have hsupp_neg : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → (-h y) = 0 := by
      intro y hy
      rw [hsupp y hy, neg_zero]
    have hbdd_neg : ∀ y : AffinePts l₀, -M ≤ -h y ∧ -h y ≤ M :=
      fun y => ⟨by linarith [(hbdd y).2], by linarith [(hbdd y).1]⟩
    have h1 := h_pos_case (fun y => -h y) (fun p l => -φ p l)
      hsupp_neg hbdd_neg hφ_neg (by linarith)
    have hsq_eq : (∑ y : AffinePts l₀, (-h y) ^ 2) = ∑ y : AffinePts l₀, (h y) ^ 2 :=
      sum_congr rfl fun y _ => neg_sq (h y)
    rw [hsq_eq] at h1
    exact h1

/-- Symmetric Critical Subgrid Area `< 2 * (n + d₂ * M - 1)` Vanishing Theorem: Under the hypotheses
of `two_mul_order_add_le_sum_sq_of_subgrid_critical_strip_dvd`, if
`A.card * B.card < 2 * (d₁ * d₂ + d₂ * M - 1)` (in particular, if `A.card = 2 * d₂` and `B.card = d₁`
for `M = 1, d₂ > 1`), then `h` is identically zero on `AffinePts l₀`. -/
theorem eq_zero_of_symm_subgrid_critical_strip_dvd_of_card_mul_card_lt {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_gt : 1 < A.card) (hA_lt : A.card < ProjectivePlane.order P L)
    (hB_gt : 1 < B.card) (hB_lt : B.card < ProjectivePlane.order P L)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hA_le : M * (A.card : ℤ) ≤ d₁) (hB_le : M * (B.card : ℤ) ≤ d₁)
    (hAB_lt : (A.card : ℤ) * (B.card : ℤ) < 2 * (d₁ * d₂ + d₂ * M - 1))
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    ∀ x : AffinePts l₀, h x = 0 := by
  classical
  let φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ :=
    fun p l => if hp : p ≠ p₂ then Classical.choose (hdvd p hp l) else 0
  have hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l := by
    intro p hp l
    dsimp only [φ]
    rw [dif_pos hp]
    exact Classical.choose_spec (hdvd p hp l)
  intro x₀
  by_contra hx₀
  have h_lo := two_mul_order_add_le_sum_sq_of_subgrid_critical_strip_dvd
    hne A B hA_gt hA_lt hB_gt hB_lt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hA_le hB_le h φ hsupp hbdd hφ x₀ hx₀
  have hne_val : p₁.1 ≠ p₂.1 := fun heq => hne (Subtype.ext heq)
  let X := filter (fun y : AffinePts l₀ => proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) univ
  have hX_card : X.card = A.card * B.card := card_subgrid p₁ p₂ hne_val A B
  have h_up : (∑ y : AffinePts l₀, (h y) ^ 2) ≤ (A.card : ℤ) * (B.card : ℤ) * M ^ 2 := by
    have h_split : (∑ y : AffinePts l₀, (h y) ^ 2) = ∑ y ∈ X, (h y) ^ 2 := by
      rw [← sum_filter_add_sum_filter_not univ
        (fun y : AffinePts l₀ => proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B)]
      have h0 : (∑ y ∈ filter (fun y : AffinePts l₀ =>
          ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B)) univ, (h y) ^ 2) = 0 := by
        refine sum_eq_zero fun y hy => ?_
        rw [hsupp y (mem_filter.mp hy).2, sq, mul_zero]
      rw [h0, add_zero]
    rw [h_split]
    have h_pt : ∀ y ∈ X, (h y) ^ 2 ≤ M ^ 2 := by
      intro y _
      have hq := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
        hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd y
      rcases hq with h0 | hM | hnegM
      · rw [h0, sq, mul_zero]; positivity
      · rw [hM]
      · rw [hnegM, neg_sq]
    have hle := sum_le_sum h_pt
    rw [sum_const, nsmul_eq_mul, hX_card, Nat.cast_mul] at hle
    exact hle
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  nlinarith

/-- Carry-Line Intersection & `L^2` Energy Lower Bound: If `h : AffinePts l₀ → ℤ` is supported on
`A × B` with `A.card < n`, `1 < B.card`, `-M ≤ h y ≤ M`, `M * B.card ≤ d₁` (`0 < M`, `0 < d₁`,
`0 < d₂`, `d₁ * d₂ = n`), `lineSum p h l = d₁ * φ p l` for all `p ≠ p₂`, and `h x₀ ≠ 0`, then:
1. `M * B.card = d₁` (the strip `B` is at exact critical width `d₁ / M`),
2. `2 * (d₁ * d₂ - B.card + 1) ≤ ∑ p ∈ univ.erase p₂, ∑ l, (φ p l)^2`, and
3. `2 * d₁ * (d₁ * d₂ - B.card + 1) ≤ d₂ * ∑ y, (h y)^2`. -/
theorem le_mul_sum_sq_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    (x₀ : AffinePts l₀) (hx₀ : h x₀ ≠ 0) :
    M * (B.card : ℤ) = d₁ ∧
      2 * (d₁ * d₂ - (B.card : ℤ) + 1) ≤
        ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2 ∧
      2 * d₁ * (d₁ * d₂ - (B.card : ℤ) + 1) ≤ d₂ * ∑ y : AffinePts l₀, (h y) ^ 2 := by
  have h_pos_case : ∀ (g : AffinePts l₀ → ℤ)
      (ψ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ),
      (∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → g y = 0) →
      (∀ y : AffinePts l₀, -M ≤ g y ∧ g y ≤ M) →
      (∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p g l = d₁ * ψ p l) →
      g x₀ = M →
      M * (B.card : ℤ) = d₁ ∧
        2 * (d₁ * d₂ - (B.card : ℤ) + 1) ≤
          ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (ψ p l) ^ 2 ∧
        2 * d₁ * (d₁ * d₂ - (B.card : ℤ) + 1) ≤ d₂ * ∑ y : AffinePts l₀, (g y) ^ 2 := by
    intro g ψ hg_supp hg_bdd hψ hgx₀
    have hB_lt : M * ((B.card : ℤ) - 1) < d₁ := by linarith
    have hparseval := sum_sq_div_lineSum_of_subgrid_critical_strip_dvd
      hne A B hA_lt hB_gt M d₁ d₂ (ne_of_gt hd₁_pos) hd hB_lt g ψ hg_supp hg_bdd hψ
    have h_sum_pos : 0 < ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
        ψ p (proj l₀ p.1 p.2 x₀) := by
      rw [hparseval.1 x₀, hgx₀]
      exact mul_pos hd₂_pos hM_pos
    obtain ⟨p₀, hp₀_mem, hp₀_pos⟩ := exists_lt_of_sum_lt
      (show ∑ _p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, (0 : ℤ) <
          ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ψ p (proj l₀ p.1 p.2 x₀) by
        rw [sum_const_zero]; exact h_sum_pos)
    have hp₀_ne : p₀ ≠ p₂ := (mem_erase.mp hp₀_mem).1
    have hp₀_ne_val : p₀.1 ≠ p₂.1 := fun heq => hp₀_ne (Subtype.ext heq)
    let l₀_plus := proj l₀ p₀.1 p₀.2 x₀
    have hsupp_B : ∀ z : AffinePts l₀, proj l₀ p₂.1 p₂.2 z ∉ B → g z = 0 :=
      fun z hz => hg_supp z (fun hAB => hz hAB.2)
    have hx₀B : proj l₀ p₂.1 p₂.2 x₀ ∈ B := by
      by_contra hxB
      have h0 := hsupp_B x₀ hxB
      linarith
    have hsat_x₀ := eq_one_and_eq_of_div_lineSum_pos
      hp₀_ne B M d₁ hM_pos hB_le g ψ hsupp_B (fun z => (hg_bdd z).2) x₀
      (hψ p₀ hp₀_ne l₀_plus) hx₀B (by omega)
    have hsat : ψ p₀ l₀_plus = 1 ∧
        ∀ y : AffinePts l₀, proj l₀ p₀.1 p₀.2 y = l₀_plus → proj l₀ p₂.1 p₂.2 y ∈ B → g y = M := by
      refine ⟨hsat_x₀.1, fun y hy₁ hy₂ => ?_⟩
      exact (eq_one_and_eq_of_div_lineSum_pos
        hp₀_ne B M d₁ hM_pos hB_le g ψ hsupp_B (fun z => (hg_bdd z).2) y
        (by rw [hy₁]; exact hψ p₀ hp₀_ne l₀_plus) hy₂ (by rw [hy₁]; linarith [hsat_x₀.1])).2
    have hMB_eq : M * (B.card : ℤ) = d₁ := by
      have hl_eq : lineSum p₀ g l₀_plus =
          M * lineSum p₀ (fun y => if proj l₀ p₂.1 p₂.2 y ∈ B then (1 : ℤ) else 0) l₀_plus := by
        unfold lineSum
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy₁ : proj l₀ p₀.1 p₀.2 y = l₀_plus
        · by_cases hy₂ : proj l₀ p₂.1 p₂.2 y ∈ B
          · simp [hy₁, hy₂, hsat.2 y hy₁ hy₂]
          · simp [hy₁, hy₂, hsupp_B y hy₂]
        · simp [hy₁]
      rw [lineSum_boole_mem_strip p₀ p₂ hp₀_ne_val B l₀_plus, hψ p₀ hp₀_ne l₀_plus, hsat.1, mul_one] at hl_eq
      exact hl_eq.symm
    have h_pt_ineq : ∀ y : AffinePts l₀,
        (if proj l₀ p₀.1 p₀.2 y = l₀_plus then
          (d₂ * M - 2) * (if proj l₀ p₂.1 p₂.2 y ∈ B then (1 : ℤ) else 0) + 1
        else 0) ≤
        if proj l₀ p₀.1 p₀.2 y = l₀_plus then
          ∑ p ∈ ((univ : Finset { pt : P // pt ∈ l₀ }).erase p₂).erase p₀,
            (ψ p (proj l₀ p.1 p.2 y)) ^ 2
        else 0 := by
      intro y
      split_ifs with hy₁ hy₂
      · have hgy : g y = M := hsat.2 y hy₁ hy₂
        have halign := (mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd
          hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le g ψ hg_supp hg_bdd hψ y hy₂).2
        rw [hgy] at halign
        have hsq_sum : (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
            (ψ p (proj l₀ p.1 p.2 y)) ^ 2) = d₂ * M := by
          have h1 : M * ((∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
              (ψ p (proj l₀ p.1 p.2 y)) ^ 2) - d₂ * M) = 0 := by
            linear_combination halign
          rcases mul_eq_zero.mp h1 with hM0 | hsub
          · exact absurd hM0 (ne_of_gt hM_pos)
          · linarith
        rw [← sum_erase_add _ _ hp₀_mem] at hsq_sum
        have hp₀_val : (ψ p₀ (proj l₀ p₀.1 p₀.2 y)) ^ 2 = 1 := by
          rw [hy₁, hsat.1, one_pow]
        linarith
      · have hgy0 : g y = 0 := hg_supp y (fun hAB => hy₂ hAB.2)
        have hsum0 := hparseval.1 y
        rw [hgy0, mul_zero, ← sum_erase_add _ _ hp₀_mem, hy₁, hsat.1] at hsum0
        have h_nonneg : ∀ p ∈ ((univ : Finset { pt : P // pt ∈ l₀ }).erase p₂).erase p₀,
            0 ≤ (ψ p (proj l₀ p.1 p.2 y)) ^ 2 + ψ p (proj l₀ p.1 p.2 y) := by
          intro p _
          have h1 := int_mul_sub_one_nonneg (-ψ p (proj l₀ p.1 p.2 y))
          linarith
        have hsum_nonneg := sum_nonneg h_nonneg
        rw [sum_add_distrib] at hsum_nonneg
        linarith
      · rfl
    have h_sum_ineq := sum_le_sum fun y (_ : y ∈ univ) => h_pt_ineq y
    have h_lhs_eq :
        (∑ y : AffinePts l₀, if proj l₀ p₀.1 p₀.2 y = l₀_plus then
          (d₂ * M - 2) * (if proj l₀ p₂.1 p₂.2 y ∈ B then (1 : ℤ) else 0) + 1
        else 0) = (d₂ * M - 2) * (B.card : ℤ) + d₁ * d₂ := by
      have h1 : (∑ y : AffinePts l₀, if proj l₀ p₀.1 p₀.2 y = l₀_plus then
          (d₂ * M - 2) * (if proj l₀ p₂.1 p₂.2 y ∈ B then (1 : ℤ) else 0) + 1
        else 0) =
        (d₂ * M - 2) * lineSum p₀ (fun y => if proj l₀ p₂.1 p₂.2 y ∈ B then (1 : ℤ) else 0) l₀_plus +
          lineSum p₀ (fun y => if proj l₀ p₂.1 p₂.2 y ∈ (univ : Finset (Pencil l₀ p₂.1)) then (1 : ℤ) else 0) l₀_plus := by
        unfold lineSum
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        by_cases hy₁ : proj l₀ p₀.1 p₀.2 y = l₀_plus <;> simp [hy₁]
      rw [h1, lineSum_boole_mem_strip p₀ p₂ hp₀_ne_val B l₀_plus,
        lineSum_boole_mem_strip p₀ p₂ hp₀_ne_val univ l₀_plus, card_univ, card_pencil p₂.2, ← hd]
    have h_rhs_eq :
        (∑ y : AffinePts l₀, if proj l₀ p₀.1 p₀.2 y = l₀_plus then
          ∑ p ∈ ((univ : Finset { pt : P // pt ∈ l₀ }).erase p₂).erase p₀,
            (ψ p (proj l₀ p.1 p.2 y)) ^ 2
        else 0) =
        ∑ p ∈ ((univ : Finset { pt : P // pt ∈ l₀ }).erase p₂).erase p₀,
          ∑ l : Pencil l₀ p.1, (ψ p l) ^ 2 := by
      have h1 : ∀ y : AffinePts l₀,
          (if proj l₀ p₀.1 p₀.2 y = l₀_plus then
            ∑ p ∈ ((univ : Finset { pt : P // pt ∈ l₀ }).erase p₂).erase p₀,
              (ψ p (proj l₀ p.1 p.2 y)) ^ 2
          else 0) =
          ∑ p ∈ ((univ : Finset { pt : P // pt ∈ l₀ }).erase p₂).erase p₀,
            if proj l₀ p₀.1 p₀.2 y = l₀_plus then (ψ p (proj l₀ p.1 p.2 y)) ^ 2 else 0 := by
        intro y
        split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      have hp_ne_p₀ : p₀.1 ≠ p.1 := fun heq => (mem_erase.mp hp).1 (Subtype.ext heq.symm)
      have hmul := lineSum_mul_proj_left p₀ p hp_ne_p₀
        (fun _ => (1 : ℤ)) (fun l => (ψ p l) ^ 2) l₀_plus
      unfold lineSum at hmul
      simpa only [one_mul] using hmul
    rw [h_lhs_eq, h_rhs_eq] at h_sum_ineq
    have hp₀_sq_ge : 2 ≤ ∑ l : Pencil l₀ p₀.1, (ψ p₀ l) ^ 2 := by
      have hdvd_g : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p g l :=
        fun p hp l => ⟨ψ p l, hψ p hp l⟩
      have htot0 := (lineSum_eq_zero_of_subgrid_critical_strip_dvd
        hne A B hA_lt hB_gt M d₁ hB_lt g hg_supp hg_bdd hdvd_g).1
      have hψ_sum0 : (∑ l : Pencil l₀ p₀.1, ψ p₀ l) = 0 := by
        have h1 : d₁ * ∑ l : Pencil l₀ p₀.1, ψ p₀ l = 0 := by
          rw [mul_sum, ← sum_congr rfl fun l _ => hψ p₀ hp₀_ne l, sum_lineSum, htot0]
        exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hd₁_pos)
      rw [← sum_erase_add univ _ (mem_univ l₀_plus), hsat.1] at hψ_sum0
      have h_nonneg : ∀ l ∈ (univ : Finset (Pencil l₀ p₀.1)).erase l₀_plus,
          0 ≤ (ψ p₀ l) ^ 2 + ψ p₀ l := by
        intro l _
        have h1 := int_mul_sub_one_nonneg (-ψ p₀ l)
        linarith
      have hsum_nonneg := sum_nonneg h_nonneg
      rw [sum_add_distrib] at hsum_nonneg
      rw [← sum_erase_add univ _ (mem_univ l₀_plus), hsat.1, one_pow]
      linarith
    have h_carry_ge : 2 * (d₁ * d₂ - (B.card : ℤ) + 1) ≤
        ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (ψ p l) ^ 2 := by
      rw [← sum_erase_add _ _ hp₀_mem]
      nlinarith [hMB_eq]
    have h_energy_ge : 2 * d₁ * (d₁ * d₂ - (B.card : ℤ) + 1) ≤ d₂ * ∑ y : AffinePts l₀, (g y) ^ 2 := by
      rw [← hparseval.2]
      nlinarith
    exact ⟨hMB_eq, h_carry_ge, h_energy_ge⟩
  have hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l :=
    fun p hp l => ⟨φ p l, hφ p hp l⟩
  have hquant := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd x₀
  rcases hquant with h0 | hM | hnegM
  · exact absurd h0 hx₀
  · exact h_pos_case h φ hsupp hbdd hφ hM
  · have hφ_neg : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1,
        lineSum p (fun y => -h y) l = d₁ * (-φ p l) := by
      intro p hp l
      have h1 : lineSum p (fun y => -h y) l = -lineSum p h l := by
        unfold lineSum
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
      rw [h1, hφ p hp l]
      ring
    have hsupp_neg : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → (-h y) = 0 := by
      intro y hy
      rw [hsupp y hy, neg_zero]
    have hbdd_neg : ∀ y : AffinePts l₀, -M ≤ -h y ∧ -h y ≤ M :=
      fun y => ⟨by linarith [(hbdd y).2], by linarith [(hbdd y).1]⟩
    have h1 := h_pos_case (fun y => -h y) (fun p l => -φ p l)
      hsupp_neg hbdd_neg hφ_neg (by linarith)
    have hsq_φ : (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (-φ p l) ^ 2) =
        ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2 :=
      sum_congr rfl fun p _ => sum_congr rfl fun l _ => neg_sq (φ p l)
    have hsq_h : (∑ y : AffinePts l₀, (-h y) ^ 2) = ∑ y : AffinePts l₀, (h y) ^ 2 :=
      sum_congr rfl fun y _ => neg_sq (h y)
    rw [hsq_φ] at h1
    rw [hsq_h] at h1
    exact h1

/-- Critical Strip `d₂ * M * A.card < 2 * (d₁ * d₂ - B.card + 1)` Vanishing Theorem: Under the
hypotheses of `le_mul_sum_sq_of_subgrid_critical_strip_dvd`, if
`d₂ * M * A.card < 2 * (d₁ * d₂ - B.card + 1)`, then `h` is identically zero on `AffinePts l₀`. -/
theorem eq_zero_of_subgrid_critical_strip_dvd_of_mul_card_lt_two_mul {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (hA_lt_two : d₂ * M * (A.card : ℤ) < 2 * (d₁ * d₂ - (B.card : ℤ) + 1))
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    ∀ x : AffinePts l₀, h x = 0 := by
  classical
  let φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ :=
    fun p l => if hp : p ≠ p₂ then Classical.choose (hdvd p hp l) else 0
  have hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l := by
    intro p hp l
    dsimp only [φ]
    rw [dif_pos hp]
    exact Classical.choose_spec (hdvd p hp l)
  intro x₀
  by_contra hx₀
  have h_lo := le_mul_sum_sq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hB_le h φ hsupp hbdd hφ x₀ hx₀
  have hne_val : p₁.1 ≠ p₂.1 := fun heq => hne (Subtype.ext heq)
  let X := filter (fun y : AffinePts l₀ => proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) univ
  have hX_card : X.card = A.card * B.card := card_subgrid p₁ p₂ hne_val A B
  have h_up : (∑ y : AffinePts l₀, (h y) ^ 2) ≤ (A.card : ℤ) * (B.card : ℤ) * M ^ 2 := by
    have h_split : (∑ y : AffinePts l₀, (h y) ^ 2) = ∑ y ∈ X, (h y) ^ 2 := by
      rw [← sum_filter_add_sum_filter_not univ
        (fun y : AffinePts l₀ => proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B)]
      have h0 : (∑ y ∈ filter (fun y : AffinePts l₀ =>
          ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B)) univ, (h y) ^ 2) = 0 := by
        refine sum_eq_zero fun y hy => ?_
        rw [hsupp y (mem_filter.mp hy).2, sq, mul_zero]
      rw [h0, add_zero]
    rw [h_split]
    have h_pt : ∀ y ∈ X, (h y) ^ 2 ≤ M ^ 2 := by
      intro y _
      have hq := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
        hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd y
      rcases hq with h0 | hM | hnegM
      · rw [h0, sq, mul_zero]; positivity
      · rw [hM]
      · rw [hnegM, neg_sq]
    have hle := sum_le_sum h_pt
    rw [sum_const, nsmul_eq_mul, hX_card, Nat.cast_mul] at hle
    exact hle
  have h_up' : d₂ * (∑ y : AffinePts l₀, (h y) ^ 2) ≤ d₁ * (d₂ * M * (A.card : ℤ)) := by
    nlinarith [h_lo.1, h_up]
  nlinarith [h_lo.2.2, h_up']

/-- Unconditional Symmetric Critical Subgrid Vanishing Theorem: For ANY factorization `d₁ * d₂ = n`
with `1 < d₂` (`2 ≤ d₂`) and `0 < d₁`, if both strips `A ⊂ Pencil l₀ p₁` and `B ⊂ Pencil l₀ p₂` satisfy
`A.card < n`, `1 < B.card`, `M * A.card ≤ d₁`, and `M * B.card ≤ d₁` (`0 < M`), then ANY
`h : AffinePts l₀ → ℤ` supported on `A × B` with `-M ≤ h y ≤ M` and `d₁ ∣ lineSum p h l` for all
`p ≠ p₂` is identically zero on `AffinePts l₀` (with NO area restriction on `A.card * B.card`). -/
theorem eq_zero_of_symm_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_gt : 1 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hA_le : M * (A.card : ℤ) ≤ d₁) (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    ∀ x : AffinePts l₀, h x = 0 := by
  refine eq_zero_of_subgrid_critical_strip_dvd_of_mul_card_lt_two_mul
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos (by linarith) hd hB_le ?_ h hsupp hbdd hdvd
  nlinarith

/-- Divided Line-Sum Carry 3-Value Quantization (`φ p l ∈ {-1, 0, 1}`): If `B ⊂ Pencil l₀ p₂` is
nonempty (`0 < B.card`) with `M * B.card ≤ d₁` (`0 < M`), `h : AffinePts l₀ → ℤ` vanishes outside
`proj p₂ z ∈ B` with `-M ≤ h z ≤ M`, and `lineSum p h l = d₁ * φ p l` for `p ≠ p₂`, then
`φ p l = 0 ∨ φ p l = 1 ∨ φ p l = -1`. -/
theorem div_lineSum_eq_zero_or_abs_eq_one_of_strip_dvd {l₀ : L}
    {p p₂ : { pt : P // pt ∈ l₀ }} (hp : p ≠ p₂)
    (B : Finset (Pencil l₀ p₂.1)) (hB_pos : 0 < B.card)
    (M d₁ : ℤ) (hM_pos : 0 < M) (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ q : { pt : P // pt ∈ l₀ }, Pencil l₀ q.1 → ℤ)
    (hsupp_B : ∀ z : AffinePts l₀, proj l₀ p₂.1 p₂.2 z ∉ B → h z = 0)
    (hbdd : ∀ z : AffinePts l₀, -M ≤ h z ∧ h z ≤ M)
    (l : Pencil l₀ p.1) (hφ : lineSum p h l = d₁ * φ p l) :
    φ p l = 0 ∨ φ p l = 1 ∨ φ p l = -1 := by
  obtain ⟨b₀, hb₀⟩ := card_pos.mp hB_pos
  have hne : p.1 ≠ p₂.1 := fun heq => hp (Subtype.ext heq)
  let y := (gridEquiv p.2 p₂.2 hne).symm (l, b₀)
  have hy_p : proj l₀ p.1 p.2 y = l := by
    change (gridEquiv p.2 p₂.2 hne y).1 = l
    rw [Equiv.apply_symm_apply]
  have hy_p₂ : proj l₀ p₂.1 p₂.2 y = b₀ := by
    change (gridEquiv p.2 p₂.2 hne y).2 = b₀
    rw [Equiv.apply_symm_apply]
  have hyB : proj l₀ p₂.1 p₂.2 y ∈ B := hy_p₂ ▸ hb₀
  rcases lt_trichotomy (φ p l) 0 with hneg | hzero | hpos
  · right; right
    have hφ_neg : lineSum p (fun z => -h z) (proj l₀ p.1 p.2 y) = d₁ * (-φ p (proj l₀ p.1 p.2 y)) := by
      have h1 : lineSum p (fun z => -h z) l = -lineSum p h l := by
        unfold lineSum
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun z _ => ?_
        split_ifs <;> simp
      rw [hy_p, h1, hφ]
      ring
    have hsupp_neg : ∀ z : AffinePts l₀, proj l₀ p₂.1 p₂.2 z ∉ B → (-h z) = 0 := by
      intro z hz
      rw [hsupp_B z hz, neg_zero]
    have hsat := eq_one_and_eq_of_div_lineSum_pos hp B M d₁ hM_pos hB_le
      (fun z => -h z) (fun q l' => -φ q l') hsupp_neg (fun z => by linarith [(hbdd z).1])
      y hφ_neg hyB (by rw [hy_p]; omega)
    rw [hy_p] at hsat
    linarith [hsat.1]
  · exact Or.inl hzero
  · right; left
    have hsat := eq_one_and_eq_of_div_lineSum_pos hp B M d₁ hM_pos hB_le
      h φ hsupp_B (fun z => (hbdd z).2) y (by rw [hy_p]; exact hφ) hyB (by rw [hy_p]; omega)
    rw [hy_p] at hsat
    exact hsat.1

/-- Uniform Strip Line-Energy Identity: Under the hypotheses of
`mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd` with `0 < d₂`, every line `b ∈ B` has the
exact same `L^2` energy:
1. `d₂ * lineSum p₂ (fun y => (h y)^2) b = M * ∑ p ∈ univ.erase p₂, ∑ l, (φ p l)^2`, and
2. `d₁ * lineSum p₂ (fun y => (h y)^2) b = M * ∑ y, (h y)^2`. -/
theorem mul_lineSum_sq_eq_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    (b : Pencil l₀ p₂.1) (hb : b ∈ B) :
    d₂ * lineSum p₂ (fun y => (h y) ^ 2) b =
        M * ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2 ∧
      d₁ * lineSum p₂ (fun y => (h y) ^ 2) b =
        M * ∑ y : AffinePts l₀, (h y) ^ 2 := by
  have h_pt : ∀ y : AffinePts l₀,
      (if proj l₀ p₂.1 p₂.2 y = b then d₂ * (h y) ^ 2 else 0) =
        M * ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
          if proj l₀ p₂.1 p₂.2 y = b then (φ p (proj l₀ p.1 p.2 y)) ^ 2 else 0 := by
    intro y
    by_cases hy : proj l₀ p₂.1 p₂.2 y = b
    · simp only [hy, ↓reduceIte]
      have hyB : proj l₀ p₂.1 p₂.2 y ∈ B := hy ▸ hb
      exact ((mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd
        hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le h φ hsupp hbdd hφ y hyB).2).symm
    · simp [hy]
  have h_sum := sum_congr rfl fun y (_ : y ∈ univ) => h_pt y
  have h_lhs :
      (∑ y : AffinePts l₀, if proj l₀ p₂.1 p₂.2 y = b then d₂ * (h y) ^ 2 else 0) =
        d₂ * lineSum p₂ (fun y => (h y) ^ 2) b := by
    unfold lineSum
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  have h_rhs :
      (∑ y : AffinePts l₀, M * ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
        if proj l₀ p₂.1 p₂.2 y = b then (φ p (proj l₀ p.1 p.2 y)) ^ 2 else 0) =
        M * ∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2 := by
    rw [← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hp_ne : p₂.1 ≠ p.1 := fun heq => (mem_erase.mp hp).1 (Subtype.ext heq.symm)
    have hmul := lineSum_mul_proj_left p₂ p hp_ne
      (fun _ => (1 : ℤ)) (fun l => (φ p l) ^ 2) b
    unfold lineSum at hmul
    simpa only [one_mul] using hmul
  rw [h_lhs, h_rhs] at h_sum
  have hB_lt : M * ((B.card : ℤ) - 1) < d₁ := by linarith
  have hparseval := (sum_sq_div_lineSum_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ (ne_of_gt hd₁_pos) hd hB_lt h φ hsupp hbdd hφ).2
  have h2 : d₁ * lineSum p₂ (fun y => (h y) ^ 2) b = M * ∑ y : AffinePts l₀, (h y) ^ 2 := by
    have h_mul : d₂ * (d₁ * lineSum p₂ (fun y => (h y) ^ 2) b - M * ∑ y : AffinePts l₀, (h y) ^ 2) = 0 := by
      linear_combination d₁ * h_sum + M * hparseval
    rcases mul_eq_zero.mp h_mul with hd₂0 | hsub
    · exact absurd hd₂0 (ne_of_gt hd₂_pos)
    · linarith
  exact ⟨h_sum, h2⟩

/-- Strict Strip-Width Asymmetry & Transversal Lower Bound: If `h : AffinePts l₀ → ℤ` is supported
on `A × B` (`p₁ ≠ p₂`, `A.card < n`, `1 < B.card`) with `-M ≤ h y ≤ M`, `M * B.card ≤ d₁` (`0 < M`,
`0 < d₁`, `1 < d₂`, `d₁ * d₂ = n`), `d₁ ∣ lineSum p h l` for all `p ≠ p₂`, and `h x₀ ≠ 0` at some
point `x₀`, then:
1. `M * B.card = d₁`,
2. `2 * (d₁ * d₂ - B.card + 1) ≤ d₂ * M * A.card`,
3. `d₁ < M * A.card`, and
4. `B.card < A.card`. -/
theorem lt_mul_card_and_card_lt_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_gt : 1 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l)
    (x₀ : AffinePts l₀) (hx₀ : h x₀ ≠ 0) :
    M * (B.card : ℤ) = d₁ ∧
      2 * (d₁ * d₂ - (B.card : ℤ) + 1) ≤ d₂ * M * (A.card : ℤ) ∧
      d₁ < M * (A.card : ℤ) ∧
      B.card < A.card := by
  classical
  let φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ :=
    fun p l => if hp : p ≠ p₂ then Classical.choose (hdvd p hp l) else 0
  have hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l := by
    intro p hp l
    dsimp only [φ]
    rw [dif_pos hp]
    exact Classical.choose_spec (hdvd p hp l)
  have hMB_eq := (le_mul_sum_sq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos (by linarith) hd hB_le h φ hsupp hbdd hφ x₀ hx₀).1
  have h_two_le : 2 * (d₁ * d₂ - (B.card : ℤ) + 1) ≤ d₂ * M * (A.card : ℤ) := by
    by_contra! hlt
    exact hx₀ (eq_zero_of_subgrid_critical_strip_dvd_of_mul_card_lt_two_mul
      hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos (by linarith) hd hB_le hlt h hsupp hbdd hdvd x₀)
  have hd₁_lt : d₁ < M * (A.card : ℤ) := by
    by_contra! hle
    exact hx₀ (eq_zero_of_symm_subgrid_critical_strip_dvd
      hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd₂_gt hd hle hB_le h hsupp hbdd hdvd x₀)
  have hBA_lt : B.card < A.card := by
    have h1 : (B.card : ℤ) < (A.card : ℤ) := by nlinarith
    exact Nat.cast_lt.mp h1
  exact ⟨hMB_eq, h_two_le, hd₁_lt, hBA_lt⟩

/-- Exact Integrality & Quantized Energy Theorem: Under the hypotheses of
`le_mul_sum_sq_of_subgrid_critical_strip_dvd`, for every line `b ∈ B`, there exists an integer
`N : ℤ` (the number of points on `b` where `h y = M`) such that:
1. `lineSum p₂ (fun y => (h y)^2) b = 2 * M^2 * N`,
2. `(∑ p ∈ univ.erase p₂, ∑ l, (φ p l)^2) = 2 * d₂ * M * N`,
3. `(∑ y, (h y)^2) = 2 * d₁ * M * N`,
4. `d₁ * d₂ - B.card + 1 ≤ d₂ * M * N`, and
5. `2 * N ≤ A.card`. -/
theorem exists_mul_eq_and_le_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l)
    (x₀ : AffinePts l₀) (hx₀ : h x₀ ≠ 0)
    (b : Pencil l₀ p₂.1) (hb : b ∈ B) :
    ∃ N : ℤ,
      lineSum p₂ (fun y => (h y) ^ 2) b = 2 * M ^ 2 * N ∧
      (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2) =
        2 * d₂ * M * N ∧
      (∑ y : AffinePts l₀, (h y) ^ 2) = 2 * d₁ * M * N ∧
      d₁ * d₂ - (B.card : ℤ) + 1 ≤ d₂ * M * N ∧
      2 * N ≤ (A.card : ℤ) := by
  classical
  let N : ℤ := lineSum p₂ (fun y => if h y = M then (1 : ℤ) else 0) b
  refine ⟨N, ?_⟩
  have hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l :=
    fun p hp l => ⟨φ p l, hφ p hp l⟩
  have hB_lt : M * ((B.card : ℤ) - 1) < d₁ := by linarith
  have hline0 := (lineSum_eq_zero_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hB_lt h hsupp hbdd hdvd).2 b
  have h1 : lineSum p₂ (fun y => (h y) ^ 2) b = 2 * M ^ 2 * N := by
    have h_pt : ∀ y : AffinePts l₀,
        (if proj l₀ p₂.1 p₂.2 y = b then (h y) ^ 2 else 0) +
          M * (if proj l₀ p₂.1 p₂.2 y = b then h y else 0) =
        2 * M ^ 2 * (if proj l₀ p₂.1 p₂.2 y = b then (if h y = M then (1 : ℤ) else 0) else 0) := by
      intro y
      by_cases hy : proj l₀ p₂.1 p₂.2 y = b
      · simp only [hy, ↓reduceIte]
        have hq := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
          hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd y
        rcases hq with h0 | hM | hnegM
        · have hneM : h y ≠ M := by linarith
          rw [if_neg hneM, h0]; ring
        · rw [if_pos hM, hM]; ring
        · have hneM : h y ≠ M := by linarith
          rw [if_neg hneM, hnegM]; ring
      · simp [hy]
    have h_sum := sum_congr rfl fun y (_ : y ∈ univ) => h_pt y
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h_sum
    change lineSum p₂ (fun y => (h y) ^ 2) b + M * lineSum p₂ h b = 2 * M ^ 2 * N at h_sum
    rw [hline0, mul_zero, add_zero] at h_sum
    exact h_sum
  have hunif := mul_lineSum_sq_eq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hB_le h φ hsupp hbdd hφ b hb
  have h2 : (∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂, ∑ l : Pencil l₀ p.1, (φ p l) ^ 2) =
      2 * d₂ * M * N := by
    have h_mul : M * ((∑ p ∈ (univ : Finset { pt : P // pt ∈ l₀ }).erase p₂,
        ∑ l : Pencil l₀ p.1, (φ p l) ^ 2) - 2 * d₂ * M * N) = 0 := by
      linear_combination -hunif.1 + d₂ * h1
    rcases mul_eq_zero.mp h_mul with hM0 | hsub
    · exact absurd hM0 (ne_of_gt hM_pos)
    · linarith
  have h3 : (∑ y : AffinePts l₀, (h y) ^ 2) = 2 * d₁ * M * N := by
    have h_mul : M * ((∑ y : AffinePts l₀, (h y) ^ 2) - 2 * d₁ * M * N) = 0 := by
      linear_combination -hunif.2 + d₁ * h1
    rcases mul_eq_zero.mp h_mul with hM0 | hsub
    · exact absurd hM0 (ne_of_gt hM_pos)
    · linarith
  have hlo := (le_mul_sum_sq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hB_le h φ hsupp hbdd hφ x₀ hx₀).2.1
  have h4 : d₁ * d₂ - (B.card : ℤ) + 1 ≤ d₂ * M * N := by linarith [hlo, h2]
  have h5 : 2 * N ≤ (A.card : ℤ) := by
    have hne_val : p₂.1 ≠ p₁.1 := fun heq => hne (Subtype.ext heq.symm)
    have h_pt_le : ∀ y : AffinePts l₀,
        (if proj l₀ p₂.1 p₂.2 y = b then (h y) ^ 2 else 0) ≤
          M ^ 2 * (if proj l₀ p₂.1 p₂.2 y = b then
            (if proj l₀ p₁.1 p₁.2 y ∈ A then (1 : ℤ) else 0) else 0) := by
      intro y
      by_cases hy : proj l₀ p₂.1 p₂.2 y = b
      · simp only [hy, ↓reduceIte]
        by_cases hyA : proj l₀ p₁.1 p₁.2 y ∈ A
        · rw [if_pos hyA, mul_one]
          have hq := eq_zero_or_abs_eq_of_subgrid_critical_strip_dvd
            hne A B hA_lt hB_gt M d₁ hM_pos hB_le h hsupp hbdd hdvd y
          rcases hq with h0 | hM | hnegM
          · rw [h0, sq, mul_zero]; positivity
          · rw [hM]
          · rw [hnegM, neg_sq]
        · rw [if_neg hyA, mul_zero, hsupp y (fun hAB => hyA hAB.1), sq, mul_zero]
      · simp [hy]
    have h_sum_le := sum_le_sum fun y (_ : y ∈ univ) => h_pt_le y
    rw [← mul_sum] at h_sum_le
    change lineSum p₂ (fun y => (h y) ^ 2) b ≤
      M ^ 2 * lineSum p₂ (fun y => if proj l₀ p₁.1 p₁.2 y ∈ A then (1 : ℤ) else 0) b at h_sum_le
    rw [lineSum_boole_mem_strip p₂ p₁ hne_val A b, h1] at h_sum_le
    have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
    nlinarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Quantized Multiplicity Lower Bound (`B.card - q + 1 ≤ N` and `2 * (B.card - q + 1) ≤ A.card`):
Under the hypotheses of `exists_mul_eq_and_le_of_subgrid_critical_strip_dvd`, if
`B.card ≤ q * d₂ * M` for an integer `q : ℤ` (in particular, `q = 1` when `B.card ≤ d₂ * M`), then
every line `b ∈ B` has at least `B.card - q + 1` points with `h y = M`, and
`2 * (B.card - q + 1) ≤ A.card`. -/
theorem two_mul_sub_le_card_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ q : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (hB_q : (B.card : ℤ) ≤ q * (d₂ * M))
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l)
    (x₀ : AffinePts l₀) (hx₀ : h x₀ ≠ 0) :
    2 * ((B.card : ℤ) - q + 1) ≤ (A.card : ℤ) := by
  classical
  let φ : ∀ p : { pt : P // pt ∈ l₀ }, Pencil l₀ p.1 → ℤ :=
    fun p l => if hp : p ≠ p₂ then Classical.choose (hdvd p hp l) else 0
  have hφ : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, lineSum p h l = d₁ * φ p l := by
    intro p hp l
    dsimp only [φ]
    rw [dif_pos hp]
    exact Classical.choose_spec (hdvd p hp l)
  have hx₀B : proj l₀ p₂.1 p₂.2 x₀ ∈ B := by
    by_contra hxB
    exact hx₀ (hsupp x₀ (fun hAB => hxB hAB.2))
  have hMB_eq := (le_mul_sum_sq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hB_le h φ hsupp hbdd hφ x₀ hx₀).1
  obtain ⟨N, _, _, _, hN_lo, hN_hi⟩ := exists_mul_eq_and_le_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd₂_pos hd hB_le h φ hsupp hbdd hφ x₀ hx₀
    (proj l₀ p₂.1 p₂.2 x₀) hx₀B
  have h_diff_lt : (d₂ * M) * ((B.card : ℤ) - N) < (d₂ * M) * q := by
    nlinarith [hMB_eq, hN_lo, hB_q]
  have hd₂M_pos : 0 < d₂ * M := mul_pos hd₂_pos hM_pos
  have h_diff_le : (B.card : ℤ) - N ≤ q - 1 := by
    have hlt : (B.card : ℤ) - N < q := lt_of_mul_lt_mul_left h_diff_lt (le_of_lt hd₂M_pos)
    omega
  linarith

/-- Quantized Subgrid Strip Vanishing Corollary: Under the hypotheses of
`two_mul_sub_le_card_of_subgrid_critical_strip_dvd`, if `A.card < 2 * (B.card - q + 1)`, then `h`
is identically zero on `AffinePts l₀`. -/
theorem eq_zero_of_subgrid_critical_strip_dvd_of_card_lt_two_mul_sub {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ q : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁) (hd₂_pos : 0 < d₂)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (hB_q : (B.card : ℤ) ≤ q * (d₂ * M))
    (hA_lt_sub : (A.card : ℤ) < 2 * ((B.card : ℤ) - q + 1))
    (h : AffinePts l₀ → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hdvd : ∀ (p : { pt : P // pt ∈ l₀ }), p ≠ p₂ → ∀ l : Pencil l₀ p.1, d₁ ∣ lineSum p h l) :
    ∀ x : AffinePts l₀, h x = 0 := by
  intro x₀
  by_contra hx₀
  have hle := two_mul_sub_le_card_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ q hM_pos hd₁_pos hd₂_pos hd hB_le hB_q h hsupp hbdd hdvd x₀ hx₀
  linarith

/-- Pencil Carry-Balance & Evenness Theorem: Under the hypotheses of
`div_lineSum_eq_zero_or_abs_eq_one_of_strip_dvd` on a subgrid `A × B` (`A.card < n`, `1 < B.card`,
`0 < M`, `0 < d₁`, `M * B.card ≤ d₁`), for every pencil `p ≠ p₂`:
1. `(∑ l, φ p l) = 0`,
2. `(∑ l, (φ p l)^2) = 2 * ∑ l, (if φ p l = 1 then 1 else 0)`, and
3. `(∑ l, (φ p l)^2) = 2 * ∑ l, (if φ p l = -1 then 1 else 0)`. -/
theorem sum_sq_div_lineSum_eq_two_mul_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁)
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ q : { pt : P // pt ∈ l₀ }, Pencil l₀ q.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (q : { pt : P // pt ∈ l₀ }), q ≠ p₂ → ∀ l : Pencil l₀ q.1, lineSum q h l = d₁ * φ q l)
    (p : { pt : P // pt ∈ l₀ }) (hp : p ≠ p₂) :
    (∑ l : Pencil l₀ p.1, φ p l) = 0 ∧
      (∑ l : Pencil l₀ p.1, (φ p l) ^ 2) =
        2 * ∑ l : Pencil l₀ p.1, (if φ p l = 1 then (1 : ℤ) else 0) ∧
      (∑ l : Pencil l₀ p.1, (φ p l) ^ 2) =
        2 * ∑ l : Pencil l₀ p.1, (if φ p l = -1 then (1 : ℤ) else 0) := by
  have hdvd : ∀ (q : { pt : P // pt ∈ l₀ }), q ≠ p₂ → ∀ l : Pencil l₀ q.1, d₁ ∣ lineSum q h l :=
    fun q hq l => ⟨φ q l, hφ q hq l⟩
  have hB_lt : M * ((B.card : ℤ) - 1) < d₁ := by linarith
  have htot0 := (lineSum_eq_zero_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hB_lt h hsupp hbdd hdvd).1
  have hsum0 : (∑ l : Pencil l₀ p.1, φ p l) = 0 := by
    have h1 : d₁ * ∑ l : Pencil l₀ p.1, φ p l = 0 := by
      rw [mul_sum, ← sum_congr rfl fun l _ => hφ p hp l, sum_lineSum, htot0]
    exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt hd₁_pos)
  have hsupp_B : ∀ z : AffinePts l₀, proj l₀ p₂.1 p₂.2 z ∉ B → h z = 0 :=
    fun z hz => hsupp z (fun hAB => hz hAB.2)
  have hB_pos : 0 < B.card := by omega
  have h_pos_pt : ∀ l : Pencil l₀ p.1,
      (φ p l) ^ 2 + φ p l = 2 * (if φ p l = 1 then (1 : ℤ) else 0) := by
    intro l
    have hq := div_lineSum_eq_zero_or_abs_eq_one_of_strip_dvd
      hp B hB_pos M d₁ hM_pos hB_le h φ hsupp_B hbdd l (hφ p hp l)
    rcases hq with h0 | h1 | hneg1
    · rw [h0]; simp
    · rw [h1]; simp
    · rw [hneg1]; simp
  have h_neg_pt : ∀ l : Pencil l₀ p.1,
      (φ p l) ^ 2 - φ p l = 2 * (if φ p l = -1 then (1 : ℤ) else 0) := by
    intro l
    have hq := div_lineSum_eq_zero_or_abs_eq_one_of_strip_dvd
      hp B hB_pos M d₁ hM_pos hB_le h φ hsupp_B hbdd l (hφ p hp l)
    rcases hq with h0 | h1 | hneg1
    · rw [h0]; simp
    · rw [h1]; simp
    · rw [hneg1]; simp
  have h_pos_sum := sum_congr rfl fun l (_ : l ∈ univ) => h_pos_pt l
  rw [sum_add_distrib, hsum0, add_zero, ← mul_sum] at h_pos_sum
  have h_neg_sum := sum_congr rfl fun l (_ : l ∈ univ) => h_neg_pt l
  rw [sum_sub_distrib, hsum0, sub_zero, ← mul_sum] at h_neg_sum
  exact ⟨hsum0, h_pos_sum, h_neg_sum⟩

/-- Individual Pencil Carry Energy Upper Bound: Under the hypotheses of
`mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd`, for every pencil `p ≠ p₂` and every line
`b ∈ B`, `M^2 * ∑ l : Pencil l₀ p.1, (φ p l)^2 ≤ lineSum p₂ (fun y => (h y)^2) b`. -/
theorem mul_sq_sum_sq_div_lineSum_le_lineSum_sq_of_subgrid_critical_strip_dvd {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ q : { pt : P // pt ∈ l₀ }, Pencil l₀ q.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (q : { pt : P // pt ∈ l₀ }), q ≠ p₂ → ∀ l : Pencil l₀ q.1, lineSum q h l = d₁ * φ q l)
    (p : { pt : P // pt ∈ l₀ }) (hp : p ≠ p₂)
    (b : Pencil l₀ p₂.1) (hb : b ∈ B) :
    M ^ 2 * ∑ l : Pencil l₀ p.1, (φ p l) ^ 2 ≤ lineSum p₂ (fun y => (h y) ^ 2) b := by
  have hsupp_B : ∀ z : AffinePts l₀, proj l₀ p₂.1 p₂.2 z ∉ B → h z = 0 :=
    fun z hz => hsupp z (fun hAB => hz hAB.2)
  have hB_pos : 0 < B.card := by omega
  have h_pt : ∀ y : AffinePts l₀,
      M ^ 2 * (if proj l₀ p₂.1 p₂.2 y = b then (φ p (proj l₀ p.1 p.2 y)) ^ 2 else 0) ≤
        if proj l₀ p₂.1 p₂.2 y = b then (h y) ^ 2 else 0 := by
    intro y
    by_cases hy : proj l₀ p₂.1 p₂.2 y = b
    · simp only [hy, ↓reduceIte]
      have hyB : proj l₀ p₂.1 p₂.2 y ∈ B := hy ▸ hb
      have halign := (mul_div_lineSum_eq_mul_sq_of_subgrid_critical_strip_dvd
        hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le h φ hsupp hbdd hφ y hyB).1 p hp
      have hq := div_lineSum_eq_zero_or_abs_eq_one_of_strip_dvd
        hp B hB_pos M d₁ hM_pos hB_le h φ hsupp_B hbdd (proj l₀ p.1 p.2 y)
        (hφ p hp (proj l₀ p.1 p.2 y))
      rcases hq with h0 | h1 | hneg1
      · rw [h0]; simp [sq_nonneg]
      · rw [h1] at halign ⊢; nlinarith
      · rw [hneg1] at halign ⊢; nlinarith
    · simp [hy]
  have h_sum := sum_le_sum fun y (_ : y ∈ univ) => h_pt y
  rw [← mul_sum] at h_sum
  have hp_ne : p₂.1 ≠ p.1 := fun heq => hp (Subtype.ext heq.symm)
  have hmul := lineSum_mul_proj_left p₂ p hp_ne
    (fun _ => (1 : ℤ)) (fun l => (φ p l) ^ 2) b
  unfold lineSum at hmul
  simp only [one_mul] at hmul
  rw [hmul] at h_sum
  exact h_sum

/-- Individual Pencil Carry Multiplicity Bound (`∑ l, (φ p l)^2 ≤ 2 * N`): Under the hypotheses of
`exists_mul_eq_and_le_of_subgrid_critical_strip_dvd`, the uniform positive-point count `N` on `b ∈ B`
bounds the carry energy and `±1`-carry counts of every pencil `p ≠ p₂`:
1. `∑ l : Pencil l₀ p.1, (φ p l)^2 ≤ 2 * N`,
2. `∑ l : Pencil l₀ p.1, (if φ p l = 1 then 1 else 0) ≤ N`, and
3. `∑ l : Pencil l₀ p.1, (if φ p l = -1 then 1 else 0) ≤ N`. -/
theorem sum_sq_div_lineSum_le_of_lineSum_sq_eq {l₀ : L}
    {p₁ p₂ : { pt : P // pt ∈ l₀ }} (hne : p₁ ≠ p₂)
    (A : Finset (Pencil l₀ p₁.1)) (B : Finset (Pencil l₀ p₂.1))
    (hA_lt : A.card < ProjectivePlane.order P L) (hB_gt : 1 < B.card)
    (M d₁ d₂ N : ℤ) (hM_pos : 0 < M) (hd₁_pos : 0 < d₁)
    (hd : d₁ * d₂ = (ProjectivePlane.order P L : ℤ))
    (hB_le : M * (B.card : ℤ) ≤ d₁)
    (h : AffinePts l₀ → ℤ)
    (φ : ∀ q : { pt : P // pt ∈ l₀ }, Pencil l₀ q.1 → ℤ)
    (hsupp : ∀ y : AffinePts l₀, ¬(proj l₀ p₁.1 p₁.2 y ∈ A ∧ proj l₀ p₂.1 p₂.2 y ∈ B) → h y = 0)
    (hbdd : ∀ y : AffinePts l₀, -M ≤ h y ∧ h y ≤ M)
    (hφ : ∀ (q : { pt : P // pt ∈ l₀ }), q ≠ p₂ → ∀ l : Pencil l₀ q.1, lineSum q h l = d₁ * φ q l)
    (b : Pencil l₀ p₂.1) (hb : b ∈ B)
    (hb_eq : lineSum p₂ (fun y => (h y) ^ 2) b = 2 * M ^ 2 * N)
    (p : { pt : P // pt ∈ l₀ }) (hp : p ≠ p₂) :
    (∑ l : Pencil l₀ p.1, (φ p l) ^ 2) ≤ 2 * N ∧
      (∑ l : Pencil l₀ p.1, (if φ p l = 1 then (1 : ℤ) else 0)) ≤ N ∧
      (∑ l : Pencil l₀ p.1, (if φ p l = -1 then (1 : ℤ) else 0)) ≤ N := by
  have h1 := mul_sq_sum_sq_div_lineSum_le_lineSum_sq_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ d₂ hM_pos hd₁_pos hd hB_le h φ hsupp hbdd hφ p hp b hb
  rw [hb_eq] at h1
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
  have hsq_le : (∑ l : Pencil l₀ p.1, (φ p l) ^ 2) ≤ 2 * N := by nlinarith
  have hbal := sum_sq_div_lineSum_eq_two_mul_of_subgrid_critical_strip_dvd
    hne A B hA_lt hB_gt M d₁ hM_pos hd₁_pos hB_le h φ hsupp hbdd hφ p hp
  refine ⟨hsq_le, by linarith [hbal.2.1], by linarith [hbal.2.2]⟩

end Erdos723
