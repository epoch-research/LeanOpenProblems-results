import FormalConjecturesUtil
import Submission.LowerBound

/-!
# Erdős Problem 107: Weak $n$-Gons and General-$x$-Position Reduction

This file proves two foundational geometric reductions in $\mathbb{R}^2$ for the Erdős-Szekeres
theorem (Erdős Problem 107):
1. `exists_strictX_of_nonTrilinear`: any finite non-trilinear point set in $\mathbb{R}^2$ can be
   mapped by an invertible linear shear transformation to a point set of the same cardinality
   with distinct $x$-coordinates, preserving `NonTrilinear` and reflecting `HasConvexNGon n`.
2. `hasConvexNGon_of_weakNGon`: any weak $n$-gon (an $r$-cap and an $s$-cup sharing both endpoints
   with $r, s \ge 2$ and $r + s = n + 2$) in a point set forms the vertices of a convex $n$-gon
   (`HasConvexNGon n`).
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107

/- ### Part 1: Shear Transformation and General-X-Position Reduction -/

/-- The horizontal shear map `(x, y) ↦ (x + c y, y)` on `ℝ²`. -/
noncomputable def shearFun (c : ℝ) (p : ℝ²) : ℝ² :=
  !₂[p 0 + c * p 1, p 1]

@[simp]
lemma shearFun_zero (c : ℝ) (p : ℝ²) : shearFun c p 0 = p 0 + c * p 1 := rfl

@[simp]
lemma shearFun_one (c : ℝ) (p : ℝ²) : shearFun c p 1 = p 1 := rfl

/-- The invertible linear equivalence `shear c : ℝ² ≃ₗ[ℝ] ℝ²` given by `(x, y) ↦ (x + c y, y)`
with inverse `(x, y) ↦ (x - c y, y)`. -/
noncomputable def shear (c : ℝ) : ℝ² ≃ₗ[ℝ] ℝ² where
  toFun := shearFun c
  map_add' p q := by
    ext i
    fin_cases i
    · change (p 0 + q 0) + c * (p 1 + q 1) = (p 0 + c * p 1) + (q 0 + c * q 1)
      ring
    · rfl
  map_smul' r p := by
    ext i
    fin_cases i
    · change r * p 0 + c * (r * p 1) = r * (p 0 + c * p 1)
      ring
    · rfl
  invFun := shearFun (-c)
  left_inv p := by
    ext i
    fin_cases i
    · change (p 0 + c * p 1) + (-c) * p 1 = p 0
      ring
    · rfl
  right_inv q := by
    ext i
    fin_cases i
    · change (q 0 + (-c) * q 1) + c * q 1 = q 0
      ring
    · rfl

@[simp]
lemma shear_apply_zero (c : ℝ) (p : ℝ²) : shear c p 0 = p 0 + c * p 1 := rfl

@[simp]
lemma shear_apply_one (c : ℝ) (p : ℝ²) : shear c p 1 = p 1 := rfl

/-- A linear equivalence on `ℝ²` preserves collinearity of triples. -/
lemma collinear_triple_map (e : ℝ² ≃ₗ[ℝ] ℝ²) {x y z : ℝ²}
    (h : Collinear ℝ ({x, y, z} : Set ℝ²)) :
    Collinear ℝ ({e x, e y, e z} : Set ℝ²) := by
  rw [collinear_iff_of_mem (Set.mem_insert x {y, z})] at h
  rw [collinear_iff_of_mem (Set.mem_insert (e x) {e y, e z})]
  rcases h with ⟨v, hv⟩
  refine ⟨e v, ?_⟩
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · obtain ⟨r, hr⟩ := hv x (by simp)
    refine ⟨r, ?_⟩
    simpa [map_add, map_smul] using congr_arg e hr
  · obtain ⟨r, hr⟩ := hv y (by simp)
    refine ⟨r, ?_⟩
    simpa [map_add, map_smul] using congr_arg e hr
  · obtain ⟨r, hr⟩ := hv z (by simp)
    refine ⟨r, ?_⟩
    simpa [map_add, map_smul] using congr_arg e hr

/-- A linear equivalence on `ℝ²` preserves `NonTrilinear`. -/
lemma nonTrilinear_image_linearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) {pts : Finset ℝ²}
    (h : NonTrilinear (pts : Set ℝ²)) :
    NonTrilinear ((pts.image e : Finset ℝ²) : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz hcol
  simp only [Finset.mem_coe, Finset.mem_image] at hx hy hz
  rcases hx with ⟨x₀, hx₀, rfl⟩
  rcases hy with ⟨y₀, hy₀, rfl⟩
  rcases hz with ⟨z₀, hz₀, rfl⟩
  have hxy₀ : x₀ ≠ y₀ := fun hEq => hxy (congr_arg e hEq)
  have hyz₀ : y₀ ≠ z₀ := fun hEq => hyz (congr_arg e hEq)
  have hxz₀ : x₀ ≠ z₀ := fun hEq => hxz (congr_arg e hEq)
  apply h hx₀ hy₀ hz₀ hxy₀ hyz₀ hxz₀
  have hcol' := collinear_triple_map e.symm hcol
  simpa using hcol'

/-- A linear equivalence on `ℝ²` preserves membership in the convex hull. -/
lemma mem_convexHull_map (e : ℝ² ≃ₗ[ℝ] ℝ²) {s : Set ℝ²} {a : ℝ²}
    (ha : a ∈ convexHull ℝ s) :
    e a ∈ convexHull ℝ (e '' s) := by
  rw [mem_convexHull_iff] at ha ⊢
  intro t ht hconv
  have hsub : s ⊆ e ⁻¹' t := by
    intro x hx
    exact ht (Set.mem_image_of_mem e hx)
  have hconv_pre : Convex ℝ (e ⁻¹' t) := by
    intro x hx y hy u v hu hv huv
    simp only [Set.mem_preimage, map_add, map_smul]
    exact hconv hx hy hu hv huv
  exact ha (e ⁻¹' t) hsub hconv_pre

/-- A linear equivalence on `ℝ²` preserves `ConvexIndep`. -/
lemma convexIndep_image_linearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) {S : Finset ℝ²}
    (hS : ConvexIndep (S : Set ℝ²)) :
    ConvexIndep ((S.image e : Finset ℝ²) : Set ℝ²) := by
  intro a ha hmem
  simp only [Finset.mem_coe, Finset.mem_image] at ha
  rcases ha with ⟨a₀, ha₀, rfl⟩
  have hmem' := mem_convexHull_map e.symm hmem
  simp only [LinearEquiv.symm_apply_apply] at hmem'
  have hsub : e.symm '' (((S.image e : Finset ℝ²) : Set ℝ²) \ {e a₀}) ⊆ (S : Set ℝ²) \ {a₀} := by
    rintro x ⟨y, ⟨hyS, hye⟩, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_image] at hyS
    rcases hyS with ⟨x₀, hx₀, rfl⟩
    simp only [LinearEquiv.symm_apply_apply, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    refine ⟨hx₀, ?_⟩
    rintro rfl
    exact hye rfl
  exact hS a₀ ha₀ (convexHull_mono hsub hmem')

/-- A linear equivalence on `ℝ²` preserves `HasConvexNGon n`. -/
lemma hasConvexNGon_image_linearEquiv (e : ℝ² ≃ₗ[ℝ] ℝ²) {n : ℕ} {pts : Finset ℝ²}
    (h : HasConvexNGon n (pts : Set ℝ²)) :
    HasConvexNGon n ((pts.image e : Finset ℝ²) : Set ℝ²) := by
  rcases h with ⟨S, hScard, hSsub, hSconv⟩
  refine ⟨S.image e, ?_, ?_, convexIndep_image_linearEquiv e hSconv⟩
  · exact Finset.card_image_of_injective S e.injective ▸ hScard
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_image] at hx ⊢
    rcases hx with ⟨x₀, hx₀, rfl⟩
    exact ⟨x₀, hSsub hx₀, rfl⟩

/-- The finite set of forbidden shear parameters `c` for which two distinct points in `pts`
could share the same first coordinate after `shear c`. -/
noncomputable def badSlopes (pts : Finset ℝ²) : Finset ℝ :=
  pts.biUnion (fun p => pts.image (fun q => (q 0 - p 0) / (p 1 - q 1)))

lemma strictX_shear_of_notMem_badSlopes {pts : Finset ℝ²} {c : ℝ}
    (hc : c ∉ badSlopes pts) :
    ∀ p ∈ pts.image (shear c), ∀ q ∈ pts.image (shear c), p ≠ q → p 0 ≠ q 0 := by
  intro p hp q hq hpq hEq0
  simp only [Finset.mem_image] at hp hq
  rcases hp with ⟨p₀, hp₀, rfl⟩
  rcases hq with ⟨q₀, hq₀, rfl⟩
  simp only [shear_apply_zero] at hEq0
  by_cases h1 : p₀ 1 = q₀ 1
  · rw [h1] at hEq0
    have h0 : p₀ 0 = q₀ 0 := by linarith
    apply hpq
    congr 1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hsub : p₀ 1 - q₀ 1 ≠ 0 := sub_ne_zero.mpr h1
    have hc_eq : c = (q₀ 0 - p₀ 0) / (p₀ 1 - q₀ 1) := by
      rw [eq_div_iff hsub]
      linarith
    apply hc
    simp only [badSlopes, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨p₀, hp₀, q₀, hq₀, hc_eq.symm⟩

/-- **Shear / General-X-Position Reduction**:
For any finite non-trilinear set `pts` in `ℝ²`, there exists a finite set `pts'` of the same
cardinality with `NonTrilinear`, distinct `x`-coordinates, and such that `HasConvexNGon n pts'`
implies `HasConvexNGon n pts`. -/
theorem exists_strictX_of_nonTrilinear (n : ℕ) (pts : Finset ℝ²)
    (hnt : NonTrilinear (pts : Set ℝ²)) :
    ∃ pts' : Finset ℝ²,
      pts'.card = pts.card ∧
      NonTrilinear (pts' : Set ℝ²) ∧
      (∀ p ∈ pts', ∀ q ∈ pts', p ≠ q → p 0 ≠ q 0) ∧
      (HasConvexNGon n (pts' : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²)) := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (badSlopes pts)
  let pts' := pts.image (shear c)
  refine ⟨pts', ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injective pts (shear c).injective
  · exact nonTrilinear_image_linearEquiv (shear c) hnt
  · exact strictX_shear_of_notMem_badSlopes hc
  · intro hngon
    have hngon' := hasConvexNGon_image_linearEquiv (shear c).symm hngon
    have himg : pts'.image (shear c).symm = pts := by
      ext x
      simp only [pts', Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨x₀, hx₀, rfl⟩, rfl⟩
        rwa [(shear c).symm_apply_apply]
      · intro hx
        exact ⟨shear c x, ⟨x, hx, rfl⟩, (shear c).symm_apply_apply x⟩
    rwa [himg] at hngon'

/- ### Part 2: Cap and Cup Chains, Concavity/Convexity Lemmas, and Weak `n`-Gons -/

/-- If `a 0 < b 0` and the 2D cross product of `(a, b, c)` vanishes, then `{a, b, c}` is collinear. -/
lemma collinear_of_cross_eq_zero {a b c : ℝ²} (hab : a 0 < b 0)
    (hcross : (b 0 - a 0) * (c 1 - b 1) - (b 1 - a 1) * (c 0 - b 0) = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  rw [collinear_iff_of_mem (Set.mem_insert a {b, c})]
  have hba : b 0 - a 0 ≠ 0 := by linarith
  refine ⟨!₂[b 0 - a 0, b 1 - a 1], ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hxa | hxb | hxc
  · rw [hxa]
    refine ⟨0, ?_⟩
    ext i
    fin_cases i <;> simp
  · rw [hxb]
    refine ⟨1, ?_⟩
    ext i
    fin_cases i
    · change b 0 = 1 * (b 0 - a 0) + a 0
      ring
    · change b 1 = 1 * (b 1 - a 1) + a 1
      ring
  · rw [hxc]
    refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i
    · change c 0 = (c 0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0
      rw [div_mul_cancel₀ _ hba]
      ring
    · change c 1 = (c 0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1
      rw [eq_comm, div_mul_eq_mul_div, div_add' _ _ _ hba, div_eq_iff hba]
      linarith

/-- Any three points in a `NonTrilinear` set with `a 0 < b 0 < c 0` form either a 3-cap or a 3-cup. -/
lemma isCap3_or_isCup3_of_nonTrilinear {pts : Set ℝ²} (hnt : NonTrilinear pts)
    {a b c : ℝ²} (ha : a ∈ pts) (hb : b ∈ pts) (hc : c ∈ pts)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    IsCap3 a b c ∨ IsCup3 a b c := by
  have hab_ne : a ≠ b := fun h => by subst h; linarith
  have hbc_ne : b ≠ c := fun h => by subst h; linarith
  have hac_ne : a ≠ c := fun h => by subst h; linarith
  have hnotcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := hnt ha hb hc hab_ne hbc_ne hac_ne
  have hne : (b 0 - a 0) * (c 1 - b 1) - (b 1 - a 1) * (c 0 - b 0) ≠ 0 := by
    intro h0
    exact hnotcol (collinear_of_cross_eq_zero hab h0)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    unfold IsCap3
    linarith
  · right
    unfold IsCup3
    linarith

/-- Four-point transitivity for 3-caps: if `a 0 < b 0 < c 0 < d 0`, `IsCap3 a b c`, and `IsCap3 b c d`,
then both `IsCap3 a b d` and `IsCap3 a c d` hold. -/
lemma isCap3_trans {a b c d : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h1 : IsCap3 a b c) (h2 : IsCap3 b c d) :
    IsCap3 a b d ∧ IsCap3 a c d := by
  unfold IsCap3 at h1 h2 ⊢
  have hdx1 : 0 < b 0 - a 0 := by linarith
  have hdx2 : 0 < c 0 - b 0 := by linarith
  have hdx3 : 0 < d 0 - c 0 := by linarith
  have hm1 := mul_lt_mul_of_pos_right h1 hdx3
  have hm2 := mul_lt_mul_of_pos_left h2 hdx1
  have h3 : (b 0 - a 0) * (d 1 - c 1) < (b 1 - a 1) * (d 0 - c 0) := by
    nlinarith
  constructor <;> linarith

/-- Four-point transitivity for 3-cups: if `a 0 < b 0 < c 0 < d 0`, `IsCup3 a b c`, and `IsCup3 b c d`,
then both `IsCup3 a b d` and `IsCup3 a c d` hold. -/
lemma isCup3_trans {a b c d : ℝ²} (hab : a 0 < b 0) (hbc : b 0 < c 0) (hcd : c 0 < d 0)
    (h1 : IsCup3 a b c) (h2 : IsCup3 b c d) :
    IsCup3 a b d ∧ IsCup3 a c d := by
  unfold IsCup3 at h1 h2 ⊢
  have hdx1 : 0 < b 0 - a 0 := by linarith
  have hdx2 : 0 < c 0 - b 0 := by linarith
  have hdx3 : 0 < d 0 - c 0 := by linarith
  have hm1 := mul_lt_mul_of_pos_right h1 hdx3
  have hm2 := mul_lt_mul_of_pos_left h2 hdx1
  have h3 : (b 1 - a 1) * (d 0 - c 0) < (b 0 - a 0) * (d 1 - c 1) := by
    nlinarith
  constructor <;> linarith

/-- A sequence `p : Fin r → ℝ²` is an `r`-cap chain if its `x`-coordinates are strictly increasing
and every consecutive triple forms a 3-cap (`IsCap3`). -/
def IsCapChain {r : ℕ} (p : Fin r → ℝ²) : Prop :=
  StrictMono (fun i : Fin r => p i 0) ∧
    ∀ (i : ℕ) (hi : i + 2 < r),
      IsCap3 (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩)

/-- A sequence `q : Fin s → ℝ²` is an `s`-cup chain if its `x`-coordinates are strictly increasing
and every consecutive triple forms a 3-cup (`IsCup3`). -/
def IsCupChain {s : ℕ} (q : Fin s → ℝ²) : Prop :=
  StrictMono (fun i : Fin s => q i 0) ∧
    ∀ (i : ℕ) (hi : i + 2 < s),
      IsCup3 (q ⟨i, by omega⟩) (q ⟨i + 1, by omega⟩) (q ⟨i + 2, by omega⟩)

lemma IsCapChain.injective {r : ℕ} {p : Fin r → ℝ²} (hp : IsCapChain p) :
    Function.Injective p := by
  intro i j hij
  exact hp.1.injective (congr_arg (fun z : ℝ² => z 0) hij)

lemma IsCupChain.injective {s : ℕ} {q : Fin s → ℝ²} (hq : IsCupChain q) :
    Function.Injective q := by
  intro i j hij
  exact hq.1.injective (congr_arg (fun z : ℝ² => z 0) hij)

private lemma isCapChain_step_right {r : ℕ} {p : Fin r → ℝ²} (hp : IsCapChain p) :
    ∀ (d i : ℕ) (h : i + 2 + d < r),
      IsCap3 (p ⟨i, by omega⟩) (p ⟨i + 1 + d, by omega⟩) (p ⟨i + 2 + d, by omega⟩)
  | 0, i, h => hp.2 i (by omega)
  | d + 1, i, h => by
    have ih := isCapChain_step_right hp d i (by omega)
    have hcon := hp.2 (i + 1 + d) (by omega)
    have hlt1 : p ⟨i, by omega⟩ 0 < p ⟨i + 1 + d, by omega⟩ 0 :=
      hp.1 (Fin.mk_lt_mk.mpr (by omega))
    have hlt2 : p ⟨i + 1 + d, by omega⟩ 0 < p ⟨i + 2 + d, by omega⟩ 0 :=
      hp.1 (Fin.mk_lt_mk.mpr (by omega))
    have hlt3 : p ⟨i + 2 + d, by omega⟩ 0 < p ⟨i + 2 + (d + 1), by omega⟩ 0 :=
      hp.1 (Fin.mk_lt_mk.mpr (by omega))
    have hcon' : IsCap3 (p ⟨i + 1 + d, by omega⟩) (p ⟨i + 2 + d, by omega⟩)
        (p ⟨i + 2 + (d + 1), by omega⟩) := by
      have hEq : (⟨i + 2 + (d + 1), by omega⟩ : Fin r) = ⟨i + 1 + d + 2, by omega⟩ := by
        ext; dsimp; omega
      have hEq2 : (⟨i + 2 + d, by omega⟩ : Fin r) = ⟨i + 1 + d + 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hEq, hEq2]
      exact hcon
    have h_step := (isCap3_trans hlt1 hlt2 hlt3 ih hcon').2
    convert h_step using 2; congr 1; omega

private lemma isCapChain_step_far {r : ℕ} {p : Fin r → ℝ²} (hp : IsCapChain p) :
    ∀ (d i j : ℕ) (hij : i < j) (h : j + 1 + d < r),
      IsCap3 (p ⟨i, by omega⟩) (p ⟨j, by omega⟩) (p ⟨j + 1 + d, by omega⟩)
  | 0, i, j, hij, h => by
    have h1 := isCapChain_step_right hp (j - i - 1) i (by omega)
    convert h1 using 2 <;> (congr 1; omega)
  | d + 1, i, j, hij, h => by
    have ih := isCapChain_step_far hp d i j hij (by omega)
    have hright := isCapChain_step_right hp d j (by omega)
    have hlt1 : p ⟨i, by omega⟩ 0 < p ⟨j, by omega⟩ 0 :=
      hp.1 (Fin.mk_lt_mk.mpr (by omega))
    have hlt2 : p ⟨j, by omega⟩ 0 < p ⟨j + 1 + d, by omega⟩ 0 :=
      hp.1 (Fin.mk_lt_mk.mpr (by omega))
    have hlt3 : p ⟨j + 1 + d, by omega⟩ 0 < p ⟨j + 2 + d, by omega⟩ 0 :=
      hp.1 (Fin.mk_lt_mk.mpr (by omega))
    have h_step := (isCap3_trans hlt1 hlt2 hlt3 ih hright).1
    convert h_step using 2; congr 1; omega

/-- **Cap Concavity / Chord Lemma**:
In any `r`-cap chain `p`, every ordered triple `i < j < k` forms a 3-cap (`IsCap3 (p i) (p j) (p k)`). -/
theorem isCap3_of_isCapChain {r : ℕ} {p : Fin r → ℝ²} (hp : IsCapChain p)
    {i j k : Fin r} (hij : i < j) (hjk : j < k) :
    IsCap3 (p i) (p j) (p k) := by
  have h := isCapChain_step_far hp (k.val - j.val - 1) i.val j.val hij (by omega)
  convert h using 2; ext; simp; omega

private lemma isCupChain_step_right {s : ℕ} {q : Fin s → ℝ²} (hq : IsCupChain q) :
    ∀ (d i : ℕ) (h : i + 2 + d < s),
      IsCup3 (q ⟨i, by omega⟩) (q ⟨i + 1 + d, by omega⟩) (q ⟨i + 2 + d, by omega⟩)
  | 0, i, h => hq.2 i (by omega)
  | d + 1, i, h => by
    have ih := isCupChain_step_right hq d i (by omega)
    have hcon := hq.2 (i + 1 + d) (by omega)
    have hlt1 : q ⟨i, by omega⟩ 0 < q ⟨i + 1 + d, by omega⟩ 0 :=
      hq.1 (Fin.mk_lt_mk.mpr (by omega))
    have hlt2 : q ⟨i + 1 + d, by omega⟩ 0 < q ⟨i + 2 + d, by omega⟩ 0 :=
      hq.1 (Fin.mk_lt_mk.mpr (by omega))
    have hlt3 : q ⟨i + 2 + d, by omega⟩ 0 < q ⟨i + 2 + (d + 1), by omega⟩ 0 :=
      hq.1 (Fin.mk_lt_mk.mpr (by omega))
    have hcon' : IsCup3 (q ⟨i + 1 + d, by omega⟩) (q ⟨i + 2 + d, by omega⟩)
        (q ⟨i + 2 + (d + 1), by omega⟩) := by
      have hEq : (⟨i + 2 + (d + 1), by omega⟩ : Fin s) = ⟨i + 1 + d + 2, by omega⟩ := by
        ext; dsimp; omega
      have hEq2 : (⟨i + 2 + d, by omega⟩ : Fin s) = ⟨i + 1 + d + 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hEq, hEq2]
      exact hcon
    have h_step := (isCup3_trans hlt1 hlt2 hlt3 ih hcon').2
    convert h_step using 2; congr 1; omega

private lemma isCupChain_step_far {s : ℕ} {q : Fin s → ℝ²} (hq : IsCupChain q) :
    ∀ (d i j : ℕ) (hij : i < j) (h : j + 1 + d < s),
      IsCup3 (q ⟨i, by omega⟩) (q ⟨j, by omega⟩) (q ⟨j + 1 + d, by omega⟩)
  | 0, i, j, hij, h => by
    have h1 := isCupChain_step_right hq (j - i - 1) i (by omega)
    convert h1 using 2 <;> (congr 1; omega)
  | d + 1, i, j, hij, h => by
    have ih := isCupChain_step_far hq d i j hij (by omega)
    have hright := isCupChain_step_right hq d j (by omega)
    have hlt1 : q ⟨i, by omega⟩ 0 < q ⟨j, by omega⟩ 0 :=
      hq.1 (Fin.mk_lt_mk.mpr (by omega))
    have hlt2 : q ⟨j, by omega⟩ 0 < q ⟨j + 1 + d, by omega⟩ 0 :=
      hq.1 (Fin.mk_lt_mk.mpr (by omega))
    have hlt3 : q ⟨j + 1 + d, by omega⟩ 0 < q ⟨j + 2 + d, by omega⟩ 0 :=
      hq.1 (Fin.mk_lt_mk.mpr (by omega))
    have h_step := (isCup3_trans hlt1 hlt2 hlt3 ih hright).1
    convert h_step using 2; congr 1; omega

/-- **Cup Convexity / Chord Lemma**:
In any `s`-cup chain `q`, every ordered triple `i < j < k` forms a 3-cup (`IsCup3 (q i) (q j) (q k)`). -/
theorem isCup3_of_isCupChain {s : ℕ} {q : Fin s → ℝ²} (hq : IsCupChain q)
    {i j k : Fin s} (hij : i < j) (hjk : j < k) :
    IsCup3 (q i) (q j) (q k) := by
  have h := isCupChain_step_far hq (k.val - j.val - 1) i.val j.val hij (by omega)
  convert h using 2; ext; simp; omega

/-- In any cap chain `p`, consecutive slopes are strictly decreasing. -/
lemma slope_strictAnti_of_isCapChain {r : ℕ} {p : Fin r → ℝ²} (hp : IsCapChain p)
    {i j : ℕ} (hij : i < j) (hj : j + 1 < r) :
    (p ⟨j + 1, hj⟩ 1 - p ⟨j, by omega⟩ 1) / (p ⟨j + 1, hj⟩ 0 - p ⟨j, by omega⟩ 0) <
      (p ⟨i + 1, by omega⟩ 1 - p ⟨i, by omega⟩ 1) / (p ⟨i + 1, by omega⟩ 0 - p ⟨i, by omega⟩ 0) := by
  have hdx_i : 0 < p ⟨i + 1, by omega⟩ 0 - p ⟨i, by omega⟩ 0 := by
    linarith [hp.1 (show (⟨i, by omega⟩ : Fin r) < ⟨i + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))]
  have hdx_j : 0 < p ⟨j + 1, hj⟩ 0 - p ⟨j, by omega⟩ 0 := by
    linarith [hp.1 (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from Fin.mk_lt_mk.mpr (by omega))]
  rw [div_lt_div_iff₀ hdx_j hdx_i]
  rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with hEq | hlt
  · subst hEq
    have hcap := isCap3_of_isCapChain hp
      (show (⟨i, by omega⟩ : Fin r) < ⟨i + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      (show (⟨i + 1, by omega⟩ : Fin r) < ⟨i + 1 + 1, hj⟩ from Fin.mk_lt_mk.mpr (by omega))
    unfold IsCap3 at hcap
    linarith
  · have hcap1 := isCap3_of_isCapChain hp
      (show (⟨i, by omega⟩ : Fin r) < ⟨i + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      (show (⟨i + 1, by omega⟩ : Fin r) < ⟨j, by omega⟩ from Fin.mk_lt_mk.mpr hlt)
    have hcap2 := isCap3_of_isCapChain hp
      (show (⟨i + 1, by omega⟩ : Fin r) < ⟨j, by omega⟩ from Fin.mk_lt_mk.mpr hlt)
      (show (⟨j, by omega⟩ : Fin r) < ⟨j + 1, hj⟩ from Fin.mk_lt_mk.mpr (by omega))
    unfold IsCap3 at hcap1 hcap2
    have hdx_m : 0 < p ⟨j, by omega⟩ 0 - p ⟨i + 1, by omega⟩ 0 := by
      linarith [hp.1 (show (⟨i + 1, by omega⟩ : Fin r) < ⟨j, by omega⟩ from Fin.mk_lt_mk.mpr hlt)]
    have hm1 := mul_lt_mul_of_pos_right hcap1 hdx_j
    have hm2 := mul_lt_mul_of_pos_left hcap2 hdx_i
    nlinarith

/-- In any cup chain `q`, consecutive slopes are strictly increasing. -/
lemma slope_strictMono_of_isCupChain {s : ℕ} {q : Fin s → ℝ²} (hq : IsCupChain q)
    {i j : ℕ} (hij : i < j) (hj : j + 1 < s) :
    (q ⟨i + 1, by omega⟩ 1 - q ⟨i, by omega⟩ 1) / (q ⟨i + 1, by omega⟩ 0 - q ⟨i, by omega⟩ 0) <
      (q ⟨j + 1, hj⟩ 1 - q ⟨j, by omega⟩ 1) / (q ⟨j + 1, hj⟩ 0 - q ⟨j, by omega⟩ 0) := by
  have hdx_i : 0 < q ⟨i + 1, by omega⟩ 0 - q ⟨i, by omega⟩ 0 := by
    linarith [hq.1 (show (⟨i, by omega⟩ : Fin s) < ⟨i + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))]
  have hdx_j : 0 < q ⟨j + 1, hj⟩ 0 - q ⟨j, by omega⟩ 0 := by
    linarith [hq.1 (show (⟨j, by omega⟩ : Fin s) < ⟨j + 1, hj⟩ from Fin.mk_lt_mk.mpr (by omega))]
  rw [div_lt_div_iff₀ hdx_i hdx_j]
  rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with hEq | hlt
  · subst hEq
    have hcup := isCup3_of_isCupChain hq
      (show (⟨i, by omega⟩ : Fin s) < ⟨i + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      (show (⟨i + 1, by omega⟩ : Fin s) < ⟨i + 1 + 1, hj⟩ from Fin.mk_lt_mk.mpr (by omega))
    unfold IsCup3 at hcup
    linarith
  · have hcup1 := isCup3_of_isCupChain hq
      (show (⟨i, by omega⟩ : Fin s) < ⟨i + 1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
      (show (⟨i + 1, by omega⟩ : Fin s) < ⟨j, by omega⟩ from Fin.mk_lt_mk.mpr hlt)
    have hcup2 := isCup3_of_isCupChain hq
      (show (⟨i + 1, by omega⟩ : Fin s) < ⟨j, by omega⟩ from Fin.mk_lt_mk.mpr hlt)
      (show (⟨j, by omega⟩ : Fin s) < ⟨j + 1, hj⟩ from Fin.mk_lt_mk.mpr (by omega))
    unfold IsCup3 at hcup1 hcup2
    have hdx_m : 0 < q ⟨j, by omega⟩ 0 - q ⟨i + 1, by omega⟩ 0 := by
      linarith [hq.1 (show (⟨i + 1, by omega⟩ : Fin s) < ⟨j, by omega⟩ from Fin.mk_lt_mk.mpr hlt)]
    have hm1 := mul_lt_mul_of_pos_right hcup1 hdx_j
    have hm2 := mul_lt_mul_of_pos_left hcup2 hdx_i
    nlinarith

/- ### Half-Planes and Containment Lemmas -/

/-- The closed lower half-plane bounded by the line through `u` and `v` (`u 0 < v 0`). -/
def H_lower (u v : ℝ²) : Set ℝ² :=
  {z : ℝ² | (v 0 - u 0) * (z 1 - u 1) ≤ (v 1 - u 1) * (z 0 - u 0)}

/-- The closed upper half-plane bounded by the line through `u` and `v` (`u 0 < v 0`). -/
def H_upper (u v : ℝ²) : Set ℝ² :=
  {z : ℝ² | (v 1 - u 1) * (z 0 - u 0) ≤ (v 0 - u 0) * (z 1 - u 1)}

lemma convex_H_lower (u v : ℝ²) : Convex ℝ (H_lower u v) := by
  intro x hx y hy a b ha hb hab
  change (v 0 - u 0) * (x 1 - u 1) ≤ (v 1 - u 1) * (x 0 - u 0) at hx
  change (v 0 - u 0) * (y 1 - u 1) ≤ (v 1 - u 1) * (y 0 - u 0) at hy
  change (v 0 - u 0) * ((a • x + b • y) 1 - u 1) ≤ (v 1 - u 1) * ((a • x + b • y) 0 - u 0)
  have hx0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  have hx1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  rw [hx0, hx1]
  have hid1 : (a * x 1 + b * y 1) - u 1 = a * (x 1 - u 1) + b * (y 1 - u 1) := by
    calc (a * x 1 + b * y 1) - u 1 = (a * x 1 + b * y 1) - (a + b) * u 1 := by rw [hab, one_mul]
    _ = a * (x 1 - u 1) + b * (y 1 - u 1) := by ring
  have hid0 : (a * x 0 + b * y 0) - u 0 = a * (x 0 - u 0) + b * (y 0 - u 0) := by
    calc (a * x 0 + b * y 0) - u 0 = (a * x 0 + b * y 0) - (a + b) * u 0 := by rw [hab, one_mul]
    _ = a * (x 0 - u 0) + b * (y 0 - u 0) := by ring
  rw [hid1, hid0]
  nlinarith

lemma convex_H_upper (u v : ℝ²) : Convex ℝ (H_upper u v) := by
  intro x hx y hy a b ha hb hab
  change (v 1 - u 1) * (x 0 - u 0) ≤ (v 0 - u 0) * (x 1 - u 1) at hx
  change (v 1 - u 1) * (y 0 - u 0) ≤ (v 0 - u 0) * (y 1 - u 1) at hy
  change (v 1 - u 1) * ((a • x + b • y) 0 - u 0) ≤ (v 0 - u 0) * ((a • x + b • y) 1 - u 1)
  have hx0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  have hx1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  rw [hx0, hx1]
  have hid1 : (a * x 1 + b * y 1) - u 1 = a * (x 1 - u 1) + b * (y 1 - u 1) := by
    calc (a * x 1 + b * y 1) - u 1 = (a * x 1 + b * y 1) - (a + b) * u 1 := by rw [hab, one_mul]
    _ = a * (x 1 - u 1) + b * (y 1 - u 1) := by ring
  have hid0 : (a * x 0 + b * y 0) - u 0 = a * (x 0 - u 0) + b * (y 0 - u 0) := by
    calc (a * x 0 + b * y 0) - u 0 = (a * x 0 + b * y 0) - (a + b) * u 0 := by rw [hab, one_mul]
    _ = a * (x 0 - u 0) + b * (y 0 - u 0) := by ring
  rw [hid1, hid0]
  nlinarith

lemma self_mem_H_lower_left (u v : ℝ²) : u ∈ H_lower u v := by
  simp [H_lower]

lemma self_mem_H_lower_right (u v : ℝ²) : v ∈ H_lower u v := by
  change (v 0 - u 0) * (v 1 - u 1) ≤ (v 1 - u 1) * (v 0 - u 0)
  linarith

lemma self_mem_H_upper_left (u v : ℝ²) : u ∈ H_upper u v := by
  simp [H_upper]

lemma self_mem_H_upper_right (u v : ℝ²) : v ∈ H_upper u v := by
  change (v 1 - u 1) * (v 0 - u 0) ≤ (v 0 - u 0) * (v 1 - u 1)
  linarith

lemma mem_H_lower_of_isCap3_left {z u v : ℝ²} (h : IsCap3 z u v) : z ∈ H_lower u v := by
  unfold IsCap3 at h
  change (v 0 - u 0) * (z 1 - u 1) ≤ (v 1 - u 1) * (z 0 - u 0)
  linarith

lemma mem_H_lower_of_isCap3_right {u v z : ℝ²} (h : IsCap3 u v z) : z ∈ H_lower u v := by
  unfold IsCap3 at h
  change (v 0 - u 0) * (z 1 - u 1) ≤ (v 1 - u 1) * (z 0 - u 0)
  linarith

lemma notMem_H_lower_of_isCap3_mid {u z v : ℝ²} (h : IsCap3 u z v) : z ∉ H_lower u v := by
  unfold IsCap3 at h
  change ¬ ((v 0 - u 0) * (z 1 - u 1) ≤ (v 1 - u 1) * (z 0 - u 0))
  linarith

lemma mem_H_upper_of_isCup3_left {z u v : ℝ²} (h : IsCup3 z u v) : z ∈ H_upper u v := by
  unfold IsCup3 at h
  change (v 1 - u 1) * (z 0 - u 0) ≤ (v 0 - u 0) * (z 1 - u 1)
  linarith

lemma mem_H_upper_of_isCup3_right {u v z : ℝ²} (h : IsCup3 u v z) : z ∈ H_upper u v := by
  unfold IsCup3 at h
  change (v 1 - u 1) * (z 0 - u 0) ≤ (v 0 - u 0) * (z 1 - u 1)
  linarith

lemma notMem_H_upper_of_isCup3_mid {u z v : ℝ²} (h : IsCup3 u z v) : z ∉ H_upper u v := by
  unfold IsCup3 at h
  change ¬ ((v 1 - u 1) * (z 0 - u 0) ≤ (v 0 - u 0) * (z 1 - u 1))
  linarith

/-- For any consecutive segment `(p m, p (m + 1))` of a cap chain `p`, every vertex `p j`
lies in the closed lower half-plane `H_lower (p m) (p (m + 1))`. -/
theorem mem_H_lower_of_isCapChain {r : ℕ} {p : Fin r → ℝ²} (hp : IsCapChain p)
    {m : ℕ} (hm : m + 1 < r) (j : Fin r) :
    p j ∈ H_lower (p ⟨m, by omega⟩) (p ⟨m + 1, hm⟩) := by
  rcases lt_trichotomy j.val m with hlt | hEq | hgt
  · exact mem_H_lower_of_isCap3_left (isCap3_of_isCapChain hp
      (Fin.mk_lt_mk.mpr hlt) (Fin.mk_lt_mk.mpr (by omega)))
  · have hj : j = ⟨m, by omega⟩ := Fin.ext hEq
    rw [hj]
    exact self_mem_H_lower_left _ _
  · rcases eq_or_lt_of_le (show m + 1 ≤ j.val by omega) with hEq2 | hgt2
    · have hj : j = ⟨m + 1, hm⟩ := Fin.ext hEq2.symm
      rw [hj]
      exact self_mem_H_lower_right _ _
    · exact mem_H_lower_of_isCap3_right (isCap3_of_isCapChain hp
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr hgt2))

/-- For any consecutive segment `(q m, q (m + 1))` of a cup chain `q`, every vertex `q j`
lies in the closed upper half-plane `H_upper (q m) (q (m + 1))`. -/
theorem mem_H_upper_of_isCupChain {s : ℕ} {q : Fin s → ℝ²} (hq : IsCupChain q)
    {m : ℕ} (hm : m + 1 < s) (j : Fin s) :
    q j ∈ H_upper (q ⟨m, by omega⟩) (q ⟨m + 1, hm⟩) := by
  rcases lt_trichotomy j.val m with hlt | hEq | hgt
  · exact mem_H_upper_of_isCup3_left (isCup3_of_isCupChain hq
      (Fin.mk_lt_mk.mpr hlt) (Fin.mk_lt_mk.mpr (by omega)))
  · have hj : j = ⟨m, by omega⟩ := Fin.ext hEq
    rw [hj]
    exact self_mem_H_upper_left _ _
  · rcases eq_or_lt_of_le (show m + 1 ≤ j.val by omega) with hEq2 | hgt2
    · have hj : j = ⟨m + 1, hm⟩ := Fin.ext hEq2.symm
      rw [hj]
      exact self_mem_H_upper_right _ _
    · exact mem_H_upper_of_isCup3_right (isCup3_of_isCupChain hq
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr hgt2))

/-- If `a` and `b` lie in `H_lower u v` (`u 0 < v 0`), and `z` lies strictly below the chord `a b`
(`a 0 < z 0 < b 0` and `IsCup3 a z b`), then `z ∈ H_lower u v`. -/
lemma mem_H_lower_of_isCup3_chord {u v a b z : ℝ²} (huv : u 0 < v 0)
    (ha : a ∈ H_lower u v) (hb : b ∈ H_lower u v)
    (haz : a 0 < z 0) (hzb : z 0 < b 0) (hcup : IsCup3 a z b) :
    z ∈ H_lower u v := by
  change (v 0 - u 0) * (a 1 - u 1) ≤ (v 1 - u 1) * (a 0 - u 0) at ha
  change (v 0 - u 0) * (b 1 - u 1) ≤ (v 1 - u 1) * (b 0 - u 0) at hb
  change (v 0 - u 0) * (z 1 - u 1) ≤ (v 1 - u 1) * (z 0 - u 0)
  unfold IsCup3 at hcup
  have hid : (b 0 - a 0) * ((v 1 - u 1) * (z 0 - u 0) - (v 0 - u 0) * (z 1 - u 1)) =
      (b 0 - z 0) * ((v 1 - u 1) * (a 0 - u 0) - (v 0 - u 0) * (a 1 - u 1)) +
      (z 0 - a 0) * ((v 1 - u 1) * (b 0 - u 0) - (v 0 - u 0) * (b 1 - u 1)) +
      (v 0 - u 0) * ((z 0 - a 0) * (b 1 - z 1) - (z 1 - a 1) * (b 0 - z 0)) := by ring
  have hba : 0 < b 0 - a 0 := by linarith
  have hbz : 0 < b 0 - z 0 := by linarith
  have hza : 0 < z 0 - a 0 := by linarith
  have hvu : 0 < v 0 - u 0 := by linarith
  nlinarith

/-- If `a` and `b` lie in `H_upper u v` (`u 0 < v 0`), and `z` lies strictly above the chord `a b`
(`a 0 < z 0 < b 0` and `IsCap3 a z b`), then `z ∈ H_upper u v`. -/
lemma mem_H_upper_of_isCap3_chord {u v a b z : ℝ²} (huv : u 0 < v 0)
    (ha : a ∈ H_upper u v) (hb : b ∈ H_upper u v)
    (haz : a 0 < z 0) (hzb : z 0 < b 0) (hcap : IsCap3 a z b) :
    z ∈ H_upper u v := by
  change (v 1 - u 1) * (a 0 - u 0) ≤ (v 0 - u 0) * (a 1 - u 1) at ha
  change (v 1 - u 1) * (b 0 - u 0) ≤ (v 0 - u 0) * (b 1 - u 1) at hb
  change (v 1 - u 1) * (z 0 - u 0) ≤ (v 0 - u 0) * (z 1 - u 1)
  unfold IsCap3 at hcap
  have hid : (b 0 - a 0) * ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) =
      (b 0 - z 0) * ((v 0 - u 0) * (a 1 - u 1) - (v 1 - u 1) * (a 0 - u 0)) +
      (z 0 - a 0) * ((v 0 - u 0) * (b 1 - u 1) - (v 1 - u 1) * (b 0 - u 0)) +
      (v 0 - u 0) * ((z 1 - a 1) * (b 0 - z 0) - (z 0 - a 0) * (b 1 - z 1)) := by ring
  have hba : 0 < b 0 - a 0 := by linarith
  have hbz : 0 < b 0 - z 0 := by linarith
  have hza : 0 < z 0 - a 0 := by linarith
  have hvu : 0 < v 0 - u 0 := by linarith
  nlinarith

lemma convex_gt_x (x₀ : ℝ) : Convex ℝ {z : ℝ² | x₀ < z 0} := by
  intro x hx y hy a b ha hb hab
  change x₀ < x 0 at hx
  change x₀ < y 0 at hy
  change x₀ < (a • x + b • y) 0
  have hx0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  rw [hx0]
  have hid : a * x 0 + b * y 0 - x₀ = a * (x 0 - x₀) + b * (y 0 - x₀) := by
    calc a * x 0 + b * y 0 - x₀ = a * x 0 + b * y 0 - (a + b) * x₀ := by rw [hab, one_mul]
    _ = a * (x 0 - x₀) + b * (y 0 - x₀) := by ring
  rcases eq_or_lt_of_le ha with rfl | ha_pos <;> nlinarith

lemma convex_lt_x (x₀ : ℝ) : Convex ℝ {z : ℝ² | z 0 < x₀} := by
  intro x hx y hy a b ha hb hab
  change x 0 < x₀ at hx
  change y 0 < x₀ at hy
  change (a • x + b • y) 0 < x₀
  have hx0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  rw [hx0]
  have hid : x₀ - (a * x 0 + b * y 0) = a * (x₀ - x 0) + b * (x₀ - y 0) := by
    calc x₀ - (a * x 0 + b * y 0) = (a + b) * x₀ - (a * x 0 + b * y 0) := by rw [hab, one_mul]
    _ = a * (x₀ - x 0) + b * (x₀ - y 0) := by ring
  rcases eq_or_lt_of_le ha with rfl | ha_pos <;> nlinarith

/- ### Weak `n`-Gon Implies `HasConvexNGon n` -/

/-- **Weak `n`-Gon Theorem (`hasConvexNGon_of_weakNGon`)**:
If `pts : Finset ℝ²` contains an `r`-cap chain `p` (`r ≥ 2`) and an `s`-cup chain `q` (`s ≥ 2`)
sharing both endpoints (`p 0 = q 0` and `p (r - 1) = q (s - 1)`) with `r + s = n + 2`,
then `HasConvexNGon n (pts : Set ℝ²)`. -/
theorem hasConvexNGon_of_weakNGon {n r s : ℕ} {pts : Finset ℝ²}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (h_sum : r + s = n + 2)
    (p : Fin r → ℝ²) (q : Fin s → ℝ²)
    (hp_mem : ∀ i, p i ∈ pts) (hq_mem : ∀ j, q j ∈ pts)
    (hp_cap : IsCapChain p) (hq_cup : IsCupChain q)
    (h_left : p ⟨0, by omega⟩ = q ⟨0, by omega⟩)
    (h_right : p ⟨r - 1, by omega⟩ = q ⟨s - 1, by omega⟩) :
    HasConvexNGon n (pts : Set ℝ²) := by
  let i_min : Fin r := ⟨0, by omega⟩
  let i_max : Fin r := ⟨r - 1, by omega⟩
  let j_min : Fin s := ⟨0, by omega⟩
  let j_max : Fin s := ⟨s - 1, by omega⟩
  let p_min := p i_min
  let p_max := p i_max
  have h_left' : p_min = q j_min := h_left
  have h_right' : p_max = q j_max := h_right
  let S_cap : Finset ℝ² := Finset.univ.image p
  let S_cup : Finset ℝ² := Finset.univ.image q
  let S : Finset ℝ² := S_cap ∪ S_cup
  have hp_inj : Function.Injective p := hp_cap.injective
  have hq_inj : Function.Injective q := hq_cup.injective
  have hScap_card : S_cap.card = r := by
    simp [S_cap, Finset.card_image_of_injective _ hp_inj]
  have hScup_card : S_cup.card = s := by
    simp [S_cup, Finset.card_image_of_injective _ hq_inj]
  have hmin_lt_max : p_min 0 < p_max 0 := by
    exact hp_cap.1 (show i_min < i_max from Fin.mk_lt_mk.mpr (by omega))
  have hmin_ne_max : p_min ≠ p_max := fun h => by
    rw [h] at hmin_lt_max
    exact lt_irrefl _ hmin_lt_max
  have h_cap_internal : ∀ i : Fin r, p i ≠ p_min → p i ≠ p_max →
      p_min 0 < p i 0 ∧ p i 0 < p_max 0 ∧ IsCap3 p_min (p i) p_max := by
    intro i hne_min hne_max
    have hi_gt : i_min < i := by
      have hval_ne : i.val ≠ 0 := fun hval => hne_min (congr_arg p (show i = i_min from Fin.ext hval))
      exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hval_ne)
    have hi_lt : i < i_max := by
      have hval_ne : i.val ≠ r - 1 := fun hval => hne_max (congr_arg p (show i = i_max from Fin.ext hval))
      exact Fin.mk_lt_mk.mpr (by omega)
    exact ⟨hp_cap.1 hi_gt, hp_cap.1 hi_lt, isCap3_of_isCapChain hp_cap hi_gt hi_lt⟩
  have h_cup_internal : ∀ j : Fin s, q j ≠ p_min → q j ≠ p_max →
      p_min 0 < q j 0 ∧ q j 0 < p_max 0 ∧ IsCup3 p_min (q j) p_max := by
    intro j hne_min hne_max
    have hj_gt : j_min < j := by
      have hval_ne : j.val ≠ 0 := fun hval =>
        hne_min (by rw [congr_arg q (show j = j_min from Fin.ext hval), ← h_left'])
      exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hval_ne)
    have hj_lt : j < j_max := by
      have hval_ne : j.val ≠ s - 1 := fun hval =>
        hne_max (by rw [congr_arg q (show j = j_max from Fin.ext hval), ← h_right'])
      exact Fin.mk_lt_mk.mpr (by omega)
    have hcup := isCup3_of_isCupChain hq_cup hj_gt hj_lt
    rw [← h_left', ← h_right'] at hcup
    refine ⟨?_, ?_, hcup⟩
    · have h1 : q j_min 0 < q j 0 := hq_cup.1 hj_gt
      rwa [← h_left'] at h1
    · have h2 : q j 0 < q j_max 0 := hq_cup.1 hj_lt
      rwa [← h_right'] at h2
  have h_inter : S_cap ∩ S_cup = {p_min, p_max} := by
    ext x
    simp only [S_cap, S_cup, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, hqj⟩⟩
      by_cases h1 : p i = p_min
      · exact Or.inl h1
      by_cases h2 : p i = p_max
      · exact Or.inr h2
      exfalso
      obtain ⟨_, _, hcap⟩ := h_cap_internal i h1 h2
      obtain ⟨_, _, hcup⟩ := h_cup_internal j (by rwa [hqj]) (by rwa [hqj])
      rw [hqj] at hcup
      exact not_cup3_and_cap3 hcup hcap
    · rintro (rfl | rfl)
      · exact ⟨⟨i_min, rfl⟩, ⟨j_min, h_left'.symm⟩⟩
      · exact ⟨⟨i_max, rfl⟩, ⟨j_max, h_right'.symm⟩⟩
  have h_inter_card : (S_cap ∩ S_cup).card = 2 := by
    rw [h_inter, Finset.card_pair hmin_ne_max]
  have hS_card : S.card = n := by
    have h_add := Finset.card_union_add_card_inter S_cap S_cup
    change S.card + (S_cap ∩ S_cup).card = S_cap.card + S_cup.card at h_add
    omega
  have hS_sub : (S : Set ℝ²) ⊆ (pts : Set ℝ²) := by
    intro x hx
    simp only [S, S_cap, S_cup, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact hp_mem i
    · exact hq_mem j
  refine ⟨S, hS_card, hS_sub, ?_⟩
  intro a ha hmem_hull
  rw [mem_convexHull_iff] at hmem_hull
  by_cases ha_min : a = p_min
  · subst ha_min
    have h_in := hmem_hull {z : ℝ² | p_min 0 < z 0} ?_ (convex_gt_x (p_min 0))
    · exact lt_irrefl (p_min 0) h_in
    · intro z hz
      rcases hz with ⟨hzS, hzne⟩
      simp only [Set.mem_singleton_iff] at hzne
      simp only [S, S_cap, S_cup, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hzS
      change p_min 0 < z 0
      rcases hzS with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have hi : i_min < i := by
          have hval_ne : i.val ≠ 0 := fun hval =>
            hzne (congr_arg p (show i = i_min from Fin.ext hval))
          exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hval_ne)
        exact hp_cap.1 hi
      · have hj : j_min < j := by
          have hval_ne : j.val ≠ 0 := fun hval =>
            hzne (by rw [congr_arg q (show j = j_min from Fin.ext hval), ← h_left'])
          exact Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero hval_ne)
        have h1 : q j_min 0 < q j 0 := hq_cup.1 hj
        rwa [← h_left'] at h1
  by_cases ha_max : a = p_max
  · subst ha_max
    have h_in := hmem_hull {z : ℝ² | z 0 < p_max 0} ?_ (convex_lt_x (p_max 0))
    · exact lt_irrefl (p_max 0) h_in
    · intro z hz
      rcases hz with ⟨hzS, hzne⟩
      simp only [Set.mem_singleton_iff] at hzne
      simp only [S, S_cap, S_cup, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hzS
      change z 0 < p_max 0
      rcases hzS with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · have hi : i < i_max := by
          have hval_ne : i.val ≠ r - 1 := fun hval =>
            hzne (congr_arg p (show i = i_max from Fin.ext hval))
          exact Fin.mk_lt_mk.mpr (by omega)
        exact hp_cap.1 hi
      · have hj : j < j_max := by
          have hval_ne : j.val ≠ s - 1 := fun hval =>
            hzne (by rw [congr_arg q (show j = j_max from Fin.ext hval), ← h_right'])
          exact Fin.mk_lt_mk.mpr (by omega)
        have h1 : q j 0 < q j_max 0 := hq_cup.1 hj
        rwa [← h_right'] at h1
  simp only [S, S_cap, S_cup, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and] at ha
  rcases ha with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk_pos : 0 < k.val := by
      have hval_ne : k.val ≠ 0 := fun hval =>
        ha_min (congr_arg p (show k = i_min from Fin.ext hval))
      exact Nat.pos_of_ne_zero hval_ne
    have hk_lt : k.val + 1 < r := by
      have hval_ne : k.val ≠ r - 1 := fun hval =>
        ha_max (congr_arg p (show k = i_max from Fin.ext hval))
      omega
    let u := p ⟨k.val - 1, by omega⟩
    let v := p ⟨k.val + 1, hk_lt⟩
    have huv : u 0 < v 0 := hp_cap.1 (Fin.mk_lt_mk.mpr (by omega))
    have hcap_ukv : IsCap3 u (p k) v := isCap3_of_isCapChain hp_cap
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    have h_cap_sub : ∀ i : Fin r, i ≠ k → p i ∈ H_lower u v := by
      intro i hik
      have hval_ne : i.val ≠ k.val := fun hval => hik (Fin.ext hval)
      rcases lt_trichotomy i.val (k.val - 1) with hlt | hEq | hgt
      · exact mem_H_lower_of_isCap3_left (isCap3_of_isCapChain hp_cap
          (Fin.mk_lt_mk.mpr hlt) (Fin.mk_lt_mk.mpr (by omega)))
      · have hi : i = ⟨k.val - 1, by omega⟩ := Fin.ext hEq
        rw [hi]
        exact self_mem_H_lower_left u v
      · rcases eq_or_lt_of_le (show k.val + 1 ≤ i.val by omega) with hEq2 | hgt2
        · have hi : i = ⟨k.val + 1, hk_lt⟩ := Fin.ext hEq2.symm
          rw [hi]
          exact self_mem_H_lower_right u v
        · exact mem_H_lower_of_isCap3_right (isCap3_of_isCapChain hp_cap
            (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr hgt2))
    have hmin_H : p_min ∈ H_lower u v :=
      h_cap_sub i_min (fun h => ha_min (congr_arg p h.symm))
    have hmax_H : p_max ∈ H_lower u v :=
      h_cap_sub i_max (fun h => ha_max (congr_arg p h.symm))
    have h_in := hmem_hull (H_lower u v) ?_ (convex_H_lower u v)
    · exact notMem_H_lower_of_isCap3_mid hcap_ukv h_in
    · intro z hz
      rcases hz with ⟨hzS, hzne⟩
      simp only [Set.mem_singleton_iff] at hzne
      simp only [S, S_cap, S_cup, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hzS
      rcases hzS with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact h_cap_sub i (fun h => hzne (congr_arg p h))
      · by_cases hj_min : q j = p_min
        · rwa [hj_min]
        by_cases hj_max : q j = p_max
        · rwa [hj_max]
        obtain ⟨hx1, hx2, hcup⟩ := h_cup_internal j hj_min hj_max
        exact mem_H_lower_of_isCup3_chord huv hmin_H hmax_H hx1 hx2 hcup
  · have hk_pos : 0 < k.val := by
      have hval_ne : k.val ≠ 0 := fun hval =>
        ha_min (by rw [congr_arg q (show k = j_min from Fin.ext hval), ← h_left'])
      exact Nat.pos_of_ne_zero hval_ne
    have hk_lt : k.val + 1 < s := by
      have hval_ne : k.val ≠ s - 1 := fun hval =>
        ha_max (by rw [congr_arg q (show k = j_max from Fin.ext hval), ← h_right'])
      omega
    let u := q ⟨k.val - 1, by omega⟩
    let v := q ⟨k.val + 1, hk_lt⟩
    have huv : u 0 < v 0 := hq_cup.1 (Fin.mk_lt_mk.mpr (by omega))
    have hcup_ukv : IsCup3 u (q k) v := isCup3_of_isCupChain hq_cup
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    have h_cup_sub : ∀ j : Fin s, j ≠ k → q j ∈ H_upper u v := by
      intro j hjk
      have hval_ne : j.val ≠ k.val := fun hval => hjk (Fin.ext hval)
      rcases lt_trichotomy j.val (k.val - 1) with hlt | hEq | hgt
      · exact mem_H_upper_of_isCup3_left (isCup3_of_isCupChain hq_cup
          (Fin.mk_lt_mk.mpr hlt) (Fin.mk_lt_mk.mpr (by omega)))
      · have hj : j = ⟨k.val - 1, by omega⟩ := Fin.ext hEq
        rw [hj]
        exact self_mem_H_upper_left u v
      · rcases eq_or_lt_of_le (show k.val + 1 ≤ j.val by omega) with hEq2 | hgt2
        · have hj : j = ⟨k.val + 1, hk_lt⟩ := Fin.ext hEq2.symm
          rw [hj]
          exact self_mem_H_upper_right u v
        · exact mem_H_upper_of_isCup3_right (isCup3_of_isCupChain hq_cup
            (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr hgt2))
    have hmin_H : p_min ∈ H_upper u v := by
      rw [h_left']
      exact h_cup_sub j_min (fun h => ha_min (by rw [← h, h_left']))
    have hmax_H : p_max ∈ H_upper u v := by
      rw [h_right']
      exact h_cup_sub j_max (fun h => ha_max (by rw [← h, h_right']))
    have h_in := hmem_hull (H_upper u v) ?_ (convex_H_upper u v)
    · exact notMem_H_upper_of_isCup3_mid hcup_ukv h_in
    · intro z hz
      rcases hz with ⟨hzS, hzne⟩
      simp only [Set.mem_singleton_iff] at hzne
      simp only [S, S_cap, S_cup, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hzS
      rcases hzS with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · by_cases hi_min : p i = p_min
        · rwa [hi_min]
        by_cases hi_max : p i = p_max
        · rwa [hi_max]
        obtain ⟨hx1, hx2, hcap⟩ := h_cap_internal i hi_min hi_max
        exact mem_H_upper_of_isCap3_chord huv hmin_H hmax_H hx1 hx2 hcap
      · exact h_cup_sub j (fun h => hzne (congr_arg q h))

/-- Corollary: any `n`-cap chain (`n ≥ 2`) in `pts` gives `HasConvexNGon n pts`. -/
theorem hasConvexNGon_of_isCapChain {n : ℕ} {pts : Finset ℝ²} (hn : 2 ≤ n)
    (p : Fin n → ℝ²) (hp_mem : ∀ i, p i ∈ pts) (hp_cap : IsCapChain p) :
    HasConvexNGon n (pts : Set ℝ²) := by
  let q : Fin 2 → ℝ² := ![p ⟨0, by omega⟩, p ⟨n - 1, by omega⟩]
  have hq_mem : ∀ j : Fin 2, q j ∈ pts := by
    intro j
    fin_cases j
    · exact hp_mem ⟨0, by omega⟩
    · exact hp_mem ⟨n - 1, by omega⟩
  have hq_cup : IsCupChain q := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · exact hp_cap.1 (Fin.mk_lt_mk.mpr (by omega))
      · exact (not_lt_of_gt hij (by decide)).elim
      · exact (lt_irrefl _ hij).elim
    · intro i hi
      omega
  exact hasConvexNGon_of_weakNGon hn (le_refl 2) (by omega) p q hp_mem hq_mem hp_cap hq_cup rfl rfl

/-- Corollary: any `n`-cup chain (`n ≥ 2`) in `pts` gives `HasConvexNGon n pts`. -/
theorem hasConvexNGon_of_isCupChain {n : ℕ} {pts : Finset ℝ²} (hn : 2 ≤ n)
    (q : Fin n → ℝ²) (hq_mem : ∀ j, q j ∈ pts) (hq_cup : IsCupChain q) :
    HasConvexNGon n (pts : Set ℝ²) := by
  let p : Fin 2 → ℝ² := ![q ⟨0, by omega⟩, q ⟨n - 1, by omega⟩]
  have hp_mem : ∀ i : Fin 2, p i ∈ pts := by
    intro i
    fin_cases i
    · exact hq_mem ⟨0, by omega⟩
    · exact hq_mem ⟨n - 1, by omega⟩
  have hp_cap : IsCapChain p := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · exact hq_cup.1 (Fin.mk_lt_mk.mpr (by omega))
      · exact (not_lt_of_gt hij (by decide)).elim
      · exact (lt_irrefl _ hij).elim
    · intro i hi
      omega
  exact hasConvexNGon_of_weakNGon (le_refl 2) hn (by omega) p q hp_mem hq_mem hp_cap hq_cup rfl rfl

end Erdos107
