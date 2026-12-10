import Submission.IntGeometry

/-!
# From integer certificates to Euclidean point configurations

The four maximal minors of the homogeneous coordinate matrix, with alternating signs,
give an affine dependence. A negative product singles out one vertex as a convex
combination of the other three, which is impossible in convex position.
-/

namespace Erdos107.IntegerPlane

open EuclideanGeometry

/-- Include integer-coordinate points in the Euclidean plane. -/
noncomputable def realPoint : Pt ↪ ℝ² where
  toFun p := !₂[(p.1 : ℝ), (p.2 : ℝ)]
  inj' := by
    intro p q h
    apply Prod.ext
    · have hx : (p.1 : ℝ) = (q.1 : ℝ) := congrArg (fun v : ℝ² => v 0) h
      exact_mod_cast hx
    · have hy : (p.2 : ℝ) = (q.2 : ℝ) := congrArg (fun v : ℝ² => v 1) h
      exact_mod_cast hy

/-- The real oriented double area, in the sign convention of `turn`. -/
noncomputable def detR (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)

theorem detR_realPoint (a b c : Pt) :
    detR (realPoint a) (realPoint b) (realPoint c) = (turn a b c : ℝ) := by
  simp only [detR, turn, Int.cast_sub, Int.cast_mul]
  rfl

theorem detR_ne_zero_iff (a b c : ℝ²) :
    detR a b c ≠ 0 ↔ ¬ Collinear ℝ {a, b, c} := by
  let v : Fin 2 → ℝ² := ![b - a, c - a]
  let e := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (e ∘ v)
  have hv : (¬ Collinear ℝ {a, b, c}) ↔ LinearIndependent ℝ v := by
    rw [← affineIndependent_iff_not_collinear_set,
      affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    apply (congrArg (fun u : Fin 2 → ℝ² => LinearIndependent ℝ u) ?_).to_iff
    funext i
    fin_cases i <;> rfl
  rw [hv, ← e.toLinearMap.linearIndependent_iff e.ker]
  change detR a b c ≠ 0 ↔ LinearIndependent ℝ M.row
  rw [Matrix.linearIndependent_rows_iff_isUnit, M.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hd : M.det = detR a b c := by
    rw [Matrix.det_fin_two]
    change (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = _
    rw [mul_comm (b 1 - a 1)]; rfl
  rw [hd]

/-- The integer orientation test detects exactly the noncollinear Euclidean triples. -/
theorem turn_ne_zero_iff_not_collinear (a b c : Pt) :
    turn a b c ≠ 0 ↔ ¬ Collinear ℝ {realPoint a, realPoint b, realPoint c} := by
  rw [← detR_ne_zero_iff, detR_realPoint]
  norm_cast

/-- A negative product of four reals gives a coefficient whose sign is opposite to
all the other signs. -/
private theorem isolated_of_neg (w : Fin 4 → ℝ) (h : w 0 * w 1 * w 2 * w 3 < 0) :
    ∃ j, ∀ i, i ≠ j → w i / w j < 0 := by
  simp only [mul_neg_iff, mul_pos_iff] at h
  rcases h with ⟨h, h₃⟩ | ⟨h, h₃⟩ <;>
    rcases h with ⟨h, h₂⟩ | ⟨h, h₂⟩ <;>
    rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
    simp [Fin.exists_fin_succ, Fin.forall_fin_succ, div_neg_iff, *]

/-- In convex position an affine dependence cannot have an isolated sign: after
normalizing at that coefficient, the remaining weights are positive and sum to one. -/
private theorem affine_dep_prod_nonneg {S : Set ℝ²} (hs : ConvexIndep S)
    {p : Fin 4 → ℝ²} (hp : Function.Injective p) (hm : ∀ i, p i ∈ S)
    (w : Fin 4 → ℝ) (h₁ : ∑ i, w i = 0) (h₂ : ∑ i, w i • p i = 0) :
    0 ≤ w 0 * w 1 * w 2 * w 3 := by
  classical
  by_contra! h
  obtain ⟨j, hj⟩ := isolated_of_neg w h
  have hj₀ : w j ≠ 0 := by
    have hn := h.ne
    simp only [ne_eq, mul_eq_zero, not_or] at hn
    fin_cases j <;> tauto
  let T := Finset.univ.erase j
  let r := -(w j)⁻¹
  have hcancel : r * -w j = 1 := by simp [r, hj₀]
  have h₁' : ∑ i ∈ T, w i = -w j := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), h₁, zero_sub]
  have h₂' : ∑ i ∈ T, w i • p i = -(w j • p j) := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), h₂, zero_sub]
  have hcombo : (∑ i ∈ T, (r * w i) • p i) = p j := by
    calc
      _ = r • ∑ i ∈ T, w i • p i := by simp only [Finset.smul_sum, mul_smul]
      _ = _ := by rw [h₂', ← neg_smul, smul_smul, hcancel, one_smul]
  have hhull : (∑ i ∈ T, (r * w i) • p i) ∈ convexHull ℝ (S \ {p j}) := by
    apply (convex_convexHull ℝ _).sum_mem
    · intro i hi
      have hn := neg_pos.mpr (hj i (Finset.mem_erase.mp hi).1)
      simpa [r, div_eq_mul_inv, mul_comm] using hn.le
    · rw [← Finset.mul_sum, h₁', hcancel]
    · intro i hi
      exact subset_convexHull ℝ _ ⟨hm i, fun he => (Finset.mem_erase.mp hi).1 (hp he)⟩
  exact hs (p j) (hm j) (hcombo ▸ hhull)

/-- Three distinct collinear points cannot all be extreme: one is between the other two. -/
theorem nonTrilinear_of_convexIndep {S : Set ℝ²} (hs : ConvexIndep S) : NonTrilinear S := by
  have noMiddle {a b c : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hcb : c ≠ b)
      (hw : Wbtw ℝ a b c) : False :=
    hs b hb (segment_subset_convexHull (s := S \ {b}) ⟨ha, hab⟩ ⟨hc, hcb⟩ hw.mem_segment)
  intro a ha b hb c hc hab hbc hac hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact noMiddle ha hb hc hab hbc.symm h
  · exact noMiddle hb hc ha hbc hac h
  · exact noMiddle hc ha hb hac.symm hab.symm h

theorem detR_product_pos {S : Set ℝ²} (hs : ConvexIndep S)
    (p : Fin 4 → ℝ²) (hp : Function.Injective p) (hm : ∀ i, p i ∈ S) :
    0 < detR (p 0) (p 1) (p 2) * detR (p 0) (p 1) (p 3) *
      detR (p 0) (p 2) (p 3) * detR (p 1) (p 2) (p 3) := by
  let w : Fin 4 → ℝ := ![detR (p 1) (p 2) (p 3), -detR (p 0) (p 2) (p 3),
    detR (p 0) (p 1) (p 3), -detR (p 0) (p 1) (p 2)]
  have h₁ : ∑ i, w i = 0 := by simp [Fin.sum_univ_four, w, detR]; ring
  have h₂ : ∑ i, w i • p i = 0 := by
    rw [Fin.sum_univ_four]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [w, detR] <;> ring
  apply lt_of_le_of_ne
  · calc
      0 ≤ w 0 * w 1 * w 2 * w 3 := affine_dep_prod_nonneg hs hp hm w h₁ h₂
      _ = _ := by simp [w]; ring
  · have ht := nonTrilinear_of_convexIndep hs
    have hn {i j k : Fin 4} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
        detR (p i) (p j) (p k) ≠ 0 := (detR_ne_zero_iff _ _ _).mpr
      (ht (hm i) (hm j) (hm k) (hp.ne hij) (hp.ne hjk) (hp.ne hik))
    apply Ne.symm
    simp +decide [hn]

/-- A Euclidean convex-independent image passes the integer four-point test on every
ordered quadruple. -/
theorem gon_of_convexIndep {S : Finset Pt}
    (hs : ConvexIndep (S.map realPoint : Set ℝ²)) : Gon S := by
  intro a ha b hb c hc d hd hab hbc hcd
  let q : Fin 4 → Pt := ![a, b, c, d]
  have hmono : StrictMono (Prod.fst ∘ q) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> assumption
  have hi : Function.Injective q := fun i j he => hmono.injective (congrArg Prod.fst he)
  have hm (i : Fin 4) : realPoint (q i) ∈ S.map realPoint := by
    apply Finset.mem_map_of_mem
    fin_cases i <;> assumption
  have hr := detR_product_pos hs (realPoint ∘ q) (realPoint.injective.comp hi) hm
  simp only [Function.comp_apply, detR_realPoint, ← Int.cast_mul, Int.cast_pos] at hr
  exact hr

/-- The x-coordinate order in `GP` suffices for arbitrary distinct Euclidean triples:
sort the triple by x before applying its integer determinant test. -/
theorem nonTrilinear_of_gp {P : Finset Pt} (hg : GP P) :
    NonTrilinear (P.map realPoint : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz hcol
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hz
  let q : Fin 3 → Pt := ![a, b, c]
  have hm (i : Fin 3) : q i ∈ P := by fin_cases i <;> assumption
  have hi : Function.Injective (Prod.fst ∘ q) := by
    intro i j hij
    have he := congrArg realPoint (hg.1 (hm i) (hm j) hij)
    fin_cases i <;> fin_cases j <;> simp_all [q, eq_comm]
  let σ := Tuple.sort (Prod.fst ∘ q)
  have ho : StrictMono ((Prod.fst ∘ q) ∘ σ) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hi.comp σ.injective)
  have hn := hg.2 _ (hm (σ 0)) _ (hm (σ 1)) _ (hm (σ 2))
    (ho (by decide : (0 : Fin 3) < 1)) (ho (by decide : (1 : Fin 3) < 2))
  apply (turn_ne_zero_iff_not_collinear _ _ _).mp hn
  apply hcol.subset
  have hmem (i : Fin 3) : realPoint (q i) ∈ ({realPoint a, realPoint b, realPoint c} : Set ℝ²) := by
    fin_cases i <;> simp [q]
  exact Set.insert_subset_iff.mpr ⟨hmem _, Set.insert_subset_iff.mpr
    ⟨hmem _, Set.singleton_subset_iff.mpr (hmem _)⟩⟩

/-- A bounded integer configuration realizes a Euclidean configuration of the same
size in general position with no convex `(k+1)`-gon. -/
theorem real_bad_of_bounded {P : Finset Pt} {k u d : ℕ} (hg : GP P) (hb : Bounded P k u d) :
    ∃ X : Finset ℝ², X.card = P.card ∧ NonTrilinear (X : Set ℝ²) ∧
      ¬ HasConvexNGon (k+1) (X : Set ℝ²) := by
  refine ⟨P.map realPoint, Finset.card_map _, nonTrilinear_of_gp hg, ?_⟩
  rintro ⟨Y, hcard, hsub, hconv⟩
  obtain ⟨T, hT, rfl⟩ := Finset.subset_map_iff.mp (Finset.coe_subset.mp hsub)
  have hle := (hb T hT).1 (gon_of_convexIndep hconv)
  rw [Finset.card_map] at hcard
  omega

end Erdos107.IntegerPlane
