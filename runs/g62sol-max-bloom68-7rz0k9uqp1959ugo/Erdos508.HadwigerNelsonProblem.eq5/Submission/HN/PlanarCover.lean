import Submission.HN.Core
import Submission.HN.PlanarSquare
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# The square covering obstruction

A partition of unity subordinate to an open cover maps the square to the
weighted average of poles assigned to the covering sets. If each member
avoids at least one side of each opposite pair, the map preserves the sides
and is therefore onto. If the multiplicity is at most two, its image is
contained in a finite union of segments, a contradiction.
-/

open Set Metric Topology Function
open scoped BigOperators

namespace HN.Planar

private theorem isCompact_segment_pair (a b : ℝ × ℝ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image ℝ a b]
  exact isCompact_Icc.image (by fun_prop)

/-- A segment in the plane has empty interior. -/
theorem interior_segment_pair (a b : ℝ × ℝ) : interior (segment ℝ a b) = ∅ := by
  by_contra he
  have hn := nonempty_iff_ne_empty.mpr he
  let l := affineSpan ℝ ({a, b} : Set (ℝ × ℝ))
  have hs : segment ℝ a b ⊆ l :=
    l.convex.segment_subset (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b)
  have htop : affineSpan ℝ (interior (segment ℝ a b)) = ⊤ := isOpen_interior.affineSpan_eq_top hn
  have hl : l = ⊤ := top_unique (htop ▸ (affineSpan_le.mpr (interior_subset.trans hs)))
  have hv := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (ℝ × ℝ) (ℝ × ℝ) hl
  rw [vectorSpan_pair] at hv
  have hr : Module.finrank ℝ (Submodule.span ℝ ({a -ᵥ b} : Set (ℝ × ℝ))) ≤ 1 :=
    (finrank_span_le_card _).trans (by simp)
  rw [hv, finrank_top, Module.finrank_prod, Module.finrank_self] at hr
  omega

/-- A finite union of segments in the plane has empty interior. -/
theorem interior_iUnion_segments {ι : Type*} [Finite ι] (a b : ι → ℝ × ℝ) :
    interior (⋃ i, segment ℝ (a i) (b i)) = ∅ := by
  rw [interior_eq_empty_iff_dense_compl, compl_iUnion]
  exact dense_iInter_of_isOpen (fun i => (isCompact_segment_pair (a i) (b i)).isClosed.isOpen_compl)
    (fun i => interior_eq_empty_iff_dense_compl.mp (interior_segment_pair (a i) (b i)))

private noncomputable def poleCoord (U S T : Set Square) : ℝ := by
  classical
  exact if (U ∩ S).Nonempty then 0 else if (U ∩ T).Nonempty then 1 else 1 / 2

private theorem poleCoord_mem (U S T : Set Square) : poleCoord U S T ∈ Icc (0 : ℝ) 1 := by
  classical
  unfold poleCoord
  split_ifs <;> norm_num

private theorem poleCoord_left {U S T : Set Square} (h : (U ∩ S).Nonempty) : poleCoord U S T = 0 := by
  classical
  simp [poleCoord, h]

private theorem poleCoord_right {U S T : Set Square}
    (h : ¬ ((U ∩ S).Nonempty ∧ (U ∩ T).Nonempty)) (ht : (U ∩ T).Nonempty) : poleCoord U S T = 1 := by
  classical
  have hs : ¬ (U ∩ S).Nonempty := fun hs => h ⟨hs, ht⟩
  simp [poleCoord, ht, hs]

private theorem square_cover_triple_finite {ι : Type*} [Fintype ι] (U : ι → Set Square)
    (ho : ∀ i, IsOpen (U i)) (hcover : ∀ x : Square, ∃ i, x ∈ U i)
    (hLR : ∀ i, ¬ (((U i) ∩ leftSide).Nonempty ∧ ((U i) ∩ rightSide).Nonempty))
    (hBT : ∀ i, ¬ (((U i) ∩ bottomSide).Nonempty ∧ ((U i) ∩ topSide).Nonempty)) :
    ∃ x : Square, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ U i ∧ x ∈ U j ∧ x ∈ U k := by
  classical
  by_contra hnot
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun x _ => mem_iUnion.mpr (hcover x))
  have hw (x : Square) : ∑ i, ρ i x = 1 :=
    ρ.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
  have hsub {i : ι} {x : Square} (h : ρ i x ≠ 0) : x ∈ U i := hρ i (subset_closure h)
  let p (i : ι) := (poleCoord (U i) leftSide rightSide, poleCoord (U i) bottomSide topSide)
  have hp (i : ι) : p i ∈ unitBox := ⟨poleCoord_mem _ _ _, poleCoord_mem _ _ _⟩
  let F (x : Square) : ℝ × ℝ := ∑ i, ρ i x • p i
  have h₁ (x : Square) : (F x).1 = ∑ i, ρ i x * (p i).1 := by simp [F, Prod.fst_sum]
  have h₂ (x : Square) : (F x).2 = ∑ i, ρ i x * (p i).2 := by simp [F, Prod.snd_sum]
  have hcoord (x : Square) (a : ι → ℝ) (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) :
      (∑ i, ρ i x * a i) ∈ Icc (0 : ℝ) 1 := ⟨
    Finset.sum_nonneg fun i _ => mul_nonneg (ρ.nonneg i x) (ha i).1,
    calc
      _ ≤ ∑ i, ρ i x := Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (ρ.nonneg i x) (ha i).2
      _ = 1 := hw x⟩
  have hF (x : Square) : F x ∈ unitBox := by
    refine ⟨?_, ?_⟩
    · rw [mem_Icc]
      rw [h₁]
      exact hcoord x (fun i => (p i).1) (fun i => (hp i).1)
    · rw [mem_Icc]
      rw [h₂]
      exact hcoord x (fun i => (p i).2) (fun i => (hp i).2)
  let G (x : Square) : Square := ⟨F x, hF x⟩
  have hcG : Continuous G := (continuous_finsetSum _ fun i _ => (ρ i).continuous.smul
    continuous_const).subtype_mk hF
  have hside (x : Square) (a : ι → ℝ) (c : ℝ) (ha : ∀ i, x ∈ U i → a i = c) :
      (∑ i, ρ i x * a i) = c := by
    calc
      _ = ∑ i, ρ i x * c := Finset.sum_congr rfl fun i _ => by
        by_cases h : ρ i x = 0
        · simp [h]
        · rw [ha i (hsub h)]
      _ = c := by rw [← Finset.sum_mul, hw, one_mul]
  have honto := surjective_of_square_side_preserving hcG
    (fun x hx => (h₁ x).trans (hside x _ 0 (fun _ hi => poleCoord_left ⟨x, hi, hx⟩)))
    (fun x hx => (h₁ x).trans (hside x _ 1 (fun i hi => poleCoord_right (hLR i) ⟨x, hi, hx⟩)))
    (fun x hx => (h₂ x).trans (hside x _ 0 (fun _ hi => poleCoord_left ⟨x, hi, hx⟩)))
    (fun x hx => (h₂ x).trans (hside x _ 1 (fun i hi => poleCoord_right (hBT i) ⟨x, hi, hx⟩)))
  have hseg (x : Square) : ∃ i j, F x ∈ segment ℝ (p i) (p j) := by
    let S := ρ.finsupport x
    have hs : ∑ i ∈ S, ρ i x = 1 := ρ.sum_finsupport (mem_univ x)
    have hc₂ : S.card ≤ 2 := by
      by_contra! h
      obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := Finset.two_lt_card.mp h
      exact hnot ⟨x, i, j, k, hij, hik, hjk,
        hsub ((ρ.mem_finsupport x).mp hi), hsub ((ρ.mem_finsupport x).mp hj),
        hsub ((ρ.mem_finsupport x).mp hk)⟩
    have hc₀ : S.card ≠ 0 := fun he => by
      rw [Finset.card_eq_zero.mp he, Finset.sum_empty] at hs
      exact zero_ne_one hs
    have hFsum : F x = ∑ i ∈ S, ρ i x • p i := by
      apply (Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => ?_)).symm
      have hzero : ρ i x = 0 := not_not.mp (fun h => hi ((ρ.mem_finsupport x).mpr h))
      simp [hzero]
    have hc : S.card = 1 ∨ S.card = 2 := by omega
    rcases hc with hs₁ | hs₂
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs₁
      rw [hi, Finset.sum_singleton] at hs
      exact ⟨i, i, by rw [hFsum, hi, Finset.sum_singleton, hs, one_smul]; exact left_mem_segment _ _ _⟩
    · obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp hs₂
      rw [he, Finset.sum_pair hij] at hs
      refine ⟨i, j, ρ i x, ρ j x, ρ.nonneg _ _, ρ.nonneg _ _, hs, ?_⟩
      rw [hFsum, he, Finset.sum_pair hij]
  let V : Set (ℝ × ℝ) := ⋃ ij : ι × ι, segment ℝ (p ij.1) (p ij.2)
  have hV : unitBox ⊆ V := by
    intro y hy
    obtain ⟨x, hx⟩ := honto (⟨y, hy⟩ : Square)
    have hxv : F x = y := congrArg Subtype.val hx
    obtain ⟨i, j, hij⟩ := hseg x
    exact mem_iUnion.mpr ⟨(i, j), hxv ▸ hij⟩
  have hVint : interior V = ∅ := interior_iUnion_segments _ _
  have hmin : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ interior unitBox := by
    rw [unitBox, interior_prod_eq, interior_Icc]
    norm_num
  have he := interior_mono hV hmin
  rwa [hVint] at he

/-- Lebesgue's square covering lemma: if no member of an open cover meets opposite sides,
then some point belongs to at least three distinct members. No finiteness assumption on the
indexed family is required. -/
theorem square_cover_triple {ι : Type*} (U : ι → Set Square)
    (ho : ∀ i, IsOpen (U i)) (hcover : ∀ x : Square, ∃ i, x ∈ U i)
    (hLR : ∀ i, ¬ (((U i) ∩ leftSide).Nonempty ∧ ((U i) ∩ rightSide).Nonempty))
    (hBT : ∀ i, ¬ (((U i) ∩ bottomSide).Nonempty ∧ ((U i) ∩ topSide).Nonempty)) :
    ∃ x : Square, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x ∈ U i ∧ x ∈ U j ∧ x ∈ U k := by
  classical
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ => mem_iUnion.mpr (hcover x))
  obtain ⟨x, i, j, k, hij, hik, hjk, hi, hj, hk⟩ := square_cover_triple_finite
    (fun i : s => U i) (fun i => ho i) (fun x => by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
      exact ⟨⟨i, hi⟩, hx⟩) (fun i => hLR i) (fun i => hBT i)
  exact ⟨x, i, j, k, fun h => hij (Subtype.ext h), fun h => hik (Subtype.ext h),
    fun h => hjk (Subtype.ext h), hi, hj, hk⟩

/-- Complex chart for a square with one vertex `o` and side vector `v`; the other side
vector at `o` is `v * Complex.I`. -/
noncomputable def squareChart (o v : ℂ) (x : Square) : ℂ :=
  o + v * Complex.equivRealProd.symm x.val

theorem continuous_squareChart (o v : ℂ) : Continuous (squareChart o v) :=
  continuous_const.add (continuous_const.mul
    (Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val))

/-- A possibly rotated closed square in the complex plane. Its side length is `‖v‖`. -/
def complexSquare (o v : ℂ) : Set ℂ := range (squareChart o v)

theorem isCompact_complexSquare (o v : ℂ) : IsCompact (complexSquare o v) :=
  isCompact_range (continuous_squareChart o v)

/-- The distance formula uses the complex Euclidean norm, not the product max norm. -/
theorem dist_squareChart (o v : ℂ) (x y : Square) :
    dist (squareChart o v x) (squareChart o v y) =
      ‖v‖ * ‖Complex.equivRealProd.symm x.val - Complex.equivRealProd.symm y.val‖ := by
  rw [dist_eq_norm, squareChart, squareChart,
    show o + v * Complex.equivRealProd.symm x.val - (o + v * Complex.equivRealProd.symm y.val) =
      v * (Complex.equivRealProd.symm x.val - Complex.equivRealProd.symm y.val) by ring,
    norm_mul]

theorem sideLength_le_dist_of_left_right {o v : ℂ} {x y : Square}
    (hx : x ∈ leftSide) (hy : y ∈ rightSide) : ‖v‖ ≤ dist (squareChart o v x) (squareChart o v y) := by
  rw [dist_squareChart]
  have h := Complex.abs_re_le_norm (Complex.equivRealProd.symm x.val - Complex.equivRealProd.symm y.val)
  have hreal : (Complex.equivRealProd.symm x.val - Complex.equivRealProd.symm y.val).re = -1 := by
    change x.val.1 - y.val.1 = -1
    rw [show x.val.1 = 0 from hx, show y.val.1 = 1 from hy, zero_sub]
  rw [hreal, abs_neg, abs_one] at h
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (norm_nonneg v)

theorem sideLength_le_dist_of_bottom_top {o v : ℂ} {x y : Square}
    (hx : x ∈ bottomSide) (hy : y ∈ topSide) : ‖v‖ ≤ dist (squareChart o v x) (squareChart o v y) := by
  rw [dist_squareChart]
  have h := Complex.abs_im_le_norm (Complex.equivRealProd.symm x.val - Complex.equivRealProd.symm y.val)
  have him : (Complex.equivRealProd.symm x.val - Complex.equivRealProd.symm y.val).im = -1 := by
    change x.val.2 - y.val.2 = -1
    rw [show x.val.2 = 0 from hx, show y.val.2 = 1 from hy, zero_sub]
  rw [him, abs_neg, abs_one] at h
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (norm_nonneg v)

/-- An open cover of a complex square by sets of Euclidean diameter strictly less than the
side length must have a triple overlap. Openness is relative to the closed square. -/
theorem complexSquare_small_cover_triple {ι : Type*} {o v : ℂ}
    (U : ι → Set (complexSquare o v)) (ho : ∀ i, IsOpen (U i))
    (hcover : ∀ z : complexSquare o v, ∃ i, z ∈ U i)
    (hdiam : ∀ i, Metric.diam ((Subtype.val : complexSquare o v → ℂ) '' U i) < ‖v‖) :
    ∃ z : complexSquare o v, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ z ∈ U i ∧ z ∈ U j ∧ z ∈ U k := by
  let e (x : Square) : complexSquare o v := ⟨squareChart o v x, mem_range_self x⟩
  have he : Continuous e := (continuous_squareChart o v).subtype_mk _
  let V i := e ⁻¹' U i
  have hdist (i : ι) {x y : Square} (hx : x ∈ V i) (hy : y ∈ V i) :
      dist (squareChart o v x) (squareChart o v y) < ‖v‖ := by
    have hb : Bornology.IsBounded ((Subtype.val : complexSquare o v → ℂ) '' U i) :=
      (isCompact_complexSquare o v).isBounded.subset (by rintro _ ⟨z, _, rfl⟩; exact z.2)
    exact (dist_le_diam_of_mem hb (mem_image_of_mem Subtype.val hx) (mem_image_of_mem Subtype.val hy)).trans_lt
      (hdiam i)
  obtain ⟨x, i, j, k, hij, hik, hjk, hi, hj, hk⟩ := square_cover_triple V
    (fun i => (ho i).preimage he) (fun x => hcover (e x))
    (by rintro i ⟨⟨x, hx, hl⟩, ⟨y, hy, hr⟩⟩; exact (hdist i hx hy).not_ge (sideLength_le_dist_of_left_right hl hr))
    (by rintro i ⟨⟨x, hx, hb⟩, ⟨y, hy, ht⟩⟩; exact (hdist i hx hy).not_ge (sideLength_le_dist_of_bottom_top hb ht))
  exact ⟨e x, i, j, k, hij, hik, hjk, hi, hj, hk⟩

/-- The coordinate chart identifies the coordinate square with any nondegenerate complex square. -/
noncomputable def complexSquareHomeomorph (o v : ℂ) (hv : v ≠ 0) : Square ≃ₜ complexSquare o v := by
  let f (x : Square) : complexSquare o v := ⟨squareChart o v x, mem_range_self x⟩
  have hcont : Continuous f := (continuous_squareChart o v).subtype_mk _
  have hi : Injective f := by
    intro x y h
    apply Subtype.ext
    apply Complex.equivRealProd.symm.injective
    apply mul_left_cancel₀ hv
    apply add_left_cancel (a := o)
    exact congrArg Subtype.val h
  have hs : Surjective f := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩) hcont

/-- The diameter condition in the covering lemma only needs to hold for connected components
of the cover members. Distinct components of one member do not increase the multiplicity. -/
theorem complexSquare_component_small_cover_triple {ι : Type*} {o v : ℂ} (hv : v ≠ 0)
    (U : ι → Set (complexSquare o v)) (ho : ∀ i, IsOpen (U i))
    (hcover : ∀ z : complexSquare o v, ∃ i, z ∈ U i)
    (hdiam : ∀ i z, z ∈ U i →
      Metric.diam ((Subtype.val : complexSquare o v → ℂ) '' connectedComponentIn (U i) z) < ‖v‖) :
    ∃ z : complexSquare o v, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ z ∈ U i ∧ z ∈ U j ∧ z ∈ U k := by
  let Q := complexSquare o v
  have : LocallyPathConnectedSpace Q := (complexSquareHomeomorph o v hv).symm.isOpenEmbedding.locallyPathConnectedSpace
  let J := {a : ι × Set Q // ∃ z ∈ U a.1, a.2 = connectedComponentIn (U a.1) z}
  let W (a : J) : Set Q := a.val.2
  have hW (a : J) : ∃ z ∈ U a.val.1, W a = connectedComponentIn (U a.val.1) z := a.2
  have hs (a : J) : W a ⊆ U a.val.1 := by
    obtain ⟨z, _, hz⟩ := hW a
    rw [hz]
    exact connectedComponentIn_subset _ _
  obtain ⟨z, a, b, c, hab, hac, hbc, ha, hb, hc⟩ := complexSquare_small_cover_triple W
    (fun a => by obtain ⟨z, _, hz⟩ := hW a; rw [hz]; exact (ho a.val.1).connectedComponentIn)
    (fun z => by
      obtain ⟨i, hi⟩ := hcover z
      exact ⟨⟨(i, connectedComponentIn (U i) z), z, hi, rfl⟩, mem_connectedComponentIn hi⟩)
    (fun a => by obtain ⟨z, hz, he⟩ := hW a; rw [he]; exact hdiam _ _ hz)
  have hinj {a b : J} (ha : z ∈ W a) (hb : z ∈ W b) (he : a.val.1 = b.val.1) : a = b := by
    apply Subtype.ext
    apply Prod.ext he
    obtain ⟨x, _, hx⟩ := hW a
    obtain ⟨y, _, hy⟩ := hW b
    change W a = W b
    rw [hx] at ha ⊢
    rw [hy] at hb ⊢
    rw [connectedComponentIn_eq ha, connectedComponentIn_eq hb, he]
  exact ⟨z, a.val.1, b.val.1, c.val.1, fun h => hab (hinj ha hb h), fun h => hac (hinj ha hc h),
    fun h => hbc (hinj hb hc h), hs a ha, hs b hb, hs c hc⟩

end HN.Planar
