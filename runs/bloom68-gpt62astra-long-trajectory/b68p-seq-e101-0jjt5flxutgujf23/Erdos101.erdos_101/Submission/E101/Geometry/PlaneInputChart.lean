import FormalConjecturesUtil
import Submission.E101.Sweep.Events

/-! # A separating chart for a finite set of points in the real plane

In the sheared coordinates `(a,b)` a point gives the wire `y = a*t + b`.
The inverse image of this incidence equation at `(t,y)` is an actual affine
line. Thus the *whole* hit finset, even at an unnamed site, counts a trace
in the original plane.
-/
namespace E101.PlaneInput
open EuclideanGeometry Finset Sweep
open scoped Classical
noncomputable section

private def shear (c : ℝ) : ℝ² ≃ₗ[ℝ] ℝ × ℝ where
  toFun p := (p 0 + c * p 1, p 1)
  invFun z := !₂[z.1 - c * z.2, z.2]
  left_inv p := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 + c * p 1 - c * p 1 = p 0
      ring
    · rfl
  right_inv z := by
    apply Prod.ext
    · change z.1 - c * z.2 + c * z.2 = z.1
      ring
    · rfl
  map_add' p q := by
    apply Prod.ext
    · change (p 0 + q 0) + c * (p 1 + q 1) = (p 0 + c * p 1) + (q 0 + c * q 1)
      ring
    · rfl
  map_smul' r p := by
    apply Prod.ext
    · change r * p 0 + c * (r * p 1) = r * (p 0 + c * p 1)
      ring
    · rfl

abbrev vel (S : Finset ℝ²) (c : ℝ) (p : ↥S) : ℝ := p.val 0 + c * p.val 1
abbrev off (S : Finset ℝ²) (p : ↥S) : ℝ := p.val 1

/-- Some shear separates the velocities of *all* points of the sample. -/
theorem exists_separating_shear (S : Finset ℝ²) : ∃ c : ℝ, Function.Injective (vel S c) := by
  let bad (w : ↥S × ↥S) := (w.2.val 0 - w.1.val 0) / (w.1.val 1 - w.2.val 1)
  obtain ⟨c, hc⟩ := (Set.finite_range bad).exists_notMem
  refine ⟨c, ?_⟩
  intro p q he
  by_cases hy : p.val 1 = q.val 1
  · exact Subtype.ext ((shear c).injective (Prod.ext he hy))
  · exfalso
    apply hc
    refine ⟨(p, q), (div_eq_iff (sub_ne_zero.mpr hy)).mpr ?_⟩
    change p.val 0 + c * p.val 1 = q.val 0 + c * q.val 1 at he
    linarith only [he]

/-- The primal line of a dual site, spanned by its points at sheared
abscissas zero and one. -/
def primal (c : ℝ) (v : ℝ × ℝ) : AffineSubspace ℝ ℝ² :=
  affineSpan ℝ {(shear c).symm (0, v.2), (shear c).symm (1, v.2 - v.1)}

private theorem mem_primal (c : ℝ) (v : ℝ × ℝ) (p : ℝ²) :
    p ∈ primal c v ↔ (shear c p).1 * v.1 + (shear c p).2 = v.2 := by
  have coords (r : ℝ) : shear c (AffineMap.lineMap ((shear c).symm (0, v.2))
      ((shear c).symm (1, v.2 - v.1)) r) = (r, v.2 - r * v.1) := by
    rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · change (1 - r) * 0 + r * 1 = r
      ring
    · change (1 - r) * v.2 + r * (v.2 - v.1) = v.2 - r * v.1
      ring
  rw [primal, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, rfl⟩
    rw [coords]
    dsimp only
    ring
  · intro h
    refine ⟨(shear c p).1, (shear c).injective ?_⟩
    rw [coords]
    exact Prod.ext rfl (by linarith only [h])

private theorem hit_iff {S : Finset ℝ²} {c : ℝ} {v : ℝ × ℝ} {p : ↥S} :
    p ∈ hit (vel S c) (off S) v ↔ p.val ∈ primal c v := by
  rw [mem_primal]
  exact mem_filter.trans (and_iff_right (mem_univ p))

/-- Dualizing the meeting of two distinct wires recovers their determining line. -/
theorem exists_site {S : Finset ℝ²} {c : ℝ} (hc : Function.Injective (vel S c))
    {p q : ↥S} (hpq : p ≠ q) : ∃ v, primal c v = affineSpan ℝ {p.val, q.val} := by
  let v := vertex (vel S c) (off S) p q
  have ht : v.1 * (vel S c p - vel S c q) = off S q - off S p :=
    (eq_div_iff (sub_ne_zero.mpr (hc.ne hpq))).mp rfl
  have hp : p.val ∈ primal c v := (mem_primal ..).mpr rfl
  have hq : q.val ∈ primal c v := by
    apply (mem_primal ..).mpr
    change vel S c q * v.1 + off S q = vel S c p * v.1 + off S p
    linear_combination -ht
  exact ⟨v, (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq (Subtype.val_injective.ne hpq)).symm⟩

/-- The wire count is the original set-theoretic trace cardinality. -/
theorem card_hit (S : Finset ℝ²) (c : ℝ) (v : ℝ × ℝ) :
    (hit (vel S c) (off S) v).card = ((primal c v : Set ℝ²) ∩ (S : Set ℝ²)).ncard := by
  have trace : (primal c v : Set ℝ²) ∩ (S : Set ℝ²) =
      Subtype.val '' (hit (vel S c) (off S) v : Set ↥S) := by
    ext z
    constructor
    · rintro ⟨hz, hzS⟩
      exact ⟨⟨z, hzS⟩, hit_iff.mpr hz, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hit_iff.mp hp, p.property⟩
  rw [trace, Subtype.val_injective.injOn.ncard_image, Set.ncard_coe_finset]

/-- Five hits anywhere would give a forbidden five-point collinear subset of `S`. -/
theorem hit_cap (S : Finset ℝ²) (hS : NonCollinearFor 5 (S : Set ℝ²)) (c : ℝ) (v : ℝ × ℝ) :
    (hit (vel S c) (off S) v).card ≤ 4 := by
  rw [card_hit]
  by_contra! h
  obtain ⟨T, hsub, hT⟩ := Set.exists_subset_card_eq (n := 5) h
  have hline : Collinear ℝ (primal c v : Set ℝ²) := by
    rw [primal, collinear_iff_rank_le_one, ← direction_affineSpan,
      AffineSubspace.affineSpan_coe, direction_affineSpan]
    exact collinear_pair ..
  exact hS T (hsub.trans Set.inter_subset_right) ((S.finite_toSet.inter_of_right _).subset hsub)
    hT (hline.subset (hsub.trans Set.inter_subset_left))

end
end E101.PlaneInput
