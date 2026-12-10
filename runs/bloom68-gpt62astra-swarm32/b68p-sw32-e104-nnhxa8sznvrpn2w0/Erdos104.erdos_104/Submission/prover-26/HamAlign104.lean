import Submission.HamBase104

/-!
# Alignment at a singular configuration

The two determinant tests vanish on all the rows indexed by the event set.
An outside label completes a hit tuple to a basis; comparing the tests on this
basis determines their ratio on every vector.
-/

namespace Erdos104.Ham.Geometry

open Finset
open Erdos104.Ham.Partition (Vec)

noncomputable section

variable {n : ℕ} {α : Type*} [DecidableEq α]

/-- Singularity does not depend on the ordering of the labels of `H`. -/
lemma minor_zero_of_singular_tuple {V : α → Vec (n+1)} {H : Finset α}
    (hs : singular V H) {e : Fin (n+1) → α} (he : Function.Injective e)
    (heH : tupleSet e = H) : minor V e = 0 := by
  obtain ⟨f, hf, hfH, hzero⟩ := hs
  have hr : Set.range e = Set.range f := by
    simpa only [tupleSet, coe_image, coe_univ, Set.image_univ] using
      congrArg (fun s : Finset α => (s : Set α)) (heH.trans hfH.symm)
  by_contra hne
  have hli : LinearIndependent ℝ (V ∘ e) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of fun i j => V (e i) j) hne
  have h := (linearIndepOn_range_iff he V).2 hli
  rw [hr] at h
  let M := Matrix.of fun i j => V (f i) j
  have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp
    ((linearIndepOn_range_iff hf V).1 h)
  exact (M.isUnit_iff_isUnit_det.mp hM).ne_zero hzero

/-- The determinant with the last row left free. -/
private def rowForm (V : α → Vec (n+1)) (t : Fin n → α) : Module.Dual ℝ (Vec (n+1)) :=
  Matrix.detRowAlternating.toMultilinearMap.curryRight (V ∘ t)

omit [DecidableEq α] in
private lemma rowForm_label (V : α → Vec (n+1)) (t : Fin n → α) (z : α) :
    rowForm V t (V z) = detRow V t z := by
  change Matrix.detRowAlternating (Fin.snoc (V ∘ t) (V z)) =
    Matrix.detRowAlternating (V ∘ Fin.snoc t z)
  rw [Fin.comp_snoc]

private lemma detRow_zero_on_hit {V : α → Vec (n+1)} {H : Finset α} {t : Fin n → α}
    {a : α} (hs : singular V H) (ht : Function.Injective t) (ha : Flip.Hit H t a)
    {z : α} (hz : z ∈ H) : detRow V t z = 0 := by
  rw [← ha.2, mem_insert] at hz
  rcases hz with rfl | hz
  · exact minor_zero_of_singular_tuple hs (snoc_inj ht ha.1) ((tupleSet_snoc _ _).trans ha.2)
  · exact detRow_selected hz

private lemma detRow_ne_off_hit {V : α → Vec (n+1)} {H : Finset α} {t : Fin n → α}
    {a : α} (hs : singular V H) (hu : {K : Finset α | singular V K}.Subsingleton)
    (ht : Function.Injective t) (ha : Flip.Hit H t a) {z : α} (hz : z ∉ H) :
    detRow V t z ≠ 0 := by
  have hzt : z ∉ Flip.chosen t := by
    intro h; apply hz; rw [← ha.2]; exact mem_insert_of_mem h
  intro hzero
  have hs' : singular V (tupleSet (Fin.snoc t z)) := ⟨_, snoc_inj ht hzt, rfl, hzero⟩
  have hH : tupleSet (Fin.snoc t z) = H := hu hs' hs
  apply hz
  rw [← hH, tupleSet_snoc]
  exact mem_insert_self _ _

private lemma isign_mul_eq (r x : ℝ) : isign (r*x) = isign r * isign x := by
  have h (a : ℝ) : isign a = (SignType.sign a : ℤ) := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · simp [isign, ha, ha.not_gt]
    · simp [isign]
    · simp [isign, ha]
  simp only [h, sign_mul, SignType.coe_mul]

/-- At a unique singular support, any two hit tuples give the same orientations
away from that support, up to one common choice of sign. -/
lemma align_of_unique_singular (col : α → Fin n) (V : α → Vec (n+1)) {H : Finset α}
    (hs : singular V H) (hu : {H' : Finset α | singular V H'}.Subsingleton) :
    ∀ t u, Flip.Rainbow col t → Flip.Rainbow col u → ∀ a b, Flip.Hit H t a → Flip.Hit H u b →
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z ∉ H, orient V t z = ε * orient V u z := by
  classical
  intro t u ht hu' a b ha hb
  by_cases hall : ∀ z, z ∈ H
  · exact ⟨1, Or.inl rfl, fun z hz => (hz (hall z)).elim⟩
  obtain ⟨w, hw⟩ := not_forall.mp hall
  have htw := detRow_ne_off_hit hs hu (rainbow_inj ht) ha hw
  have huw := detRow_ne_off_hit hs hu (rainbow_inj hu') hb hw
  let r := detRow V t w / detRow V u w
  have hr : r ≠ 0 := div_ne_zero htw huw
  -- The rows of `t` with the extra row `w` form a basis. Compare both tests there.
  have hli : LinearIndependent ℝ (V ∘ Fin.snoc t w) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (V ∘ Fin.snoc t w)) htw
  have hform : rowForm V t = r • rowForm V u := by
    apply (basisOfPiSpaceOfLinearIndependent hli).ext
    intro i
    simp only [coe_basisOfPiSpaceOfLinearIndependent, Function.comp_apply, LinearMap.smul_apply,
      smul_eq_mul, rowForm_label]
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (div_mul_cancel₀ (detRow V t w) huw).symm
    | cast i =>
      have hi : t i ∈ H := by
        rw [← ha.2]; exact mem_insert_of_mem (mem_image_of_mem t (mem_univ i))
      simp only [Fin.snoc_castSucc, detRow_zero_on_hit hs (rainbow_inj ht) ha hi,
        detRow_zero_on_hit hs (rainbow_inj hu') hb hi, mul_zero]
  refine ⟨isign r, ?_, fun z _ => ?_⟩
  · rcases lt_or_gt_of_ne hr with hn | hp
    · exact Or.inr (by simp [isign, hn, hn.not_gt])
    · exact Or.inl (by simp [isign, hp])
  · have hz : detRow V t z = r * detRow V u z := by
      simpa only [LinearMap.smul_apply, smul_eq_mul, rowForm_label] using
        LinearMap.congr_fun hform (V z)
    simp only [orient, hz, isign_mul_eq]

end
end Erdos104.Ham.Geometry
