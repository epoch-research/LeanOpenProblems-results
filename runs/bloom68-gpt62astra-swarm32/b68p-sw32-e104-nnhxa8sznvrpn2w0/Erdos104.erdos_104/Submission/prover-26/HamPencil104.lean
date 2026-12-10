import Submission.HamBase104

/-!
# Two good segments for a one-row change

For an injective tuple containing the active label, its minor is a linear form
in the active row. For distinct supports the two forms can be separated by a
fixed row belonging to just one support. We use this to avoid, simultaneously,
coincident crossings for the two pencils through the prescribed endpoints.
-/

namespace Erdos104.Ham.Geometry

open Finset Function
open Erdos104.Ham.Partition (Vec GeneralPosition)

noncomputable section

variable {n : ℕ} {α : Type*}

/-- An injective tuple with the position of the active label marked. -/
private structure PencilTuple (n : ℕ) (a : α) where
  e : Fin (n+1) ↪ α
  i : Fin (n+1)
  hit : e i = a

private instance [Finite α] (a : α) : Finite (PencilTuple n a) :=
  Finite.of_injective (fun p : PencilTuple n a => (p.e, p.i)) (by
    rintro ⟨e, i, _⟩ ⟨f, j, _⟩ h; cases h; rfl)

/-- The determinant as a linear form in the marked row. -/
private def PencilTuple.form {a : α} (p : PencilTuple n a) (V : α → Vec (n+1)) :
    Module.Dual ℝ (Vec (n+1)) where
  toFun z := ((Matrix.of fun k j => V (p.e k) j).updateRow p.i z).det
  map_add' := Matrix.det_updateRow_add _ _
  map_smul' := Matrix.det_updateRow_smul _ _

variable [DecidableEq α]

private theorem PencilTuple.minor_update {a : α} (p : PencilTuple n a) (V : α → Vec (n+1))
    (z : Vec (n+1)) : minor (update V a z) p.e = p.form V z := by
  change (Matrix.of fun k j => update V a z (p.e k) j).det =
    ((Matrix.of fun k j => V (p.e k) j).updateRow p.i z).det
  apply congrArg Matrix.det
  ext k j
  by_cases h : k = p.i
  · subst k; simp [p.hit]
  · have hk : p.e k ≠ a := fun hk => h (p.e.injective (hk.trans p.hit.symm))
    simp [h, hk]

private theorem PencilTuple.form_ne {a : α} (p : PencilTuple n a) (V : α → Vec (n+1))
    (z : Vec (n+1)) (h : GeneralPosition (update V a z)) : p.form V z ≠ 0 := by
  rw [← p.minor_update]
  exact minor_ne _ h p.e p.e.injective

private lemma minor_update_miss (V : α → Vec (n+1)) {a : α} (z : Vec (n+1))
    {e : Fin (n+1) → α} (h : ∀ k, e k ≠ a) : minor (update V a z) e = minor V e := by
  apply congrArg Matrix.det
  ext k j; simp [h]

/-- Substituting a row whose label is fresh gives another injective minor. -/
private theorem PencilTuple.form_fresh {a : α} (p : PencilTuple n a) (V : α → Vec (n+1))
    (hV : GeneralPosition V) {b : α} (hb : b ∉ tupleSet p.e) : p.form V (V b) ≠ 0 := by
  let f := p.e.setValue p.i b
  have h : p.form V (V b) = minor V f := by
    change ((Matrix.of fun k j => V (p.e k) j).updateRow p.i (V b)).det = _
    apply congrArg Matrix.det
    ext k j
    by_cases hk : k = p.i
    · subst k; simp [f]
    · have hkb : p.e k ≠ b := by
        rintro rfl; exact hb (mem_image_of_mem p.e (mem_univ k))
      simp [hk, f, Embedding.setValue_eq_of_ne hk hkb]
  rw [h]
  exact minor_ne V hV f f.injective

/-- Cross-multiply the two endpoint ratios, leaving the other endpoint free. -/
private def pencilCross {a : α} (V : α → Vec (n+1)) (u : Vec (n+1)) (p q : PencilTuple n a) :
    Module.Dual ℝ (Vec (n+1)) :=
  p.form V u • q.form V - q.form V u • p.form V

omit [DecidableEq α] in
private theorem pencilCross_apply {a : α} (V : α → Vec (n+1)) (u : Vec (n+1))
    (p q : PencilTuple n a) (z : Vec (n+1)) :
    pencilCross V u p q z = p.form V u * q.form V z - q.form V u * p.form V z := rfl

private theorem pencilCross_witness {a : α} (V : α → Vec (n+1)) (hV : GeneralPosition V)
    (u : Vec (n+1)) (hu : GeneralPosition (update V a u)) (p q : PencilTuple n a)
    (hpq : tupleSet p.e ≠ tupleSet q.e) : ∃ z, pencilCross V u p q z ≠ 0 := by
  have card_eq (r : PencilTuple n a) : (tupleSet r.e).card = n+1 := by
    simp [tupleSet, card_image_of_injective _ r.e.injective]
  have hsub : ¬ tupleSet q.e ⊆ tupleSet p.e := fun h =>
    hpq (eq_of_subset_of_card_le h (by rw [card_eq, card_eq])).symm
  obtain ⟨b, hbq, hbp⟩ := Finset.not_subset.mp hsub
  obtain ⟨k, _, hk⟩ := mem_image.mp hbq
  have hki : k ≠ q.i := by
    rintro rfl
    apply hbp
    exact mem_image.mpr ⟨p.i, mem_univ _, p.hit.trans (q.hit.symm.trans hk)⟩
  have hq : q.form V (V b) = 0 := by
    rw [← hk]
    exact Matrix.det_updateRow_eq_zero (M := Matrix.of fun k j => V (q.e k) j) hki
  refine ⟨V b, ?_⟩
  rw [pencilCross_apply, hq, mul_zero, zero_sub, neg_ne_zero]
  exact mul_ne_zero (q.form_ne V u hu) (p.form_fresh V hV hbp)

private theorem seg_updates (V : α → Vec (n+1)) (a : α) (u v : Vec (n+1)) (s : ℝ) :
    seg (update V a u) (update V a v) s = update V a ((1-s) • u + s • v) := by
  funext b j
  by_cases h : b = a
  · subst b; simp [seg, Pi.smul_apply]
  · simp [seg, h]; ring

private theorem affineMinor_updates (V : α → Vec (n+1)) (a : α) (u v : Vec (n+1))
    (e : Fin (n+1) → α) (he : Injective e) (s : ℝ) :
    minor (seg (update V a u) (update V a v) s) e =
      (1-s) * minor (update V a u) e + s * minor (update V a v) e := by
  rw [seg_updates]
  by_cases h : ∃ i, e i = a
  · obtain ⟨i, hi⟩ := h
    let p : PencilTuple n a := ⟨⟨e, he⟩, i, hi⟩
    change minor _ p.e = (1-s) * minor _ p.e + s * minor _ p.e
    simp only [p.minor_update, map_add, map_smul, smul_eq_mul]
  · push Not at h
    rw [minor_update_miss _ _ h, minor_update_miss _ _ h, minor_update_miss _ _ h]
    ring

/-- A singular support must contain the moving row: the other minors are fixed. -/
private theorem singular_updates {a : α} (V : α → Vec (n+1)) (hV : GeneralPosition V)
    (u v : Vec (n+1)) (s : ℝ) {H : Finset α}
    (hH : singular (seg (update V a u) (update V a v) s) H) :
    ∃ p : PencilTuple n a, tupleSet p.e = H ∧ (1-s) * p.form V u + s * p.form V v = 0 := by
  obtain ⟨e, he, rfl, h₀⟩ := hH
  rw [seg_updates] at h₀
  by_cases h : ∃ i, e i = a
  · obtain ⟨i, hi⟩ := h
    let p : PencilTuple n a := ⟨⟨e, he⟩, i, hi⟩
    refine ⟨p, rfl, ?_⟩
    change minor _ p.e = 0 at h₀
    simpa only [p.minor_update, map_add, map_smul, smul_eq_mul] using h₀
  · push Not at h
    rw [minor_update_miss _ _ h] at h₀
    exact (minor_ne V hV e he h₀).elim

private theorem goodSegment_updates {a : α} (V : α → Vec (n+1)) (hV : GeneralPosition V)
    (u v : Vec (n+1)) (hu : GeneralPosition (update V a u)) (hv : GeneralPosition (update V a v))
    (hcross : ∀ p q : PencilTuple n a, tupleSet p.e ≠ tupleSet q.e → pencilCross V u p q v ≠ 0) :
    IsGoodSegment (update V a u) (update V a v) := by
  refine ⟨hu, hv, affineMinor_updates V a u v, ?_⟩
  intro s _ H hH K hK
  obtain ⟨p, rfl, hp⟩ := singular_updates V hV u v s hH
  obtain ⟨q, rfl, hq⟩ := singular_updates V hV u v s hK
  by_contra hpq
  apply hcross p q hpq
  rw [pencilCross_apply]
  linear_combination (q.form V v - q.form V u) * hp - (p.form V v - p.form V u) * hq

private theorem gp_update_of_forall_form {a : α} (V : α → Vec (n+1)) (hV : GeneralPosition V)
    (z : Vec (n+1)) (hz : ∀ p : PencilTuple n a, p.form V z ≠ 0) :
    GeneralPosition (update V a z) := by
  intro e he
  apply Matrix.linearIndependent_rows_of_det_ne_zero
  change minor (update V a z) e ≠ 0
  by_cases h : ∃ i, e i = a
  · obtain ⟨i, hi⟩ := h
    let p : PencilTuple n a := ⟨⟨e, he⟩, i, hi⟩
    change minor (update V a z) p.e ≠ 0
    rw [p.minor_update]
    exact hz p
  · push Not at h
    rw [minor_update_miss _ _ h]
    exact minor_ne V hV e he

/-- When `V` and `W` agree off `a`, one can change just row `a` to make a
common intermediate endpoint for two good segments. -/
theorem exists_two_goodSegments_update [Finite α] (V W : α → Vec (n+1))
    (hV : GeneralPosition V) (hW : GeneralPosition W) (a : α)
    (hoff : ∀ x, x ≠ a → V x = W x) :
    ∃ z : Vec (n+1), IsGoodSegment V (update V a z) ∧ IsGoodSegment (update V a z) W := by
  have hEqW : update V a (W a) = W := update_eq_iff.mpr ⟨rfl, hoff⟩
  have hu : GeneralPosition (update V a (V a)) := by simpa using hV
  have hv : GeneralPosition (update V a (W a)) := hEqW.symm ▸ hW
  -- Only pairs with distinct supports can cause a violation of simplicity.
  let P := {t : PencilTuple n a × PencilTuple n a // tupleSet t.1.e ≠ tupleSet t.2.e}
  let F : PencilTuple n a ⊕ P ⊕ P → Module.Dual ℝ (Vec (n+1))
    | .inl p => p.form V
    | .inr (.inl t) => pencilCross V (V a) t.val.1 t.val.2
    | .inr (.inr t) => pencilCross V (W a) t.val.1 t.val.2
  have hF (i) : ∃ x, F i x ≠ 0 := by
    rcases i with p | t | t
    · exact ⟨V a, p.form_ne V (V a) hu⟩
    · exact pencilCross_witness V hV (V a) hu _ _ t.property
    · exact pencilCross_witness V hV (W a) hv _ _ t.property
  obtain ⟨z, hz⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists F hF
  have hZ := gp_update_of_forall_form V hV z (fun p : PencilTuple n a => hz (.inl p))
  refine ⟨z, ?_, ?_⟩
  · have hs := goodSegment_updates V hV (V a) z hu hZ (fun p q hpq =>
        hz (.inr (.inl ⟨(p, q), hpq⟩)))
    simpa only [update_eq_self] using hs
  · rw [← hEqW]
    apply goodSegment_updates V hV z (W a) hZ hv
    intro p q hpq h
    apply hz (.inr (.inr ⟨(p, q), hpq⟩))
    change pencilCross V (W a) p q z = 0
    rw [pencilCross_apply] at h ⊢
    linear_combination -h

/-- Any two general-position configurations differing in at most one row admit
an intermediate configuration joined to both by good segments. -/
theorem exists_two_goodSegments [Finite α] (V W : α → Vec (n+1))
    (hV : GeneralPosition V) (hW : GeneralPosition W)
    (h : ∃ a, ∀ x, x ≠ a → V x = W x) :
    ∃ Z : α → Vec (n+1), IsGoodSegment V Z ∧ IsGoodSegment Z W := by
  obtain ⟨a, hoff⟩ := h
  obtain ⟨z, hz₀, hz₁⟩ := exists_two_goodSegments_update V W hV hW a hoff
  exact ⟨update V a z, hz₀, hz₁⟩

end
end Erdos104.Ham.Geometry
