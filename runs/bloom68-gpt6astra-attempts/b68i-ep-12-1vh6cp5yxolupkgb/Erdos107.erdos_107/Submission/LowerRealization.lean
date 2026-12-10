import Submission.LowerJoin

/-!
# Realization of separated joins by translations

First translate the right child horizontally beyond the left child, then choose
its vertical translation above finitely many secant thresholds. Internal
orientations, cardinalities, and profile bounds are unchanged.
-/

open EuclideanGeometry
namespace ESLower

lemma exists_finset_strict_bound {α : Type*} (S : Finset α) (f : α → ℝ) :
    ∃ M : ℝ, ∀ p ∈ S, f p < M := by
  classical
  obtain ⟨M, hM⟩ := (S.image f).exists_le
  refine ⟨M + 1, ?_⟩
  intro p hp
  exact (hM _ (Finset.mem_image_of_mem _ hp)).trans_lt (lt_add_one M)

noncomputable def shift (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

@[simp] lemma shift_zero (x y : ℝ) : shift x y 0 = x := rfl
@[simp] lemma shift_one (x y : ℝ) : shift x y 1 = y := rfl

lemma orient_shift_right (x y : ℝ) (a b c : ℝ²) :
    orient a b (shift x y + c) = orient a b (shift x 0 + c) + (b 0 - a 0) * y := by
  simp only [orient, ESExistence.turn, PiLp.add_apply, shift_zero, shift_one]
  ring

lemma orient_shift_two (x y : ℝ) (a b c : ℝ²) :
    orient a (shift x y + b) (shift x y + c) =
      orient a (shift x 0 + b) (shift x 0 + c) - (c 0 - b 0) * y := by
  simp only [orient, ESExistence.turn, PiLp.add_apply, shift_zero, shift_one]
  ring

/-- Every pair of finite planar configurations has a translated high join. -/
lemma exists_highJoin (L R : Finset ℝ²) :
    ∃ v : ℝ², HighJoin L (R.image (fun p => v + p)) := by
  classical
  obtain ⟨X, hX⟩ := exists_finset_strict_bound (L ×ˢ R)
    (fun p : ℝ² × ℝ² => p.1 0 - p.2 0)
  obtain ⟨Y₁, hY₁⟩ := exists_finset_strict_bound (L ×ˢ (L ×ˢ R))
    (fun p : ℝ² × (ℝ² × ℝ²) =>
      -orient p.1 p.2.1 (shift X 0 + p.2.2) / (p.2.1 0 - p.1 0))
  obtain ⟨Y₂, hY₂⟩ := exists_finset_strict_bound (L ×ˢ (R ×ˢ R))
    (fun p : ℝ² × (ℝ² × ℝ²) =>
      orient p.1 (shift X 0 + p.2.1) (shift X 0 + p.2.2) / (p.2.2 0 - p.2.1 0))
  let Y := max Y₁ Y₂
  refine ⟨shift X Y, ?_, ?_, ?_⟩
  · intro p hp q hq
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    have hh := hX (p, q') (Finset.mem_product.mpr ⟨hp, hq'⟩)
    change p 0 < X + q' 0
    dsimp at hh
    linarith
  · intro p hp q hq t ht hpq
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
    have hh := (hY₁ (p, q, t')
      (Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, ht'⟩⟩)).trans_le
        (le_max_left Y₁ Y₂)
    have hdiv := (div_lt_iff₀ (sub_pos.mpr hpq)).mp hh
    rw [orient_shift_right]
    dsimp only [Y] at *
    nlinarith only [hdiv]
  · intro p hp q hq t ht hqt
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp ht
    have hqt' : q' 0 < t' 0 := by
      simpa only [PiLp.add_apply, shift_zero, add_lt_add_iff_left] using hqt
    have hh := (hY₂ (p, q', t')
      (Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq', ht'⟩⟩)).trans_le
        (le_max_right Y₁ Y₂)
    have hdiv := (div_lt_iff₀ (sub_pos.mpr hqt')).mp hh
    rw [orient_shift_two]
    dsimp only [Y] at *
    nlinarith only [hdiv]

/-- Constructive closure of realizable finite profiles under high joins. -/
lemma exists_profile_join {L R : Finset ℝ²} {a b r c d s : ℕ}
    (hL : Profile L a b r) (hR : Profile R c d s) :
    ∃ S : Finset ℝ², S.card = L.card + R.card ∧
      Profile S (max (a + 1) c) (max b (d + 1)) (max (max r s) (a + d)) := by
  classical
  obtain ⟨v, hv⟩ := exists_highJoin L R
  refine ⟨L ∪ R.image (fun p => v + p), ?_, hL.join (hR.translate v) hv⟩
  rw [Finset.card_union_of_disjoint hv.disjoint,
    Finset.card_image_of_injective _ (add_right_injective v)]

end ESLower
