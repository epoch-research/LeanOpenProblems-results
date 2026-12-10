import FormalConjecturesUtil
import Submission.LowerBound.Geometry

/-! Translation invariance and realization of a high-separated join. -/
open scoped EuclideanGeometry
open EuclideanGeometry Filter

namespace ErdosSzekeresLower
noncomputable section

/-- Translation of a finite configuration. -/
def translate (t : ℝ²) (S : Finset ℝ²) : Finset ℝ² :=
  S.image (· + t)

@[simp] lemma mem_translate {t p : ℝ²} {S : Finset ℝ²} :
    p ∈ translate t S ↔ ∃ q ∈ S, q + t = p := by
  classical
  exact Finset.mem_image

@[simp] lemma card_translate (t : ℝ²) (S : Finset ℝ²) :
    (translate t S).card = S.card := by
  classical
  exact Finset.card_image_of_injective _ (add_left_injective t)

lemma translate_mono (t : ℝ²) {S T : Finset ℝ²} (h : S ⊆ T) :
    translate t S ⊆ translate t T := Finset.image_subset_image h

@[simp] lemma translate_translate (s t : ℝ²) (S : Finset ℝ²) :
    translate s (translate t S) = translate (t + s) S := by
  classical
  simp only [translate, Finset.image_image, Function.comp_def, add_assoc]

@[simp] lemma translate_zero (S : Finset ℝ²) : translate 0 S = S := by
  classical
  simp [translate]

lemma Cup.translate {S : Finset ℝ²} (h : Cup S) (t : ℝ²) : Cup (translate t S) := by
  simp only [Cup, mem_translate]
  rintro a ⟨a, ha, rfl⟩ b ⟨b, hb, rfl⟩ c ⟨c, hc, rfl⟩ hab hbc
  simp only [PiLp.add_apply, add_lt_add_iff_right] at hab hbc
  simpa using h a ha b hb c hc hab hbc

lemma Cap.translate {S : Finset ℝ²} (h : Cap S) (t : ℝ²) : Cap (translate t S) := by
  simp only [Cap, mem_translate]
  rintro a ⟨a, ha, rfl⟩ b ⟨b, hb, rfl⟩ c ⟨c, hc, rfl⟩ hab hbc
  simp only [PiLp.add_apply, add_lt_add_iff_right] at hab hbc
  simpa using h a ha b hb c hc hab hbc

lemma ConvexLike.translate {S : Finset ℝ²} (h : ConvexLike S) (t : ℝ²) :
    ConvexLike (translate t S) := by
  simp only [ConvexLike, mem_translate]
  rintro a ⟨a, ha, rfl⟩ b ⟨b, hb, rfl⟩ c ⟨c, hc, rfl⟩ d ⟨d, hd, rfl⟩ hab hbc hcd
  simp only [PiLp.add_apply, add_lt_add_iff_right] at hab hbc hcd
  simpa using h a ha b hb c hc d hd hab hbc hcd

lemma DistinctX.translate {S : Finset ℝ²} (h : DistinctX S) (t : ℝ²) :
    DistinctX (translate t S) := by
  simp only [DistinctX, mem_translate]
  rintro a ⟨a, ha, rfl⟩ b ⟨b, hb, rfl⟩ hab
  simp only [PiLp.add_apply, add_left_inj] at hab
  rw [h a ha b hb hab]

lemma OrderedGP.translate {S : Finset ℝ²} (h : OrderedGP S) (t : ℝ²) :
    OrderedGP (translate t S) := by
  simp only [OrderedGP, mem_translate]
  rintro a ⟨a, ha, rfl⟩ b ⟨b, hb, rfl⟩ c ⟨c, hc, rfl⟩ hab hbc
  simp only [PiLp.add_apply, add_lt_add_iff_right] at hab hbc
  simpa using h a ha b hb c hc hab hbc

/-- The right-hand set is to the right of and high above the left-hand set. -/
structure HighSeparated (A B : Finset ℝ²) : Prop where
  left_right : ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0
  left_turn : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, a 0 < a' 0 → 0 < turn a a' b
  right_turn : ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, b 0 < b' 0 → turn a b b' < 0

/-- An affine expression with positive slope is eventually positive. -/
lemma eventually_pos_linear (c d : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, 0 < c * y + d := by
  filter_upwards [eventually_gt_atTop (-d / c)] with y hy
  have := (div_lt_iff₀ hc).mp hy
  nlinarith

/-- Every pair of finite configurations admits a high-separated translated join. -/
lemma exists_highSeparated_translate (A B : Finset ℝ²) :
    ∃ t : ℝ², HighSeparated A (translate t B) := by
  have hx : ∀ᶠ x : ℝ in atTop, ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0 + x := by
    simp only [Finset.eventually_all]
    intro a ha b hb
    filter_upwards [eventually_gt_atTop (a 0 - b 0)] with x hx
    linarith
  obtain ⟨x, hx⟩ := hx.exists
  let shift (y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]
  have hs0 (y : ℝ) : shift y 0 = x := rfl
  have hs1 (y : ℝ) : shift y 1 = y := rfl
  have hleft : ∀ᶠ y : ℝ in atTop,
      ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, a 0 < a' 0 → 0 < turn a a' (b + shift y) := by
    simp only [Finset.eventually_all]
    intro a ha a' ha' b hb
    by_cases haa : a 0 < a' 0
    · filter_upwards [eventually_pos_linear (a' 0 - a 0)
        (turn a a' (b + shift 0)) (sub_pos.mpr haa)] with y hy
      intro _
      convert hy using 1
      simp only [turn, PiLp.add_apply, hs0, hs1]
      ring
    · exact Eventually.of_forall fun _ h => (haa h).elim
  have hright : ∀ᶠ y : ℝ in atTop,
      ∀ a ∈ A, ∀ b ∈ B, ∀ b' ∈ B, b 0 < b' 0 → turn a (b + shift y) (b' + shift y) < 0 := by
    simp only [Finset.eventually_all]
    intro a ha b hb b' hb'
    by_cases hbb : b 0 < b' 0
    · filter_upwards [eventually_pos_linear (b' 0 - b 0)
        (-turn a (b + shift 0) (b' + shift 0)) (sub_pos.mpr hbb)] with y hy
      intro _
      have heq : turn a (b + shift y) (b' + shift y) =
          -((b' 0 - b 0) * y + -turn a (b + shift 0) (b' + shift 0)) := by
        simp only [turn, PiLp.add_apply, hs0, hs1]
        ring
      rw [heq]
      linarith
    · exact Eventually.of_forall fun _ h => (hbb h).elim
  obtain ⟨y, hl, hr⟩ := (hleft.and hright).exists
  refine ⟨shift y, ?_, ?_, ?_⟩
  · simp only [mem_translate]
    rintro a ha b ⟨b, hb, rfl⟩
    simpa only [PiLp.add_apply, hs0] using hx a ha b hb
  · simp only [mem_translate]
    rintro a ha a' ha' b ⟨b, hb, rfl⟩ haa
    exact hl a ha a' ha' b hb haa
  · simp only [mem_translate]
    rintro a ha b ⟨b, hb, rfl⟩ b' ⟨b', hb', rfl⟩ hbb
    simp only [PiLp.add_apply, hs0, add_lt_add_iff_right] at hbb
    exact hr a ha b hb b' hb' hbb

end
end ErdosSzekeresLower
