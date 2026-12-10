import Submission.FixedScores
import Submission.FixedSiteChord

/-! # Affine scores after a cut of sites with a common residue point

The cut separates the two affine records on each retained mark. A peak of
these scores fixes a direction, not necessarily an original minority level.
Select one of its two possible levels before deducing a common center.
-/

namespace Erdos104.AlikeQuota

open Finset FixedSpokes PolarScores

variable {F Γ E A B C : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

/-- One actual residue point for both endpoint roles and one for all centers. -/
def CommonPosition (v : Valuation F Γ) (N : Finset E) (b : E → B) (c : E → C)
    (y : B → F × F) (z : C → F × F) (q : E → F × F) : Prop :=
  ∃ χ p : Residue v × Residue v, ∀ e ∈ N,
    point v (y (b e)) = χ ∧ point v (z (c e)) = χ ∧ point v (q e) = p

section Level
variable (v : Valuation F Γ) (N : Finset E) (a : E → A) (b : E → B) (c : E → C)
    (x : A → F × F) (y : B → F × F) (z : C → F × F) (q : E → F × F)
    {χ : Residue v × Residue v} {α : Residue v}

/-- A valid mark's center is determined by the minority level and middle point. -/
theorem common_position_of_valid_level
    (valid : ∀ e ∈ N, Valid v (x (a e)) (y (b e)) (z (c e)) (q e))
    (sites : ∀ e ∈ N, point v (y (b e)) = χ ∧ point v (z (c e)) = χ)
    (level : ∀ e ∈ N, red v (x (a e)).1 = α) : CommonPosition v N b c y z q := by
  refine ⟨χ, (α, χ.2 - (χ.1 - α)⁻¹), fun e he ↦ ?_⟩
  exact ⟨(sites e he).1, (sites e he).2,
    (valid e he).center_of_middle_point (level e he) (sites e he).1⟩

/-- Constant-level extraction in the original normalized frame. -/
theorem common_position_of_level
    (norm : ∀ e ∈ N, Normalized v (x (a e)) (y (b e)) (z (c e)) (q e))
    (sites : ∀ e ∈ N, point v (y (b e)) = χ ∧ point v (z (c e)) = χ)
    (level : ∀ e ∈ N, red v (x (a e)).1 = α) : CommonPosition v N b c y z q :=
  common_position_of_valid_level v N a b c x y z q (fun e he ↦ (norm e he).valid v) sites level
end Level

/-- A common upper bound for both peak losses, independent of the cutoff. -/
def affineCost (j d : ℕ) : ℕ := 2 * (peakDensity j d + 1)

/-- On the actual separated marks of a cut, obtain a common position or a
scalar roster with the original chord directions as its controls. All caps
are on original label pairs, and no off-mark separation is required. -/
theorem post_cut_affine (v : Valuation F Γ) (S : Finset E) (a : E → A) (b : E → B) (c : E → C)
    (x : A → F × F) (y : B → F × F) (z : C → F × F) (q : E → F × F)
    (χ : Residue v × Residue v) (u : B → Residue v × Residue v) (w : C → Residue v × Residue v)
    {n d j : ℕ} (h : ℕ) (wn : width S b c a ≤ n) (rich : n ^ 2 ≤ j * S.card)
    (bc : Cap S b c d) (ca : Cap S c a d) (ba : Cap S b a d)
    (norm : ∀ e ∈ S, Normalized v (x (a e)) (y (b e)) (z (c e)) (q e))
    (sites : ∀ e ∈ S, point v (y (b e)) = χ ∧ point v (z (c e)) = χ)
    (hit : ∀ e ∈ S, SiteChord.score (u (b e)) (SiteChord.direction χ.1 (red v (x (a e)).1)) =
      SiteChord.score (w (c e)) (SiteChord.direction χ.1 (red v (x (a e)).1)) ∧ u (b e) ≠ w (c e)) :
    ∃ N ⊆ S, (h ^ 2 < affineCost j d * N.card ∧ (width N b c a) ^ 2 ≤ affineCost j d * N.card ∧
      CommonPosition v N b c y z q) ∨ (n ^ 2 ≤ 8 * j * N.card ∧ Nonempty (ScalarRoster N b c a
        (fun i ↦ SiteChord.direction χ.1 (red v (x i).1)) (testBound j d h))) := by
  classical
  let t (i : A) := SiteChord.direction χ.1 (red v (x i).1)
  let Y (e : E) := SiteChord.score (u (b e)) (t (a e))
  have inj : Function.Injective (@affineRecord (Residue v) _) := by
    intro p p' eq
    simp only [affineRecord, Record.poly.injEq, neg_inj] at eq
    exact Prod.ext eq.2.1 eq.1
  obtain ⟨M, hMS, peak | roster⟩ := roster_or_peak S b c a (affineRecord ∘ u) (affineRecord ∘ w) t Y
    h wn rich bc ca ba (fun e he ↦ ⟨affine_value .., (affine_value ..).trans (hit e he).1.symm,
      fun eq ↦ (hit e he).2 (inj eq)⟩) (fun _ _ ↦ ⟨True.intro, True.intro⟩)
  · obtain ⟨hm, hw, p, hp⟩ := peak
    obtain ⟨N, hNM, half, α, hα⟩ := SiteChord.one_abscissa χ.1 p.1 M (fun e ↦ red v (x (a e)).1)
      (fun e he ↦ congrArg Prod.fst (hp e he))
    have sub := hNM.trans hMS
    have wn' : width N b c a ≤ width M b c a := max_le_max (card_le_card (image_subset_image hNM))
      (max_le_max (card_le_card (image_subset_image hNM)) (card_le_card (image_subset_image hNM)))
    refine ⟨N, sub, Or.inl ⟨(hm.trans_le half).trans_le ?_, ?_, common_position_of_level v N a b c x y z q
      (fun e he ↦ norm e (sub he)) (fun e he ↦ sites e (sub he)) hα⟩⟩
    · exact Nat.mul_le_mul_right _ (by unfold affineCost; omega)
    · calc
        (width N b c a) ^ 2 ≤ peakDensity j d * M.card := (Nat.pow_le_pow_left wn' 2).trans hw
        _ ≤ peakDensity j d * (2 * N.card) := Nat.mul_le_mul_left _ half
        _ = (2 * peakDensity j d) * N.card := by ring
        _ ≤ affineCost j d * N.card := Nat.mul_le_mul_right _ (by unfold affineCost; omega)
  · exact ⟨M, hMS, Or.inr roster⟩

end Erdos104.AlikeQuota
