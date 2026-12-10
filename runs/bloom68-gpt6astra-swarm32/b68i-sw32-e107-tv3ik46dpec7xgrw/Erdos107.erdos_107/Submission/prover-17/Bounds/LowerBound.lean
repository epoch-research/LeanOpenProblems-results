import Submission.Bounds.LowerCombinatorics
import Submission.Bounds.LowerJoin
import Submission.Bounds.LowerTranslation

/-!
# The Erdős--Szekeres exponential lower-bound construction

For every `m`, there is a finite planar configuration of exactly `2^m` points
in general position whose convex-independent subsets have at most `m+1`
points. This is the lower-bound half of the exact Erdős--Szekeres conjecture.

Adapted from prover-31's shared lower-bound development.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107.LowerGeometry

/-- Separated high joins of realizable profiles are realizable. -/
theorem Realizable.join {N₁ a₁ b₁ c₁ N₂ a₂ b₂ c₂ : ℕ}
    (h₁ : Realizable N₁ a₁ b₁ c₁) (h₂ : Realizable N₂ a₂ b₂ c₂) :
    Realizable (N₁ + N₂) (max (a₁ + 1) a₂) (max b₁ (b₂ + 1))
      (max (max c₁ c₂) (a₁ + b₂)) := by
  classical
  obtain ⟨A, hNA, hXA, hGA, hCA, hDA, hKA⟩ := h₁
  obtain ⟨B, hNB, hXB, hGB, hCB, hDB, hKB⟩ := h₂
  obtain ⟨X, Y, hs⟩ := exists_highSeparated_shift A B
  obtain ⟨hCard, hXB', hGB', hCB', hDB', hKB'⟩ :=
    shift_profile X Y hXB hGB hCB hDB hKB
  obtain ⟨hc, hd, hk⟩ := join_size_bounds hs hXA hXB' hCA hCB' hDA hDB' hKA hKB'
  refine ⟨A ∪ B.image (shift X Y), ?_, hs.xDistinct_union hXA hXB',
    hs.orderedGeneral_union hGA hGB', hc, hd, hk⟩
  rw [hs.card_union, hNA, hCard, hNB]

/-- Exponential-size configurations with all three ranks at most `m+1`. -/
theorem realizable_exponential (m : ℕ) :
    Realizable (2 ^ m) (m + 1) (m + 1) (m + 1) :=
  LowerConstruction.exponentialProfile Realizable realizable_singleton
    (fun h ha hb hc => h.mono ha hb hc) (fun h₁ h₂ => h₁.join h₂) m

/-- Collinearity forces the planar orientation determinant to vanish. -/
lemma orient_eq_zero_of_collinear {p q r : ℝ²}
    (h : Collinear ℝ ({p, q, r} : Set ℝ²)) : orient p q r = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show p ∈ ({p, q, r} : Set ℝ²) by simp)).mp h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  rw [ha, hb]
  simp only [orient, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- General position on increasing triples suffices when x-coordinates are
pairwise distinct. -/
theorem OrderedGeneral.nonTrilinear {S : Finset ℝ²}
    (hG : OrderedGeneral S) (hX : XDistinct S) : NonTrilinear (S : Set ℝ²) := by
  intro p hp q hq r hr hpq hqr hpr hcol
  have hpq' : p 0 ≠ q 0 := fun h => hpq (hX hp hq h)
  have hqr' : q 0 ≠ r 0 := fun h => hqr (hX hq hr h)
  have hpr' : p 0 ≠ r 0 := fun h => hpr (hX hp hr h)
  have hzero := orient_eq_zero_of_collinear hcol
  have hpqr : orient p q r = 0 := hzero
  have hprq : orient p r q = 0 := by unfold orient at *; nlinarith only [hzero]
  have hqpr : orient q p r = 0 := by unfold orient at *; nlinarith only [hzero]
  have hqrp : orient q r p = 0 := by unfold orient at *; nlinarith only [hzero]
  have hrpq : orient r p q = 0 := by unfold orient at *; nlinarith only [hzero]
  have hrqp : orient r q p = 0 := by unfold orient at *; nlinarith only [hzero]
  rcases lt_or_gt_of_ne hpq' with hpq' | hqp'
  · rcases lt_or_gt_of_ne hqr' with hqr' | hrq'
    · exact hG p hp q hq r hr hpq' hqr' hpqr
    · rcases lt_or_gt_of_ne hpr' with hpr' | hrp'
      · exact hG p hp r hr q hq hpr' hrq' hprq
      · exact hG r hr p hp q hq hrp' hpq' hrpq
  · rcases lt_or_gt_of_ne hpr' with hpr' | hrp'
    · exact hG q hq p hp r hr hqp' hpr' hqpr
    · rcases lt_or_gt_of_ne hqr' with hqr' | hrq'
      · exact hG q hq r hr p hp hqr' hrp' hqrp
      · exact hG r hr q hq p hp hrq' hqp' hrqp

/-- There are `2^m` points in general position with no convex `(m+2)`-gon. -/
theorem exists_exponential_no_gon (m : ℕ) :
    ∃ S : Finset ℝ², S.card = 2 ^ m ∧ NonTrilinear (S : Set ℝ²) ∧
      ¬ HasConvexNGon (m + 2) (S : Set ℝ²) := by
  obtain ⟨S, hN, hX, hG, _, _, hC⟩ := realizable_exponential m
  refine ⟨S, hN, hG.nonTrilinear hX, ?_⟩
  rintro ⟨T, hTcard, hTS, hT⟩
  have hbound := hC T (show T ⊆ S from hTS) hT
  omega

/-- Any cardinality guaranteeing an `n`-gon exceeds the exponential construction. -/
theorem universal_gon_card_gt {n N : ℕ} (hn : 2 ≤ n)
    (hN : ∀ S : Finset ℝ², S.card = N → NonTrilinear (S : Set ℝ²) →
      HasConvexNGon n (S : Set ℝ²)) : 2 ^ (n - 2) < N := by
  classical
  by_contra h
  have hle : N ≤ 2 ^ (n - 2) := Nat.le_of_not_gt h
  obtain ⟨S, hS, hG, hNo⟩ := exists_exponential_no_gon (n - 2)
  have hle' : N ≤ S.card := by omega
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hle'
  have hGT : NonTrilinear (T : Set ℝ²) := hG.mono hTS
  obtain ⟨U, hU, hUT, hConv⟩ := hN T hT hGT
  apply hNo
  refine ⟨U, ?_, hUT.trans hTS, hConv⟩
  omega

end Erdos107.LowerGeometry
