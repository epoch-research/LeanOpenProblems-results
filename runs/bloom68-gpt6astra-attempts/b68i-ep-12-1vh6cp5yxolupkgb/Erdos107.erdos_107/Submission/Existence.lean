import FormalConjecturesUtil
import Submission.ConvexChains

/-!
# Nonsharp Erdős--Szekeres existence

Every sufficiently large finite set of points in the plane with no three collinear
contains an arbitrarily large convex-independent subset.  The deliberately loose
bound used here is `Nat.choose (n + n) n + 1`.

The proof uses the abstract cap/cup theorem, a generic linear projection, and
strict separation of each vertex of a consistently turning chain.  It does not
use the sharp Erdős conjecture or `Submission.Spec`.
-/

open EuclideanGeometry

namespace ESExistence

/-- A nonsharp, explicit finite bound for the classical Erdős--Szekeres theorem. -/
theorem convex_ngon_add_two_of_card_choose (n : ℕ) (pts : Finset ℝ²)
    (hcard : pts.card = Nat.choose (n + n) n + 1)
    (hgen : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon (n + 2) (pts : Set ℝ²) := by
  classical
  obtain ⟨t, ht⟩ := exists_projection pts
  let : LinearOrder pts := LinearOrder.lift' (fun a : pts => proj t a)
    (fun a b h => Subtype.ext (ht a.property b.property h))
  have hx : StrictMono (fun a : pts => proj t a) := by
    intro a b hab
    exact hab
  have hy : IsLinearMap ℝ (fun p : ℝ² => p 1) := by
    constructor <;> intros <;> rfl
  have hyn : IsLinearMap ℝ (fun p : ℝ² => -p 1) := by
    constructor
    · intro a b
      simp only [PiLp.add_apply]
      ring
    · intro r a
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
  have hne (a b c : pts) (hab : a < b) (hbc : b < c) :
      turn (proj t) (fun p => p 1) a b c ≠ 0 := by
    intro hz
    have hab' : (a : ℝ²) ≠ b := fun h => hab.ne (Subtype.ext h)
    have hbc' : (b : ℝ²) ≠ c := fun h => hbc.ne (Subtype.ext h)
    have hac' : (a : ℝ²) ≠ c := fun h => (hab.trans hbc).ne (Subtype.ext h)
    rw [turn_projection] at hz
    exact hgen a.property b.property c.property hab' hbc' hac'
      (collinear_of_turn_zero hab' hz)
  let C : Config pts :=
    { Cup3 := fun a b c => 0 < turn (proj t) (fun p => p 1) a b c
      DecidableCup3 := fun _ _ _ => Classical.propDecidable _ }
  have hsize : Nat.choose (n + n) n < (Finset.univ : Finset pts).card := by
    simpa only [Finset.card_univ, Fintype.card_coe, hcard] using
      Nat.lt_succ_self (Nat.choose (n + n) n)
  have hchain : ∃ l : List pts, l.length = n + 2 ∧ l.IsChain (· < ·) ∧
      ∃ y : ℝ² → ℝ, IsLinearMap ℝ y ∧
        l.Chain3' (fun a b c : pts => 0 < turn (proj t) y a b c) := by
    rcases C.cap_cup n n Finset.univ hsize with hcap | hcup
    · obtain ⟨l, ⟨⟨hs, hc⟩, hlen⟩, _⟩ := hcap
      refine ⟨l, hlen, hs, (fun p : ℝ² => -p 1), hyn, ?_⟩
      apply chain3_imp_sorted (R := C.Cap3) ?_ hs.pairwise hc
      intro a b c hab hbc hcap
      have hle : turn (proj t) (fun p => p 1) a b c ≤ 0 := le_of_not_gt hcap
      rw [turn_neg_y]
      exact neg_pos.mpr (lt_of_le_of_ne hle (hne a b c hab hbc))
    · obtain ⟨l, ⟨⟨hs, hc⟩, hlen⟩, _⟩ := hcup
      exact ⟨l, hlen, hs, (fun p : ℝ² => p 1), hy, hc⟩
  obtain ⟨l, hlen, hs, y, hylin, hc⟩ := hchain
  let S : Finset ℝ² := l.toFinset.image Subtype.val
  have hScard : S.card = n + 2 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      List.toFinset_card_of_nodup hs.pairwise.nodup, hlen]
  have hSsub : (S : Set ℝ²) ⊆ pts := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact a.property
  have hC : ConvexIndep (Set.range (fun i : Fin l.length => (l.get i : ℝ²))) :=
    convexIndep_chain (α := pts) (fun a : pts => (a : ℝ²))
      (proj t) y (proj_linear t) hylin hx hs hc
  have hSconv : ConvexIndep (S : Set ℝ²) := by
    apply convexIndep_subset (T := Set.range (fun i : Fin l.length => (l.get i : ℝ²))) ?_ hC
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ha)
    exact ⟨i, rfl⟩
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq
    (show n + 2 ≤ S.card by omega)
  refine ⟨T, hTcard, (Finset.coe_subset.mpr hTS).trans hSsub, ?_⟩
  exact convexIndep_subset (Finset.coe_subset.mpr hTS) hSconv

/-- Passing from a convex polygon to a smaller vertex subset. -/
theorem hasConvexNGon_mono {m n : ℕ} {P : Set ℝ²} (hmn : m ≤ n)
    (h : HasConvexNGon n P) : HasConvexNGon m P := by
  obtain ⟨S, hScard, hSP, hSconv⟩ := h
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hScard ▸ hmn)
  exact ⟨T, hTcard, (Finset.coe_subset.mpr hTS).trans hSP,
    convexIndep_subset (Finset.coe_subset.mpr hTS) hSconv⟩

/-- A convenient bound also covering polygon sizes zero, one and two. -/
theorem convex_ngon_of_card_choose (n : ℕ) (pts : Finset ℝ²)
    (hcard : pts.card = Nat.choose (n + n) n + 1)
    (hgen : NonTrilinear (pts : Set ℝ²)) : HasConvexNGon n (pts : Set ℝ²) :=
  hasConvexNGon_mono (by omega) (convex_ngon_add_two_of_card_choose n pts hcard hgen)

/-- Every finite polygon size has a finite forcing threshold. -/
theorem exists_convex_ngon : ∀ n : ℕ, ∃ N : ℕ, ∀ pts : Finset ℝ²,
    pts.card = N → NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²) := by
  intro n
  exact ⟨Nat.choose (n + n) n + 1, convex_ngon_of_card_choose n⟩

end ESExistence
