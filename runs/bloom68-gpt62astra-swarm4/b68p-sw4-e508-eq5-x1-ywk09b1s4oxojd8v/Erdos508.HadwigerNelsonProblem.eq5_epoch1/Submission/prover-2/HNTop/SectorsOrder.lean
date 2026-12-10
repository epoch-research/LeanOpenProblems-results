import Mathlib

/-! # Unlinked subsets of the projective direction circle

Real angles are used as a cover of `ℝ/πℤ`. Bounds and cyclic order are genuine
real inequalities. No assumption on the number of components of either set.
-/

namespace HNTop.Sectors
open Set

/-- A real lift lies in the indicated closed interval, modulo π. -/
def InClosedArc (l r t : ℝ) : Prop := ∃ n : ℤ, t + n * Real.pi ∈ Icc l r

/-- A real lift lies strictly inside this arc, modulo π. -/
def InOpenArc (l r t : ℝ) : Prop := ∃ n : ℤ, t + n * Real.pi ∈ Ioo l r

/-- Relative interiors of complementary projective arcs avoid the other type. -/
structure Cells (A B : Set ℝ) (l r : ℝ) : Prop where
  bounds : l ≤ r ∧ r ≤ l + Real.pi
  inner : ∀ t ∈ Ioo l r, t ∉ B
  outer : ∀ t ∈ Ioo r (l + Real.pi), t ∉ A

/-- The orientation convention starts with a `B` and ends before its next lift. -/
def Unlinked (A B : Set ℝ) : Prop :=
  ∀ s ∈ B, ∀ u ∈ A, ∀ t ∈ B, ∀ v ∈ A,
    s < u → u < t → t < v → v < s + Real.pi → False

private theorem lift_into (t s : ℝ) : ∃ n : ℤ, t + n * Real.pi ∈ Ico s (s+Real.pi) := by
  refine ⟨-toIcoDiv Real.pi_pos s t, ?_⟩
  simpa only [Int.cast_neg, neg_mul, ← sub_eq_add_neg, self_sub_toIcoDiv_mul] using
    toIcoMod_mem_Ico Real.pi_pos s t

theorem Cells.flip {A B : Set ℝ} {l r : ℝ} (C : Cells A B l r)
    (hB : Function.Periodic (· ∈ B) Real.pi) : Cells B A r (l+Real.pi) := by
  refine ⟨⟨C.bounds.2, by linarith [C.bounds.1]⟩, C.outer, ?_⟩
  intro t ht h
  have hp := hB (t-Real.pi)
  rw [sub_add_cancel] at hp
  exact C.inner (t-Real.pi) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (Eq.mp hp h)

/-- Each set really is enclosed in its closed arc, including the seam and the
zero/full-width possibilities. -/
theorem Cells.encloses {A B : Set ℝ} {l r : ℝ} (C : Cells A B l r)
    (hA : Function.Periodic (· ∈ A) Real.pi) (hB : Function.Periodic (· ∈ B) Real.pi) :
    (∀ t ∈ A, InClosedArc l r t) ∧ (∀ t ∈ B, InClosedArc r (l+Real.pi) t) := by
  have one {D E : Set ℝ} {x y : ℝ} (c : Cells D E x y)
      (hd : Function.Periodic (· ∈ D) Real.pi) (t : ℝ) (ht : t ∈ D) : InClosedArc x y t := by
    obtain ⟨n, hn⟩ := lift_into t x
    refine ⟨n, hn.1, le_of_not_gt fun hy ↦ ?_⟩
    exact c.outer _ ⟨hy,hn.2⟩ ((hd.int_mul n t).symm ▸ ht)
  exact ⟨one C hA, one (C.flip hB) hB⟩

theorem Cells.avoids {A B : Set ℝ} {l r : ℝ} (C : Cells A B l r)
    (hA : Function.Periodic (· ∈ A) Real.pi) (hB : Function.Periodic (· ∈ B) Real.pi) :
    (∀ t, InOpenArc l r t → t ∉ B) ∧ (∀ t, InOpenArc r (l+Real.pi) t → t ∉ A) := by
  constructor
  · rintro t ⟨n,hn⟩ h
    exact C.inner _ hn ((hB.int_mul n t).symm ▸ h)
  · rintro t ⟨n,hn⟩ h
    exact C.outer _ hn ((hA.int_mul n t).symm ▸ h)

/-- Cut at a `B` point, then take the infimum and supremum of *all* `A`
lifts in the cut chart. No endpoints need belong to the sets. -/
private theorem cells_of_unlinked {A B : Set ℝ} (hA : Function.Periodic (· ∈ A) Real.pi)
    (hdis : Disjoint A B) (hn : Unlinked A B) (h1 : A.Nonempty) (h2 : B.Nonempty) :
    ∃ l r, Cells A B l r := by
  obtain ⟨s, hs⟩ := h2
  let X := A ∩ Ico s (s + Real.pi)
  have ne : X.Nonempty := by
    obtain ⟨a,ha⟩ := h1
    obtain ⟨n, hn⟩ := lift_into a s
    exact ⟨_, (hA.int_mul n a).symm ▸ ha, hn⟩
  have lo : s ∈ lowerBounds X := fun _ h ↦ h.2.1
  have hi : s+Real.pi ∈ upperBounds X := fun _ h ↦ h.2.2.le
  have hl := le_csInf ne lo
  have hr := csSup_le ne hi
  have hlr : sInf X ≤ sSup X := csInf_le_csSup ne ⟨_,lo⟩ ⟨_,hi⟩
  refine ⟨sInf X, sSup X, ⟨⟨hlr, by linarith⟩, ?_, ?_⟩⟩
  · intro t ht htb
    obtain ⟨u,hu,hu'⟩ := (csInf_lt_iff ⟨_,lo⟩ ne).mp ht.1
    obtain ⟨v,hv,hv'⟩ := (lt_csSup_iff ⟨_,hi⟩ ne).mp ht.2
    have hsu : s < u := lt_of_le_of_ne hu.2.1 (fun e ↦ Set.disjoint_left.mp hdis hu.1 (e ▸ hs))
    exact hn s hs u hu.1 t htb v hv.1 hsu hu' hv' hv.2.2
  · intro t ht hta
    by_cases h : t < s+Real.pi
    · have hx : t ∈ X := ⟨hta, hl.trans (hlr.trans ht.1.le), h⟩
      exact ht.1.not_ge (le_csSup ⟨_,hi⟩ hx)
    · have hp := hA (t-Real.pi)
      rw [sub_add_cancel] at hp
      have hx : t-Real.pi ∈ X := ⟨Eq.mp hp hta, by linarith [le_of_not_gt h], by linarith [ht.2]⟩
      exact (not_lt_of_ge (csInf_le ⟨_,lo⟩ hx)) (by linarith [ht.2])

/-- After possibly interchanging the labels the first arc has length at most
π/2. An absent type may have a degenerate sector of length zero. -/
theorem exists_short_cells {A B : Set ℝ} (hA : Function.Periodic (· ∈ A) Real.pi)
    (hB : Function.Periodic (· ∈ B) Real.pi) (hdis : Disjoint A B) (hn : Unlinked A B) :
    ∃ l L : ℝ, 0 ≤ L ∧ L ≤ Real.pi / 2 ∧
      (Cells A B l (l+L) ∨ Cells B A l (l+L)) := by
  have emptyCase {D E : Set ℝ} (h : ¬D.Nonempty) : Cells D E 0 (0+0) := by
    refine ⟨by simpa using Real.pi_pos.le, fun t ht ↦ ?_, fun t _ ht ↦ h ⟨t,ht⟩⟩
    simp at ht
  by_cases h1 : A.Nonempty
  · by_cases h2 : B.Nonempty
    · obtain ⟨l,r,C⟩ := cells_of_unlinked hA hdis hn h1 h2
      by_cases h : r-l ≤ Real.pi / 2
      · exact ⟨l,r-l, sub_nonneg.mpr C.bounds.1, h, .inl (by simpa using C)⟩
      · exact ⟨r,l+Real.pi-r, sub_nonneg.mpr C.bounds.2, by linarith [lt_of_not_ge h],
          .inr (by simpa using C.flip hB)⟩
    · exact ⟨0,0,le_rfl, by positivity, .inr (emptyCase h2)⟩
  · exact ⟨0,0,le_rfl, by positivity, .inl (emptyCase h1)⟩

#print axioms exists_short_cells
end HNTop.Sectors
