import Submission.Spec
import Mathlib.Analysis.Convex.Radon

/-!
# Diagonals of four points in convex position

Radon's theorem, together with convex independence, forces the Radon
partition of four planar vertices to have two vertices on each side.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos97.Portable.ThreeCentres

/-- If two disjoint vertex pairs have intersecting convex hulls, then their
segments intersect strictly in their interiors. -/
theorem strict_crossing_of_pair_hulls {A : Set ℝ²} (hA : ConvexIndep A)
    {a b c d x : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h1 : x ∈ convexHull ℝ ({a,b} : Set ℝ²))
    (h2 : x ∈ convexHull ℝ ({c,d} : Set ℝ²)) :
    Sbtw ℝ a x b ∧ Sbtw ℝ c x d := by
  have hw1 : Wbtw ℝ a x b := by rwa [convexHull_pair, mem_segment_iff_wbtw] at h1
  have hw2 : Wbtw ℝ c x d := by rwa [convexHull_pair, mem_segment_iff_wbtw] at h2
  have hnot (z : ℝ²) (hz : z ∈ A) (T : Set ℝ²) (hsub : T ⊆ A \ {z}) :
      z ∉ convexHull ℝ T := fun h ↦ hA z hz (convexHull_mono hsub h)
  have hna : a ∉ convexHull ℝ ({c,d} : Set ℝ²) := by
    apply hnot a ha
    exact Set.pair_subset ⟨hc, by simpa using hac.symm⟩ ⟨hd, by simpa using had.symm⟩
  have hnb : b ∉ convexHull ℝ ({c,d} : Set ℝ²) := by
    apply hnot b hb
    exact Set.pair_subset ⟨hc, by simpa using hbc.symm⟩ ⟨hd, by simpa using hbd.symm⟩
  have hnc : c ∉ convexHull ℝ ({a,b} : Set ℝ²) := by
    apply hnot c hc
    exact Set.pair_subset ⟨ha, by simpa using hac⟩ ⟨hb, by simpa using hbc⟩
  have hnd : d ∉ convexHull ℝ ({a,b} : Set ℝ²) := by
    apply hnot d hd
    exact Set.pair_subset ⟨ha, by simpa using had⟩ ⟨hb, by simpa using hbd⟩
  refine ⟨⟨hw1, ?_, ?_⟩, ⟨hw2, ?_, ?_⟩⟩
  · intro h; exact hna (h ▸ h2)
  · intro h; exact hnb (h ▸ h2)
  · intro h; exact hnc (h ▸ h1)
  · intro h; exact hnd (h ▸ h1)

/-- Among four distinct planar points in convex position, at least one of
three pairings consists of crossing diagonals. No cyclic enumeration is
assumed. -/
theorem convex_four_has_crossing_pairing {A : Set ℝ²} (hA : ConvexIndep A)
    {d a b c : ℝ²} (hd : d ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (∃ x, Sbtw ℝ d x a ∧ Sbtw ℝ b x c) ∨
    (∃ x, Sbtw ℝ d x b ∧ Sbtw ℝ a x c) ∨
    (∃ x, Sbtw ℝ d x c ∧ Sbtw ℝ a x b) := by
  classical
  let f : Fin 4 → ℝ² := ![d,a,b,c]
  have hfA : ∀ i, f i ∈ A := by
    intro i
    fin_cases i <;> simp_all [f]
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hdep : ¬AffineIndependent ℝ f := by
    apply (finrank_vectorSpan_le_iff_not_affineIndependent ℝ f (n := 2) (by simp)).mp
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le (vectorSpan ℝ (Set.range f))
  obtain ⟨J, x, hxJ, hxJc⟩ := Convex.radon_partition hdep
  have h0radon : ∃ I : Set (Fin 4), (0 : Fin 4) ∈ I ∧
      x ∈ convexHull ℝ (f '' I) ∧ x ∈ convexHull ℝ (f '' Iᶜ) := by
    by_cases h : (0 : Fin 4) ∈ J
    · exact ⟨J, h, hxJ, hxJc⟩
    · exact ⟨Jᶜ, h, hxJc, by simpa using hxJ⟩
  obtain ⟨I, h0, hxI, hxIc⟩ := h0radon
  have hnot_singleton (K : Set (Fin 4)) (i : Fin 4)
      (hxK : x ∈ convexHull ℝ (f '' K))
      (hxKc : x ∈ convexHull ℝ (f '' Kᶜ)) : K ≠ {i} := by
    intro he
    have hx : x = f i := by simpa [he, convexHull_singleton] using hxK
    have hsub : f '' Kᶜ ⊆ A \ {f i} := by
      rintro y ⟨j, hj, rfl⟩
      refine ⟨hfA j, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro hij
      have : j = i := hfinj hij
      subst j
      exact hj (by simp [he])
    apply hA (f i) (hfA i)
    apply convexHull_mono hsub
    simpa only [hx] using hxKc
  have hnotI0 : I ≠ {0} := hnot_singleton I 0 hxI hxIc
  have hnotIc1 : Iᶜ ≠ {1} := hnot_singleton Iᶜ 1 hxIc (by simpa using hxI)
  have hnotIc2 : Iᶜ ≠ {2} := hnot_singleton Iᶜ 2 hxIc (by simpa using hxI)
  have hnotIc3 : Iᶜ ≠ {3} := hnot_singleton Iᶜ 3 hxIc (by simpa using hxI)
  have hIcne : Iᶜ ≠ ∅ := by
    intro he
    rw [he, Set.image_empty, convexHull_empty] at hxIc
    exact hxIc
  have hshape : I = {0,1} ∨ I = {0,2} ∨ I = {0,3} := by
    by_cases h1 : (1 : Fin 4) ∈ I <;>
      by_cases h2 : (2 : Fin 4) ∈ I <;>
      by_cases h3 : (3 : Fin 4) ∈ I
    all_goals
      first
      | (left; ext i; fin_cases i <;> simp [h0, h1, h2, h3]) <;> done
      | (right; left; ext i; fin_cases i <;> simp [h0, h1, h2, h3]) <;> done
      | (right; right; ext i; fin_cases i <;> simp [h0, h1, h2, h3]) <;> done
      | (exfalso; apply hnotI0; ext i; fin_cases i <;> simp [h0, h1, h2, h3]) <;> done
      | (exfalso; apply hnotIc1; ext i; fin_cases i <;> simp [h0, h1, h2, h3]) <;> done
      | (exfalso; apply hnotIc2; ext i; fin_cases i <;> simp [h0, h1, h2, h3]) <;> done
      | (exfalso; apply hnotIc3; ext i; fin_cases i <;> simp [h0, h1, h2, h3]) <;> done
      | exfalso; apply hIcne; ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  rcases hshape with h | h | h
  · have hcomp : Iᶜ = {2,3} := by ext i; fin_cases i <;> simp [h]
    have hw1 : x ∈ convexHull ℝ ({d,a} : Set ℝ²) := by
      simpa [h, Set.image_pair, f] using hxI
    have hw2 : x ∈ convexHull ℝ ({b,c} : Set ℝ²) := by
      simpa [hcomp, Set.image_pair, f] using hxIc
    left
    exact ⟨x, strict_crossing_of_pair_hulls hA hd ha hb hc hdb hdc hab hac hw1 hw2⟩
  · have hcomp : Iᶜ = {1,3} := by ext i; fin_cases i <;> simp [h]
    have hw1 : x ∈ convexHull ℝ ({d,b} : Set ℝ²) := by
      simpa [h, Set.image_pair, f] using hxI
    have hw2 : x ∈ convexHull ℝ ({a,c} : Set ℝ²) := by
      simpa [hcomp, Set.image_pair, f] using hxIc
    right; left
    exact ⟨x, strict_crossing_of_pair_hulls hA hd hb ha hc hda hdc hab.symm hbc hw1 hw2⟩
  · have hcomp : Iᶜ = {1,2} := by ext i; fin_cases i <;> simp [h]
    have hw1 : x ∈ convexHull ℝ ({d,c} : Set ℝ²) := by
      simpa [h, Set.image_pair, f] using hxI
    have hw2 : x ∈ convexHull ℝ ({a,b} : Set ℝ²) := by
      simpa [hcomp, Set.image_pair, f] using hxIc
    right; right
    exact ⟨x, strict_crossing_of_pair_hulls hA hd hc ha hb hda hdb hac.symm hbc.symm hw1 hw2⟩

#print axioms strict_crossing_of_pair_hulls
#print axioms convex_four_has_crossing_pairing

end Erdos97.Portable.ThreeCentres
