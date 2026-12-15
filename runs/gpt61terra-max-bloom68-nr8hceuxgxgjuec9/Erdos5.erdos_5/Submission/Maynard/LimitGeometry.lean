import Mathlib

/-!
# Pintz's finite-difference/closed-set principle

This is the topological-combinatorial part of Pintz's argument, independent
of any prime-distribution theorem.  If a closed set `S` contains zero and
for some fixed `k` every `k` distinct points in a fixed short interval have
a pair whose positive difference lies in `S`, then `S` contains an interval
`[0,c]` for some `c>0`.  The endpoint is not made explicit.

The difficult arithmetic input is *not* assumed to be proved here.  A later
bridge will say exactly which uniform tuple statement would yield the finite
difference property for prime-gap limits.
-/

open Filter Set Finset
open scoped Topology

namespace Maynard.LimitGeometry

/-- Every `k`-point subset of `[0,a]` has a positive difference in `S`. -/
def LocalDifferenceProperty (S : Set ℝ) (a : ℝ) (k : ℕ) : Prop :=
  ∀ T : Finset ℝ, T.card = k → (∀ x ∈ T, 0 ≤ x ∧ x ≤ a) →
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ y - x ∈ S

/-- If zero belongs to `S` but no initial interval does, then there are
holes arbitrarily close to zero on the right. -/
theorem holes_arbitrarily_small (S : Set ℝ) (hzero : (0 : ℝ) ∈ S)
    (hno : ¬ ∃ c : ℝ, 0 < c ∧ Set.Icc 0 c ⊆ S) :
    ∀ δ : ℝ, 0 < δ → ∃ x : ℝ, 0 < x ∧ x < δ ∧ x ∉ S := by
  intro δ hδ
  by_contra h
  push Not at h
  apply hno
  refine ⟨δ / 2, by linarith, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hxδ : x < δ := by linarith [hx.2]
  rcases hx0.eq_or_lt with rfl | hxpos
  · exact hzero
  · exact h x hxpos hxδ

/-- Under the hole hypothesis, one can construct arbitrarily large finite
sets of positive holes, all of whose positive pairwise differences are holes.
The next point is selected close enough to zero to remain in all the finitely
many open forbidden neighborhoods around the previous points. -/
theorem finite_hole_constellation (S : Set ℝ) (hclosed : IsClosed S)
    (hholes : ∀ δ : ℝ, 0 < δ → ∃ x : ℝ, 0 < x ∧ x < δ ∧ x ∉ S)
    (a : ℝ) (ha : 0 < a) :
    ∀ m : ℕ, ∃ T : Finset ℝ, T.card = m ∧
      (∀ x ∈ T, 0 < x ∧ x < a ∧ x ∉ S) ∧
      (∀ x ∈ T, ∀ y ∈ T, x < y → y - x ∉ S) := by
  classical
  intro m
  induction m with
  | zero =>
      exact ⟨∅, by simp, by simp, by simp⟩
  | succ m ih =>
      obtain ⟨T, hcard, hpoints, hdif⟩ := ih
      have hevent : ∀ᶠ t : ℝ in 𝓝 0,
          ∀ y ∈ T, t < y ∧ y - t ∉ S := by
        apply (Filter.eventually_all_finset T).2
        intro y hy
        have hyp := hpoints y hy
        have hlt : ∀ᶠ t : ℝ in 𝓝 0, t < y := Iio_mem_nhds hyp.1
        have hlim : Tendsto (fun t : ℝ => y - t) (𝓝 0) (𝓝 y) := by
          simpa using (tendsto_const_nhds.sub tendsto_id :
            Tendsto (fun t : ℝ => y - t) (𝓝 0) (𝓝 (y - 0)))
        have hmiss : ∀ᶠ t : ℝ in 𝓝 0, y - t ∉ S :=
          hlim.eventually (hclosed.isOpen_compl.mem_nhds hyp.2.2)
        exact hlt.and hmiss
      obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff.mp hevent
      obtain ⟨z, hzpos, hzsmall, hzmiss⟩ := hholes (min δ a) (lt_min hδ ha)
      have hzδ : z < δ := lt_of_lt_of_le hzsmall (min_le_left _ _)
      have hza : z < a := lt_of_lt_of_le hzsmall (min_le_right _ _)
      have hnew : ∀ y ∈ T, z < y ∧ y - z ∉ S := by
        apply hδall
        simpa [Real.dist_eq, abs_of_pos hzpos] using hzδ
      have hznot : z ∉ T := by
        intro hzT
        have h := (hnew z hzT).1
        exact (lt_irrefl z) h
      refine ⟨insert z T, by simp [hznot, hcard], ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨hzpos, hza, hzmiss⟩
        · exact hpoints x hx
      · intro x hx y hy hxy
        by_cases hxz : x = z
        · subst x
          by_cases hyz : y = z
          · subst y
            exact (lt_irrefl z hxy).elim
          · have hyT : y ∈ T := (Finset.mem_insert.mp hy).resolve_left hyz
            exact (hnew y hyT).2
        · have hxT : x ∈ T := (Finset.mem_insert.mp hx).resolve_left hxz
          by_cases hyz : y = z
          · subst y
            exact (not_lt_of_ge (hnew x hxT).1.le hxy).elim
          · have hyT : y ∈ T := (Finset.mem_insert.mp hy).resolve_left hyz
            exact hdif x hxT y hyT hxy

/-- Pintz's qualitative topological deduction.  No arithmetic hypothesis is
hidden: the finite-difference property is an explicit premise. -/
theorem initial_interval_of_local_differences (S : Set ℝ) (hclosed : IsClosed S)
    (hzero : (0 : ℝ) ∈ S) {a : ℝ} (ha : 0 < a) {k : ℕ}
    (hproperty : LocalDifferenceProperty S a k) :
    ∃ c : ℝ, 0 < c ∧ Set.Icc 0 c ⊆ S := by
  by_contra hno
  have hholes := holes_arbitrarily_small S hzero hno
  obtain ⟨T, hcard, hT, hdif⟩ := finite_hole_constellation S hclosed hholes a ha k
  have hTbound : ∀ x ∈ T, 0 ≤ x ∧ x ≤ a := by
    intro x hx
    exact ⟨(hT x hx).1.le, (hT x hx).2.1.le⟩
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := hproperty T hcard hTbound
  exact (hdif x hx y hy hxy) hdiff

#print axioms holes_arbitrarily_small
#print axioms finite_hole_constellation
#print axioms initial_interval_of_local_differences

end Maynard.LimitGeometry
