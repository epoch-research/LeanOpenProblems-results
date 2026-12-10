import Submission.PathCountingHeavy

/-! Recursive admissibility/lightness and uniform thresholds for all short lengths. -/

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

/-- Edges are light by definition. At larger lengths every proper subpath must
be light, and the complete admissible endpoint fibre must have size below the
specified threshold. -/
noncomputable def lightPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (j : ℕ) : Finset (OrderedPath G j) :=
  if hj : j ≤ 1 then univ else
    let A := univ.filter (fun p : OrderedPath G j =>
      ∀ a m (hm : 0 < m) (hmj : m < j) (h : a + m ≤ j),
        p.segment a m h ∈ lightPaths G f m)
    A.filter (fun p => (A.filter (fun q => q.first = p.first ∧ q.last = p.last)).card < f j)
termination_by j

/-- Admissibility is a condition on all proper positive-length contiguous subpaths. -/
noncomputable def admissiblePaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (j : ℕ) : Finset (OrderedPath G j) :=
  univ.filter (fun p => ∀ a m (_hm : 0 < m) (_hmj : m < j) (h : a + m ≤ j),
    p.segment a m h ∈ lightPaths G f m)

@[simp] theorem lightPaths_small {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (j : ℕ) (hj : j ≤ 1) :
    lightPaths G f j = univ := by rw [lightPaths]; simp [hj]

theorem lightPaths_large {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (j : ℕ) (hj : 2 ≤ j) :
    lightPaths G f j = (admissiblePaths G f j).filter (fun p =>
      ((admissiblePaths G f j).filter (fun q => q.first = p.first ∧ q.last = p.last)).card < f j) := by
  rw [lightPaths]
  simp only [show ¬j ≤ 1 by omega, dite_false, admissiblePaths]

theorem lightPaths_subset_admissible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (j : ℕ) :
    lightPaths G f j ⊆ admissiblePaths G f j := by
  by_cases hj : j ≤ 1
  · intro p _
    simp only [admissiblePaths, mem_filter, mem_univ, true_and]
    intro a m hm hmj h
    omega
  · rw [lightPaths_large G f j (by omega)]
    exact filter_subset _ _

/-- Every admissible path is either light or heavy. Edges fall on the light side. -/
theorem admissible_light_or_heavy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (j : ℕ) (p : OrderedPath G j)
    (hp : p ∈ admissiblePaths G f j) :
    p ∈ lightPaths G f j ∨ p ∈ heavyPaths (admissiblePaths G f j) (f j) := by
  by_cases hj : j ≤ 1
  · left; simp [lightPaths_small G f j hj]
  · rw [lightPaths_large G f j (by omega)]
    simp only [heavyPaths, mem_filter]
    exact (lt_or_ge ((admissiblePaths G f j).filter
      (fun q => q.first = p.first ∧ q.last = p.last)).card (f j)).elim
      (fun h => Or.inl ⟨hp, h⟩) (fun h => Or.inr ⟨hp, h⟩)

/-- A fixed directed edge has just one possible ordered path. -/
theorem edge_endpoint_fibre_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (P : Finset (OrderedPath G 1)) (x y : V) :
    (P.filter (fun p => p.first = x ∧ p.last = y)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  apply OrderedPath.ext
  intro i
  fin_cases i
  · exact (mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm
  · exact (mem_filter.mp hp).2.2.trans (mem_filter.mp hq).2.2.symm

/-- Light endpoint fibres are bounded uniformly, including the exceptional
edge convention `f₁=1` without an erroneous strict inequality. -/
theorem light_endpoint_fibre_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (j : ℕ) (hj : 0 < j)
    (hf : 1 ≤ f j) (x y : V) :
    ((lightPaths G f j).filter (fun p => p.first = x ∧ p.last = y)).card ≤ f j := by
  by_cases hj₁ : j = 1
  · subst j
    exact (edge_endpoint_fibre_le_one G _ x y).trans hf
  · have hj₂ : 2 ≤ j := by omega
    by_cases hne : ((lightPaths G f j).filter (fun p => p.first = x ∧ p.last = y)).Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hxy := (mem_filter.mp hp).2
      have hpl := (mem_filter.mp hp).1
      rw [lightPaths_large G f j hj₂] at hpl
      have hb := (mem_filter.mp hpl).2
      rw [hxy.1, hxy.2] at hb
      exact (Finset.card_le_card (Finset.filter_subset_filter _
        (lightPaths_subset_admissible G f j))).trans (Nat.le_of_lt hb)
    · simp [not_nonempty_iff_eq_empty.mp hne]

/-- Global proper-subpath fibre control for the complete admissible family. -/
theorem admissible_properSegmentBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : ℕ → ℕ) (j D : ℕ)
    (hD : ∀ m, 0 < m → m < j → 1 ≤ f m ∧ f m ≤ D) :
    ProperSegmentBound G (admissiblePaths G f j) D := by
  intro a m h hm hmj x y
  apply le_trans (Finset.card_le_card ?_)
    ((light_endpoint_fibre_le G f m hm (hD m hm hmj).1 x y).trans (hD m hm hmj).2)
  apply Finset.filter_subset_filter
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  exact (mem_filter.mp hp).2 a m hm hmj h

/-- Explicit recursive thresholds. They are chosen before the host and its
minimum/maximum degree, so no density multiplier occurs in their definition. -/
noncomputable def transferThreshold {V : Type*} [Fintype V]
    (B : SimpleGraph V) (c : V → Bool) (k t : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 =>
    let D := transferThreshold B c k t (m + 1)
    let q := 8 * t * D
    let l := k - (m + 2)
    1 + D + q * (2 * q) ^ leftOrder c *
      ((leftOrder c + 1) * D + pruningDegree B c (m + 2) l * (1 + D)) +
      (subdivisionBudget B c (m + 2 + l) + l + 1) * (m + 1) * D ^ 2

theorem transferThreshold_pos {V : Type*} [Fintype V]
    (B : SimpleGraph V) (c : V → Bool) (k t j : ℕ) :
    0 < transferThreshold B c k t j := by
  cases j with
  | zero => simp [transferThreshold]
  | succ j => cases j <;> simp only [transferThreshold] <;> omega

theorem transferThreshold_mono {V : Type*} [Fintype V]
    (B : SimpleGraph V) (c : V → Bool) (k t : ℕ) :
    Monotone (transferThreshold B c k t) := by
  apply monotone_nat_of_le_succ
  intro j
  cases j with
  | zero => simp [transferThreshold]
  | succ j => simp only [transferThreshold]; omega

/-- Simultaneous heavy-path tails for every `2 ≤ j ≤ k`, using one fixed
recursive threshold system and one fixed maximum-degree cutoff. -/
theorem all_heavy_path_tails
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (B : SimpleGraph V) (c : V → Bool) (hc : Turan.ProperBoolColor B c)
    (G : SimpleGraph W) [DecidableRel G.Adj] (color : W → Bool)
    (hcolor : Turan.ProperBoolColor G color) (k t Δ : ℕ) (ht : 0 < t)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hΔpos : 0 < Δ)
    (hlarge : 16 * t * transferThreshold B c k t k * leftOrder c ≤ Δ)
    (hfree : (Turan.UniversalApexSubdivision B c k).Free G)
    (j : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) :
    t * (heavyPaths (admissiblePaths G (transferThreshold B c k t) j)
      (transferThreshold B c k t j)).card ≤ Fintype.card W * Δ ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  let f := transferThreshold B c k t
  have hD : 0 < f (m + 1) := transferThreshold_pos B c k t _
  have hP : ProperSegmentBound G (admissiblePaths G f (m + 2)) (f (m + 1)) := by
    apply admissible_properSegmentBound
    intro n hn hnj
    exact ⟨transferThreshold_pos B c k t n, transferThreshold_mono B c k t (by omega)⟩
  have hk : m + 2 + (k - (m + 2)) = k := Nat.add_sub_of_le hjk
  apply heavy_path_tail B c hc G color hcolor m (k - (m + 2)) (f (m + 1)) t (f (m + 2)) Δ
    hD ht hΔpos hΔ (admissiblePaths G f (m + 2)) hP (Eq.mpr (congrArg (fun n => (Turan.UniversalApexSubdivision B c n).Free G) hk) hfree)
  · calc
      2 * (8 * t * f (m + 1)) * leftOrder c = 16 * t * f (m + 1) * leftOrder c := by ring
      _ ≤ 16 * t * f k * leftOrder c := by
        gcongr
        exact transferThreshold_mono B c k t (by omega)
      _ ≤ Δ := hlarge
  · dsimp only [f]
    rw [transferThreshold]
    omega
  · dsimp only [f]
    rw [transferThreshold]
    omega

end Turan.PathCounting
