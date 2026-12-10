import Submission.StarWindowEnergy

/-!
# Deterministic terminal-plus-shadow mask comparison

For an ORIGINAL reference graph, `Z` may include terminals and forbidden
interiors. Harmonicity is imposed on all of `Z`. The main theorem proves
`(1 - 2 ε - 4 ρ - θ) E_G(f) ≤ E_((G-J)[V\Z])(f)`.

The assumptions are explicit local quadratic and neighbor-count inequalities;
this file does not assert that a random mask satisfies them. In particular,
there is no full-space bound on the Laplacian of all edges incident with `Z`.
The right side is an actual graph obtained by edge deletion and vertex masking.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators
noncomputable section

namespace StarWindow

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The induced survivor graph, retaining the old labels as isolates on the mask. -/
def puncture (Z : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ∉ Z ∧ w ∉ Z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (Z : Finset V) : DecidableRel (puncture G Z).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

@[simp] lemma puncture_adj (Z : Finset V) (v w : V) :
    (puncture G Z).Adj v w ↔ G.Adj v w ∧ v ∉ Z ∧ w ∉ Z := Iff.rfl

lemma puncture_le (Z : Finset V) : puncture G Z ≤ G := fun _ _ h => h.1

/-- The actual number of original neighbors in the mask, as a real number. -/
def maskDegree (Z : Finset V) (v : V) : ℝ :=
  ∑ w ∈ Z, if G.Adj v w then 1 else 0

lemma maskDegree_eq_card (Z : Finset V) (v : V) :
    maskDegree G Z v = ((Z.filter (G.Adj v)).card : ℝ) := by
  simp [maskDegree, Finset.sum_boole]

lemma maskDegree_nonneg (Z : Finset V) (v : V) : 0 ≤ maskDegree G Z v := by
  rw [maskDegree_eq_card]
  positivity

lemma maskDegree_univ (v : V) : maskDegree G Finset.univ v = (G.degree v : ℝ) := by
  exact (G.degree_eq_sum_if_adj (R := ℝ) v).symm

/-- A strict relative neighbor mask cannot remove every vertex of a positive graph. -/
theorem exists_survivor [Nonempty V] (Z : Finset V) {ρ : ℝ} (hρ : ρ < 1)
    (hpositive : ∀ v, 0 < G.degree v)
    (hdegree : ∀ v, maskDegree G Z v ≤ ρ * (G.degree v : ℝ)) : ∃ v, v ∉ Z := by
  classical
  by_contra h
  push Not at h
  have hZ : Z = Finset.univ := Finset.eq_univ_iff_forall.mpr h
  let v : V := Classical.choice inferInstance
  have hb := hdegree v
  rw [hZ, maskDegree_univ] at hb
  have hp : (0 : ℝ) < G.degree v := by exact_mod_cast hpositive v
  nlinarith

/-- Discrete harmonicity in the original graph, not in a later current graph. -/
def HarmonicOn (Z : Finset V) (f : V → ℝ) : Prop :=
  ∀ v ∈ Z, f v = average G f v

lemma mask_neighbors_sum (Z : Finset V) (a : V → ℝ) :
    (∑ v ∈ Z, ∑ w, if G.Adj v w then a w else 0) =
      ∑ w, maskDegree G Z w * a w := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [maskDegree, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj v w
  · simp [h, h.symm]
  · have h' : ¬G.Adj w v := fun h' => h h'.symm
    simp [h, h']

lemma sum_mask_edge_left (Z : Finset V) (f : V → ℝ) :
    (∑ v, ∑ w, if v ∈ Z then edgeEnergy G f v w else 0) = starMask G Z f := by
  have he (v : V) : (∑ w, if v ∈ Z then edgeEnergy G f v w else 0) =
      if v ∈ Z then starEnergy G f v else 0 := by
    by_cases hv : v ∈ Z <;> simp [hv, starEnergy]
  simp only [he, Finset.sum_ite_mem, Finset.univ_inter, starMask]

lemma sum_mask_edge_right (Z : Finset V) (f : V → ℝ) :
    (∑ v, ∑ w, if w ∈ Z then edgeEnergy G f v w else 0) = starMask G Z f := by
  rw [Finset.sum_comm]
  simp_rw [edgeEnergy_symm G f]
  exact sum_mask_edge_left G Z f

/-- The star sum only OVERcounts removed energy; it counts masked internal edges twice. -/
lemma energy_le_puncture_add_starMask (Z : Finset V) (f : V → ℝ) :
    energy G f ≤ energy (puncture G Z) f + starMask G Z f := by
  have hp (v w : V) : edgeEnergy G f v w ≤
      edgeEnergy (puncture G Z) f v w +
        (if v ∈ Z then edgeEnergy G f v w else 0) +
        (if w ∈ Z then edgeEnergy G f v w else 0) := by
    by_cases hv : v ∈ Z <;> by_cases hw : w ∈ Z <;>
      by_cases he : G.Adj v w <;>
      simp [edgeEnergy, puncture_adj, hv, hw, he, sq_nonneg]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) =>
    Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset V)) => hp v w
  simp only [Finset.sum_add_distrib, sum_mask_edge_left, sum_mask_edge_right] at hs
  change (∑ v, starEnergy G f v) ≤
    (∑ v, starEnergy (puncture G Z) f v) + starMask G Z f + starMask G Z f at hs
  rw [sum_starEnergy, sum_starEnergy] at hs
  linarith

/-- First half of harmonic deletion, before using any mask estimates. -/
lemma harmonic_starMask_le (Z : Finset V) (f : V → ℝ) (hf : HarmonicOn G Z f) :
    starMask G Z f ≤ 2 * smoothedMask G Z f +
      2 * ∑ w, maskDegree G Z w * residual G f w ^ 2 := by
  have hp (v : V) (hv : v ∈ Z) (w : V) : edgeEnergy G f v w ≤
      2 * edgeEnergy G (average G f) v w +
        2 * (if G.Adj v w then residual G f w ^ 2 else 0) := by
    by_cases he : G.Adj v w
    · simp only [edgeEnergy, he, if_true]
      rw [hf v hv]
      unfold residual
      nlinarith [sq_nonneg (average G f v - average G f w + (f w - average G f w))]
    · simp [edgeEnergy, he]
  have hs := Finset.sum_le_sum fun v (hv : v ∈ Z) =>
    Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset V)) => hp v hv w
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mask_neighbors_sum] at hs
  exact hs

/-- The second half uses the proved normalized Laplacian estimate, not a spectral oracle. -/
lemma mask_residual_le (Z : Finset V) (f : V → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdegree : ∀ w, maskDegree G Z w ≤ ρ * (G.degree w : ℝ)) :
    (∑ w, maskDegree G Z w * residual G f w ^ 2) ≤ 2 * ρ * energy G f := by
  calc
    (∑ w, maskDegree G Z w * residual G f w ^ 2) ≤
        ∑ w, (ρ * (G.degree w : ℝ)) * residual G f w ^ 2 := by
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hdegree w) (sq_nonneg _)
    _ = ρ * ∑ w, (G.degree w : ℝ) * residual G f w ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      ring
    _ ≤ ρ * (2 * energy G f) := mul_le_mul_of_nonneg_left (residual_energy_le G f) hρ
    _ = 2 * ρ * energy G f := by ring

/-- Harmonic-mask comparison with the exact LSMW coefficients `2 ε + 4 ρ`.
This is deliberately a local theorem about a specified harmonic vector. -/
theorem harmonic_mask_comparison (Z : Finset V) (f : V → ℝ)
    (hf : HarmonicOn G Z f) {ε ρ : ℝ} (hρ : 0 ≤ ρ)
    (hdegree : ∀ w, maskDegree G Z w ≤ ρ * (G.degree w : ℝ))
    (hmask : smoothedMask G Z f ≤ ε * energy G f) :
    (1 - 2 * ε - 4 * ρ) * energy G f ≤ energy (puncture G Z) f ∧
      energy (puncture G Z) f ≤ energy G f := by
  constructor
  · have h₁ := energy_le_puncture_add_starMask G Z f
    have h₂ := harmonic_starMask_le G Z f hf
    have h₃ := mask_residual_le G Z f hρ hdegree
    nlinarith
  · exact energy_mono G (puncture_le G Z) f

/-- Removing committed edges costs at most their full ORIGINAL-reference energy. -/
lemma puncture_energy_le_current_add (J : SimpleGraph V) [DecidableRel J.Adj]
    (Z : Finset V) (f : V → ℝ) :
    energy (puncture G Z) f ≤ energy (puncture (G \ J) Z) f + energy J f := by
  have hp (v w : V) : edgeEnergy (puncture G Z) f v w ≤
      edgeEnergy (puncture (G \ J) Z) f v w + edgeEnergy J f v w := by
    by_cases hv : v ∈ Z <;> by_cases hw : w ∈ Z <;>
      by_cases hg : G.Adj v w <;> by_cases hj : J.Adj v w <;>
      simp [edgeEnergy, puncture_adj, SimpleGraph.sdiff_adj, hv, hw, hg, hj, sq_nonneg]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset V)) =>
    Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset V)) => hp v w
  simp only [Finset.sum_add_distrib] at hs
  change (∑ v, starEnergy (puncture G Z) f v) ≤
    (∑ v, starEnergy (puncture (G \ J) Z) f v) + (∑ v, starEnergy J f v) at hs
  rw [sum_starEnergy, sum_starEnergy, sum_starEnergy] at hs
  linarith

/-- Deterministic analytic core of corrected Lemma S*: the old-reference mask and
old-reference committed-edge budget control the actual current surviving graph. -/
theorem harmonic_mask_current_comparison (J : SimpleGraph V) [DecidableRel J.Adj]
    (Z : Finset V) (f : V → ℝ) (hf : HarmonicOn G Z f) {ε ρ θ : ℝ} (hρ : 0 ≤ ρ)
    (hdegree : ∀ w, maskDegree G Z w ≤ ρ * (G.degree w : ℝ))
    (hmask : smoothedMask G Z f ≤ ε * energy G f)
    (hcommitted : energy J f ≤ θ * energy G f) :
    (1 - 2 * ε - 4 * ρ - θ) * energy G f ≤ energy (puncture (G \ J) Z) f := by
  have h₁ := (harmonic_mask_comparison G Z f hf hρ hdegree hmask).1
  have h₂ := puncture_energy_le_current_add G J Z f
  nlinarith

/-- The exact `25/32` factor used in the corrected local LSMW API. -/
theorem harmonic_mask_current_comparison_25_32 (J : SimpleGraph V) [DecidableRel J.Adj]
    (Z : Finset V) (f : V → ℝ) (hf : HarmonicOn G Z f)
    (hdegree : ∀ w, maskDegree G Z w ≤ (1 / 64 : ℝ) * (G.degree w : ℝ))
    (hmask : smoothedMask G Z f ≤ (1 / 64 : ℝ) * energy G f)
    (hcommitted : energy J f ≤ (1 / 8 : ℝ) * energy G f) :
    (25 / 32 : ℝ) * energy G f ≤ energy (puncture (G \ J) Z) f := by
  have h := harmonic_mask_current_comparison G J Z f hf (by norm_num) hdegree hmask hcommitted
  norm_num at h ⊢
  exact h

end StarWindow
