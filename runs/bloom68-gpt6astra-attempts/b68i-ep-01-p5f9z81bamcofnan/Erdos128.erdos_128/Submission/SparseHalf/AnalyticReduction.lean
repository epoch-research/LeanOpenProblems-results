import Submission.SparseHalf.MinimumExchange

/-!
# Exact analytic form of the remaining conjecture

The theorem below is a reduction, not a proof of its analytic hypothesis.
All finite-set/fractional-half bridges, strict inequalities, and parity
conventions are proved here or in the imported modules.
-/

set_option autoImplicit false

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

lemma card_pos_of_dense_halves (G : SimpleGraph V) (hdense : DenseHalves G) :
    0 < Fintype.card V := by
  by_contra hn
  have hzero : Fintype.card V = 0 := by omega
  have hh := hdense (∅ : Set V) (by simp [hzero])
  have he : (G.induce (∅ : Set V)).edgeSet.ncard = 0 := by
    have h := empty_induced_edge_ncard G
    have hset : ((∅ : Finset V) : Set V) = (∅ : Set V) := Finset.coe_empty
    rw [hset] at h
    exact h
  simp [hzero, he] at hh

/-- The strict finite-set premise transfers to every uniform fractional half. -/
theorem uniform_half_dense (G : SimpleGraph V) (hdense : DenseHalves G)
    (x : V → ℝ) (hx : Half (fun _ : V ↦ 1/(Fintype.card V : ℝ)) x) :
    (1:ℝ)/50 < energy G x := by
  have hn := card_pos_of_dense_halves G hdense
  have hnR : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  obtain ⟨S, hS, he⟩ := uniform_fractional_to_floor G hn x hx
  have hh := hdense (S : Set V) (by simpa using (show 2*S.card+1 ≥ Fintype.card V by omega))
  have hhR : (Fintype.card V : ℝ)^2 <
      50 * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by exact_mod_cast hh
  have hn2 : 0 < (Fintype.card V : ℝ)^2 := sq_pos_of_pos hnR
  by_contra h
  have hx' : energy G x ≤ 1/50 := le_of_not_gt h
  have hp := mul_le_mul_of_nonneg_left hx' hn2.le
  nlinarith

/-- A finite counterexample supplies a genuine extreme analytic minimum with
threshold strictly above `2/25` and at most `1/4`. -/
theorem dense_halves_extreme_minimum (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hdense : DenseHalves G) :
    ∃ s : V → ℝ, IsMinimumHalf G (fun _ : V ↦ 1/(Fintype.card V : ℝ)) s ∧
      (fractional (fun _ : V ↦ 1/(Fintype.card V : ℝ)) s).card ≤ 1 ∧
      1/50 < energy G s ∧
      ∃ ell : ℝ, 2/25 < ell ∧ ell ≤ 1/4 ∧
        (∀ v, 0 < s v → degree G s v ≤ ell) ∧
        (∀ v, s v < 1/(Fintype.card V : ℝ) → ell ≤ degree G s v) := by
  have hn := card_pos_of_dense_halves G hdense
  have hnR : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  let w := fun _ : V ↦ 1/(Fintype.card V : ℝ)
  have hw : ∀ v, 0 ≤ w v := fun _ ↦ div_nonneg (by norm_num) hnR.le
  have hmw : mass w = 1 := uniform_mass hn
  obtain ⟨s, hs, hf⟩ := exists_extreme_minimum_half G w hw hmw
  have he := uniform_half_dense G hdense s hs.1
  obtain ⟨ell, hred, hblue, hlo, hhi⟩ := minimum_half_threshold G hG w s hmw hs
    (by linarith)
  exact ⟨s, hs, hf, he, ell, by linarith, hhi, hred, hblue⟩

/-- A sufficient analytic theorem for the as-yet unresolved case. This statement
makes the remaining mathematical hypothesis explicit; it is not asserted here. -/
theorem triangle_of_dense_halves_of_minimum_bound (G : SimpleGraph V)
    (hbound : ∀ (w : V → ℝ), (∀ v, 0 ≤ w v) → mass w = 1 →
      G.CliqueFree 3 →
      (∀ I : Finset V, G.IsIndepSet (I : Set V) → mass (restrict w I) < 2/5) →
      ∀ s : V → ℝ, IsMinimumHalf G w s → energy G s ≤ 1/50)
    (hdense : DenseHalves G) : ¬ G.CliqueFree 3 := by
  intro hG
  have hn := card_pos_of_dense_halves G hdense
  have hnR : (0:ℝ) < Fintype.card V := by exact_mod_cast hn
  let w := fun _ : V ↦ 1/(Fintype.card V : ℝ)
  have hw : ∀ v, 0 ≤ w v := fun _ ↦ div_nonneg (by norm_num) hnR.le
  have hmw : mass w = 1 := uniform_mass hn
  have hsmall : ∀ I : Finset V, G.IsIndepSet (I : Set V) →
      mass (restrict w I) < 2/5 := by
    intro I hI
    have hi := independent_set_small_of_counterexample G hG hdense (I : Set V) hI
    rw [Set.ncard_coe_finset] at hi
    have hiR : (5:ℝ)*(I.card:ℝ) < 2*(Fintype.card V:ℝ) := by exact_mod_cast hi
    change mass (restrict (fun _ : V ↦ 1/(Fintype.card V : ℝ)) I) < 2/5
    rw [uniform_restrict_mass]
    exact (div_lt_iff₀ hnR).mpr (by linarith)
  obtain ⟨s, hs⟩ := exists_minimum_half G w hw hmw
  exact (uniform_half_dense G hdense s hs.1).not_ge (hbound w hw hmw hG hsmall s hs)

end SparseHalf
