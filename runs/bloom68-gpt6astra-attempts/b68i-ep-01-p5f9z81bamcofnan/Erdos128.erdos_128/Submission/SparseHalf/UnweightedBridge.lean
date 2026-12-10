import Submission.SparseHalf.LargeIndependence

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

noncomputable def indicator (S : Finset V) : V → ℝ := restrict (fun _ ↦ 1) S
omit [Fintype V] in
lemma indicator_nonneg (S : Finset V) (v : V) : 0 ≤ indicator S v :=
  restrict_nonneg (fun _ ↦ by norm_num) S v
lemma mass_indicator (S : Finset V) : mass (indicator S) = S.card := by
  rw [indicator, mass_restrict]
  simp

/-- Fractional half rounding gives exactly floor(n/2), including odd n. -/
theorem round_half_to_floor (G : SimpleGraph V) (x : V → ℝ)
    (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm : mass x = (Fintype.card V : ℝ)/2) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧ energy G (indicator S) ≤ energy G x := by
  classical
  obtain ⟨y, hy, hym, hye, hyf⟩ := round_all G (fun _ ↦ 1) x hx
  let S := univ.filter (fun v ↦ y v = 1)
  let r := fun v ↦ y v - indicator S v
  have hc (v : V) : indicator S v ≤ y v := by
    by_cases hv : y v = 1
    · simp [indicator, restrict, S, hv]
    · simpa [indicator, restrict, S, hv] using (hy v).1
  have hr (v : V) : 0 ≤ r v := sub_nonneg.mpr (hc v)
  have hrlt (v : V) : r v < 1 := by
    by_cases hv : y v = 1
    · simp [r, indicator, restrict, S, hv]
    · have hlt : y v < 1 := lt_of_le_of_ne (hy v).2 hv
      simpa [r, indicator, restrict, S, hv] using hlt
  have hrs (v : V) (hv : v ∉ fractional (fun _ ↦ 1) y) : r v = 0 := by
    simp only [fractional, mem_filter, mem_univ, true_and, not_and] at hv
    by_cases hv0 : y v = 0
    · simp [r, indicator, restrict, S, hv0]
    · have hp : 0 < y v := lt_of_le_of_ne (hy v).1 (Ne.symm hv0)
      have hv1 : y v = 1 := le_antisymm (hy v).2 (not_lt.mp (hv hp))
      simp [r, indicator, restrict, S, hv1]
  have hrm : mass r < 1 := by
    by_cases hn : (fractional (fun _ ↦ 1) y).Nonempty
    · obtain ⟨v, hv⟩ := hn
      have hsum : mass r = r v := by
        apply sum_eq_single v
        · intro u _ huv
          apply hrs u
          intro hu
          exact huv (Finset.card_le_one.mp hyf u hu v hv)
        · simp
      rw [hsum]
      exact hrlt v
    · have hh : mass r = 0 := by
        apply sum_eq_zero
        intro v _
        apply hrs v
        exact fun hv ↦ hn ⟨v, hv⟩
      rw [hh]; norm_num
  have hid : mass y = (S.card : ℝ) + mass r := by
    rw [← mass_indicator S, ← mass_add]
    congr 1
    ext v
    dsimp [r]
    ring
  have hym' : mass y = (Fintype.card V : ℝ)/2 := hym.trans hm
  have hlo : 2*S.card ≤ Fintype.card V := by
    have : (2:ℝ)*(S.card:ℝ) ≤ (Fintype.card V:ℝ) := by linarith [mass_nonneg hr]
    exact_mod_cast this
  have hhi : Fintype.card V < 2*(S.card+1) := by
    have : (Fintype.card V:ℝ) < 2*((S.card:ℝ)+1) := by linarith
    exact_mod_cast this
  refine ⟨S, by omega, ?_⟩
  exact (energy_mono G (indicator_nonneg S) hc).trans hye

lemma bilin_restrict (G : SimpleGraph V) (x y : V → ℝ) (S T : Finset V) :
    bilin G (restrict x S) (restrict y T) = ∑ u ∈ S, ∑ v ∈ T, coeff G u v * x u * y v := by
  classical
  simp [bilin, restrict, mul_ite, ite_mul, Finset.sum_ite_irrel]

lemma sum_coeff_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (∑ u, coeff G v u) = (G.degree v : ℝ) := by
  classical
  calc
    (∑ u, coeff G v u) = ∑ u, (if G.Adj v u then (1:ℝ) else 0) := by
      apply sum_congr rfl
      intro u _
      by_cases h : G.Adj v u <;> simp [coeff, h]
    _ = _ := by
      rw [Finset.sum_boole]
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

/-- Exact normalization: the energy of a 0/1 vector is the number of unordered
edges in the induced subgraph. -/
theorem energy_indicator (G : SimpleGraph V) (S : Finset V) :
    energy G (indicator S) = ((G.induce (S : Set V)).edgeSet.ncard : ℝ) := by
  classical
  have hs : energy G (indicator S) = (∑ u : (S : Set V), ∑ v : (S : Set V),
      coeff (G.induce (S : Set V)) u v)/2 := by
    rw [energy, indicator, bilin_restrict]
    simp only [mul_one]
    congr 1
    rw [Finset.sum_subtype S (fun _ ↦ Iff.rfl)]
    apply sum_congr rfl
    intro u _
    rw [Finset.sum_subtype S (fun _ ↦ Iff.rfl)]
    rfl
  rw [hs]
  simp_rw [sum_coeff_eq_degree]
  rw [← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
  have hn : (G.induce (S : Set V)).edgeSet.ncard = (G.induce (S : Set V)).edgeFinset.card := by
    exact Set.ncard_eq_toFinset_card' _
  rw [hn]
  norm_cast
  push_cast
  ring

end SparseHalf
