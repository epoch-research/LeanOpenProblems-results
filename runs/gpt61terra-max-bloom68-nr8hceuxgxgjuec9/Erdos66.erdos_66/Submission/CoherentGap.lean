import Submission.Counting
import Submission.DigitProducts
import Submission.QuadraticCoset

/-!
# Sparse active slices force small ordinary representation counts

This file proves the ordinary-integer counting step used by
`CoherentOddFieldTower.md` and combines it with the algebraic coset bound in
`QuadraticCoset.lean`.  It does not formalize the character realization or
resolve Erdős Problem 66.  No hypothesis concerns carries.
-/

namespace Erdos66

open Filter AdditiveCombinatorics
open scoped Topology

/-- Members of `A` in the closed interval `[M,n]`. -/
noncomputable def activeSlice (A : Set ℕ) (M n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc M n).filter (fun a ↦ a ∈ A)

@[simp] theorem mem_activeSlice (A : Set ℕ) (M n a : ℕ) :
    a ∈ activeSlice A M n ↔ M ≤ a ∧ a ≤ n ∧ a ∈ A := by
  classical
  simp [activeSlice, and_assoc]

/-- If `n ≥ 2M`, each ordered representation of `n` contains a summand in
`[M,n]`.  Charging it to that summand gives at most two charges per point. -/
theorem sumRep_le_twice_activeSlice (A : Set ℕ) (M n : ℕ) (hn : 2 * M ≤ n) :
    sumRep A n ≤ 2 * (activeSlice A M n).card := by
  classical
  let s := representations A n
  let left := s.filter (fun p ↦ M ≤ p.1)
  let right := s.filter (fun p ↦ ¬ M ≤ p.1)
  have hleft : left.card ≤ (activeSlice A M n).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      simp only [Finset.mem_coe, left, Finset.mem_filter, s, mem_representations] at hp
      simp only [Finset.mem_coe, mem_activeSlice]
      exact ⟨hp.2, by omega, hp.1.2.1⟩
    · intro ⟨a, b⟩ hp ⟨x, y⟩ hq heq
      simp only [Finset.mem_coe, left, Finset.mem_filter, s, mem_representations] at hp hq
      apply Prod.ext heq
      omega
  have hright : right.card ≤ (activeSlice A M n).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      simp only [Finset.mem_coe, right, Finset.mem_filter, s, mem_representations] at hp
      simp only [Finset.mem_coe, mem_activeSlice]
      exact ⟨by omega, by omega, hp.1.2.2⟩
    · intro ⟨a, b⟩ hp ⟨x, y⟩ hq heq
      simp only [Finset.mem_coe, right, Finset.mem_filter, s, mem_representations] at hp hq
      apply Prod.ext _ heq
      omega
  have hsplit : left.card + right.card = s.card := by
    simpa only [left, right] using
      (Finset.card_filter_add_card_filter_not (s := s) (fun p ↦ M ≤ p.1))
  have hs : s.card = sumRep A n := card_representations A n
  omega

/-- If the active integer slice is covered by an encoded family of `D`
non-old subfield cosets and `s` quadratic graphs, then the ordered ordinary
representation count is at most `4Ds`.  The encoding need not preserve
addition or even be injective. -/
theorem sumRep_le_four_coset_graph_family {K : Type*} [Field K] [Fintype K]
    (A : Set ℕ) (M n : ℕ) (hn : 2 * M ≤ n)
    (F : Subfield K) (htwo : (2 : K) ≠ 0) (denoms : Finset K)
    (centers : Finset (K × K)) (hd : ∀ d ∈ denoms, d ≠ 0)
    (hnew : ∀ z ∈ centers, z.1 ∉ F ∨ z.2 ∉ F) (encode : K × K → ℕ)
    (hcover : ∀ a ∈ activeSlice A M n,
      ∃ z ∈ quadraticCosetFamily F denoms centers, encode z = a) :
    sumRep A n ≤ 4 * centers.card * denoms.card := by
  classical
  let family := quadraticCosetFamily F denoms centers
  have hsub : activeSlice A M n ⊆ family.image encode := by
    intro a ha
    obtain ⟨z, hz, hza⟩ := hcover a ha
    exact Finset.mem_image.mpr ⟨z, hz, hza⟩
  have hcard : (activeSlice A M n).card ≤ family.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  have hfamily : family.card ≤ 2 * centers.card * denoms.card :=
    quadraticCosetFamily_card_le F htwo denoms centers hd hnew
  calc
    sumRep A n ≤ 2 * (activeSlice A M n).card := sumRep_le_twice_activeSlice A M n hn
    _ ≤ 2 * (2 * centers.card * denoms.card) := Nat.mul_le_mul_left 2 (hcard.trans hfamily)
    _ = 4 * centers.card * denoms.card := by ring

/-- A nonzero Erdős-66 limit forces at least a logarithmic number of active
points in `[M,2M]` at every sufficiently large `M`. -/
theorem activeSlice_eventually_ge_log (A : Set ℕ) (c : ℝ)
    (hc : c ≠ 0)
    (h : Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) :
    ∀ᶠ M : ℕ in atTop,
      (c / 4) * Real.log ((2 * M : ℕ) : ℝ) ≤ (activeSlice A M (2 * M)).card := by
  have hcpos : 0 < c := sumRep_limit_pos A c hc h
  obtain ⟨N, hN⟩ := (sumRep_eventually_bounds A c hcpos h).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop N] with M hM
  have hlow := (hN (2 * M) (by omega)).1
  have hnat := sumRep_le_twice_activeSlice A M (2 * M) (by omega)
  have hreal : (sumRep A (2 * M) : ℝ) ≤ 2 * (activeSlice A M (2 * M)).card := by
    exact_mod_cast hnat
  linarith

/-- An unbounded sequence of slices of size `o(log(2M))` excludes a nonzero
logarithmic self-convolution limit for this set. -/
theorem no_nonzero_limit_of_sparse_activeSlices (A : Set ℕ) (M : ℕ → ℕ)
    (hM : Tendsto M atTop atTop)
    (hsmall : Tendsto
      (fun j : ℕ ↦ ((activeSlice A (M j) (2 * M j)).card : ℝ) /
        Real.log ((2 * M j : ℕ) : ℝ)) atTop (𝓝 0)) :
    ∀ c : ℝ, c ≠ 0 →
      ¬ Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c) := by
  intro c hc h
  have hcpos : 0 < c := sumRep_limit_pos A c hc h
  have hforced := hM.eventually (activeSlice_eventually_ge_log A c hc h)
  have hsmall' := hsmall.eventually (Iio_mem_nhds (show (0 : ℝ) < c / 4 by linarith))
  have hlarge := hM.eventually (eventually_ge_atTop (2 : ℕ))
  obtain ⟨j, hjforced, hjsmall, hjlarge⟩ := (hforced.and (hsmall'.and hlarge)).exists
  have hlog : 0 < Real.log ((2 * M j : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * M j by omega))
  have hlower : c / 4 ≤ ((activeSlice A (M j) (2 * M j)).card : ℝ) /
      Real.log ((2 * M j : ℕ) : ℝ) := (le_div_iff₀ hlog).mpr hjforced
  linarith

end Erdos66
