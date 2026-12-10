import Submission.SparseHalf.UnweightedBridge

/-!
# Checked large-independence component of Erdős 128

A triangle-free finite graph with an independent set of size at least 2n/5
has a set of exactly floor(n/2) vertices inducing at most n²/50 unordered edges.
This file does not assert the unrestricted sparse-half conjecture.
-/

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace SparseHalf
open Finset SparseHalfLocal
variable {V : Type*} [Fintype V]

lemma uniform_mass (hn : 0 < Fintype.card V) :
    mass (fun _ : V ↦ 1 / (Fintype.card V : ℝ)) = 1 := by
  have hn' : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  simp [mass, hn']
lemma uniform_restrict_mass (I : Finset V) :
    mass (restrict (fun _ : V ↦ 1 / (Fintype.card V : ℝ)) I) =
      (I.card : ℝ) / (Fintype.card V : ℝ) := by
  rw [mass_restrict]
  simp [div_eq_mul_inv]

/-- The uniform-weight bridge, with the exact unordered-edge normalization. -/
theorem uniform_fractional_to_floor (G : SimpleGraph V) (hn : 0 < Fintype.card V)
    (x : V → ℝ) (hx : Half (fun _ : V ↦ 1 / (Fintype.card V : ℝ)) x) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
        (Fintype.card V : ℝ)^2 * energy G x := by
  let n := (Fintype.card V : ℝ)
  have hn0 : 0 < n := by dsimp [n]; exact_mod_cast hn
  let y := fun v ↦ n * x v
  have hy : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
    intro v
    refine ⟨mul_nonneg hn0.le (hx.1 v).1, ?_⟩
    have hh := mul_le_mul_of_nonneg_left (hx.1 v).2 hn0.le
    have hcancel : n * (1/n) = 1 := by field_simp
    change n*x v ≤ 1
    change n*x v ≤ n*(1/n) at hh
    rwa [hcancel] at hh
  have hym : mass y = (Fintype.card V : ℝ)/2 := by
    rw [show y = fun v ↦ n*x v from rfl, mass_smul]
    change n*(∑ v, x v) = _
    rw [hx.2]
    dsimp [n]
    ring
  obtain ⟨S, hS, he⟩ := round_half_to_floor G y hy hym
  refine ⟨S, hS, ?_⟩
  rw [energy_indicator] at he
  dsimp [y] at he
  rw [energy_smul] at he
  exact he

lemma empty_induced_edge_ncard (G : SimpleGraph V) :
    (G.induce ((∅ : Finset V) : Set V)).edgeSet.ncard = 0 := by
  have h : energy G (indicator (∅ : Finset V)) = 0 := by
    classical
    simp [indicator, restrict, energy, bilin]
  rw [energy_indicator] at h
  exact_mod_cast h

/-- A quantitative unweighted version, valid for even, odd, and zero order. -/
theorem unweighted_large_independent_half (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (ρ : ℝ) (hρ0 : 3/8 ≤ ρ) (hρ1 : ρ ≤ 1/2)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hsize : ρ * (Fintype.card V : ℝ) ≤ (I.card : ℝ)) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
        (Fintype.card V : ℝ)^2 * (ρ/2*(1/2-ρ)) := by
  by_cases hn : Fintype.card V = 0
  · refine ⟨∅, by simp [hn], ?_⟩
    rw [empty_induced_edge_ncard, hn]
    norm_num
  · have hn0 : 0 < Fintype.card V := Nat.pos_of_ne_zero hn
    have hnR : (0:ℝ) < Fintype.card V := by exact_mod_cast hn0
    let w := fun _ : V ↦ 1/(Fintype.card V : ℝ)
    have hw : ∀ v, 0 ≤ w v := fun _ ↦ div_nonneg (by norm_num) hnR.le
    have hIm : ρ ≤ mass (restrict w I) := by
      rw [show w = fun _ : V ↦ 1/(Fintype.card V : ℝ) from rfl, uniform_restrict_mass]
      exact (le_div_iff₀ hnR).mpr hsize
    obtain ⟨x, hx, he⟩ := weighted_large_independent_half G hG w hw (uniform_mass hn0)
      ρ hρ0 hρ1 ⟨I, hI, hIm⟩
    obtain ⟨S, hS, hSe⟩ := uniform_fractional_to_floor G hn0 x hx
    exact ⟨S, hS, hSe.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))⟩

/-- The exact integer two-fifths statement. `2*n ≤ 5*|I|` avoids any ambiguity
between a real threshold and truncated natural division. -/
theorem sparse_floor_half_of_independent_two_fifths_finset
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (hsize : 2 * Fintype.card V ≤ 5 * I.card) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      50 * (G.induce (S : Set V)).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hsizeR : (2:ℝ) * Fintype.card V ≤ 5 * (I.card : ℝ) := by exact_mod_cast hsize
  obtain ⟨S, hS, he⟩ := unweighted_large_independent_half G hG (2/5)
    (by norm_num) (by norm_num) I hI (by linarith)
  refine ⟨S, hS, ?_⟩
  have hh : (50:ℝ) * ((G.induce (S : Set V)).edgeSet.ncard : ℝ) ≤
      (Fintype.card V : ℝ)^2 := by nlinarith
  exact_mod_cast hh

/-- Set/ncard interface matching the sparse floor-half formulation of the target.
No parity, nonemptiness, or maximality assumption is present. -/
theorem sparse_floor_half_of_independent_two_fifths
    (G : SimpleGraph V) (hG : G.CliqueFree 3)
    (hI : ∃ I : Set V, G.IsIndepSet I ∧ 2 * Fintype.card V ≤ 5 * I.ncard) :
    ∃ S : Set V, S.ncard = Fintype.card V / 2 ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨I, hI, hsize⟩ := hI
  have hIf : G.IsIndepSet (I.toFinset : Set V) := by simpa using hI
  have hsizef : 2 * Fintype.card V ≤ 5 * I.toFinset.card := by
    rwa [Set.ncard_eq_toFinset_card'] at hsize
  obtain ⟨S, hS, he⟩ := sparse_floor_half_of_independent_two_fifths_finset G hG I.toFinset hIf hsizef
  exact ⟨(S : Set V), by simpa using hS, he⟩

/-- The corresponding restricted implication in the exact target's syntax. -/
theorem triangle_of_dense_halves_of_large_independent
    (G : SimpleGraph V)
    (hI : ∃ I : Set V, G.IsIndepSet I ∧ 2 * Fintype.card V ≤ 5 * I.ncard)
    (hdense : ∀ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce S).edgeSet.ncard > Fintype.card V ^ 2) :
    ¬ G.CliqueFree 3 := by
  intro hG
  obtain ⟨S, hS, he⟩ := sparse_floor_half_of_independent_two_fifths G hG hI
  exact (hdense S (by omega)).not_ge he

end SparseHalf
