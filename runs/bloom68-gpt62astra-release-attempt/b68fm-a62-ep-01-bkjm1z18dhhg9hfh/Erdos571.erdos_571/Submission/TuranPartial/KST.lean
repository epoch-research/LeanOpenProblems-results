import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Data.Fintype.CardEmbedding

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # The ordinary Kővári–Sós–Turán upper bound

Count a star as a center together with an embedding of `Fin s` into its neighborhood.
No bipartition is imposed on the host graph, and copies need not be induced.
-/

open Filter Finset SimpleGraph

namespace TuranPartial

/-- The single forbidden graph `K_{s,t}`, before relabeling its vertices by `Fin (s+t)`. -/
abbrev biclique (s t : ℕ) := completeBipartiteGraph (Fin s) (Fin t)

/-- In a `K_{s,t}`-free graph an ordered list of `s` distinct leaves can have at most
`t-1` centers. Counting the same stars by center gives a sum of falling factorials. -/
theorem ordered_star_count {V : Type*} [Fintype V] {s t : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hf : (biclique s t).Free G) :
    ∑ v, (G.degree v).descFactorial s ≤ (t - 1) * (Fintype.card V).descFactorial s := by
  classical
  let R (v : V) (f : Fin s ↪ V) := ∀ i, f i ∈ G.neighborSet v
  have above (v : V) : (univ.bipartiteAbove R v).card = (G.degree v).descFactorial s := calc
    _ = Fintype.card {f : Fin s ↪ V // R v f} := (Fintype.card_subtype (R v)).symm
    _ = Fintype.card (Fin s ↪ G.neighborSet v) :=
      Fintype.card_congr (Equiv.codRestrict (Fin s) (G.neighborSet v))
    _ = _ := by rw [Fintype.card_embedding_eq, Fintype.card_fin, G.card_neighborSet_eq_degree]
  have below (f : Fin s ↪ V) : (univ.bipartiteBelow R f).card < t := by
    by_contra! h
    obtain ⟨C, hC, hc⟩ := exists_subset_card_eq h
    apply hf
    refine completeBipartiteGraph_isContained_iff.mpr
      ⟨univ.map f, C, by simp, by simpa using hc, ?_⟩
    intro x hx v hv
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    have hvi : G.Adj v (f i) := ((mem_bipartiteBelow R).mp (hC hv)).2 i
    exact hvi.symm
  calc
    ∑ v, (G.degree v).descFactorial s = ∑ v, (univ.bipartiteAbove R v).card := by simp_rw [above]
    _ = ∑ f, (univ.bipartiteBelow R f).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _f : Fin s ↪ V, (t - 1) := sum_le_sum fun f _ ↦ Nat.le_sub_one_of_lt (below f)
    _ = _ := by simp [Nat.mul_comm]

/-- Kővári–Sós–Turán, in a form valid at every host order (including `n = 0`).
We use truncated natural degrees `D(v) = d(v)+1-s`, so that `D(v)^s` is bounded by
the number of ordered stars at `v`. The power mean inequality then bounds `∑ v, D(v)`.
-/
theorem kst_upper {s t : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (extremalNumber n (biclique s t) : ℝ) ≤
      (((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (2 - 1 / (s : ℝ)) +
        ((s - 1 : ℕ) : ℝ) * n) / 2 := by
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg (V := Fin n) _ (by positivity)).mpr
  intro G _ hf
  let D (v : Fin n) := G.degree v + 1 - s
  have hstars : ∑ v, D v ^ s ≤ (t - 1) * n ^ s := calc
    _ ≤ ∑ v, (G.degree v).descFactorial s := sum_le_sum fun v _ ↦ Nat.pow_sub_le_descFactorial _ _
    _ ≤ (t - 1) * n.descFactorial s := by simpa using ordered_star_count G hf
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n s)
  have hj : (∑ v, D v) ^ s ≤ n ^ (s - 1) * ∑ v, D v ^ s := by
    simpa [Nat.sub_add_cancel hs] using pow_sum_le_card_mul_sum_pow
      (s := univ) (f := D) (fun _ _ ↦ Nat.zero_le _) (s - 1)
  have hmoment : (∑ v, D v) ^ s ≤ (t - 1) * n ^ (s - 1 + s) := calc
    _ ≤ n ^ (s - 1) * ((t - 1) * n ^ s) := hj.trans (Nat.mul_le_mul_left _ hstars)
    _ = _ := by rw [pow_add]; ac_rfl
  have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα : (2 - 1 / (s : ℝ)) * s = ((s - 1 + s : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hs, Nat.cast_one, sub_mul, div_mul_cancel₀ _ hsR]; ring
  have hroot : ((∑ v, D v : ℕ) : ℝ) ≤
      ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (2 - 1 / (s : ℝ)) := by
    apply le_of_pow_le_pow_left₀ (n := s) (by omega) (by positivity)
    rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast n.cast_nonneg,
      div_mul_cancel₀ _ hsR, Real.rpow_one, hα, Real.rpow_natCast]
    exact_mod_cast hmoment
  have hdeg : 2 * G.edgeFinset.card ≤ (∑ v, D v) + (s - 1) * n := calc
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ v, (D v + (s - 1)) := sum_le_sum fun v _ ↦ by dsimp [D]; omega
    _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have hdegR : 2 * (G.edgeFinset.card : ℝ) ≤ ((∑ v, D v : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) * n := by
    exact_mod_cast hdeg
  linarith only [hroot, hdegR]

/-- For fixed `s,t`, absorb the linear term of the KST bound into the power. -/
theorem kst_isBigO {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    (fun n : ℕ ↦ (extremalNumber n (biclique s t) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (2 - 1 / (s : ℝ))) := by
  let A := ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ))
  let B : ℝ := (s - 1 : ℕ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  refine Asymptotics.isBigO_iff.mpr ⟨(A + B) / 2, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)]
  have hinv : 1 / (s : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hs)).mpr (by exact_mod_cast hs)
  have hlin : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (s : ℝ)) :=
    Real.self_le_rpow_of_one_le (by exact_mod_cast hn) (by linarith)
  calc
    _ ≤ (A * (n : ℝ) ^ (2 - 1 / (s : ℝ)) + B * n) / 2 := kst_upper hs n
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hlin hB]

end TuranPartial
