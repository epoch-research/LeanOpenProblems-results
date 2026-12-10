import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! # The Kővári–Sós–Turán upper bound for complete bipartite graphs -/

open Filter Finset SimpleGraph

namespace Erdos571

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {b t : ℕ}

/-- Count the pairs `(v, s)` with `s` a `b`-element set of neighbors of `v`.
A fixed `s` can have at most `t - 1` common neighbors. -/
private theorem neighborSets_le (hf : (completeBipartiteGraph (Fin b) (Fin t)).Free G) :
    ∑ v, (G.degree v).choose b ≤ (t - 1) * (Fintype.card V).choose b := by
  classical
  let sets := powersetCard b (univ : Finset V)
  let r (v : V) (s : Finset V) := s ⊆ G.neighborFinset v
  have above (v : V) : sets.bipartiteAbove r v = powersetCard b (G.neighborFinset v) := by
    ext s
    simp [sets, r, mem_powersetCard, and_comm]
  have below (s : Finset V) (hs : s ∈ sets) : (univ.bipartiteBelow r s).card < t := by
    by_contra! h
    obtain ⟨u, hu, hcard⟩ := exists_subset_card_eq h
    apply hf
    refine completeBipartiteGraph_isContained_iff.mpr
      ⟨s, u, by simpa using (mem_powersetCard.mp hs).2, by simpa using hcard, ?_⟩
    intro x hx y hy
    have hsub : s ⊆ G.neighborFinset y := ((mem_bipartiteBelow r).mp (hu hy)).2
    exact ((G.mem_neighborFinset y x).mp (hsub hx)).symm
  calc
    _ = ∑ v, (sets.bipartiteAbove r v).card := by
      simp only [above, card_powersetCard, card_neighborFinset_eq_degree]
    _ = ∑ s ∈ sets, (univ.bipartiteBelow r s).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _s ∈ sets, (t - 1) := sum_le_sum fun s hs => Nat.le_pred_of_lt (below s hs)
    _ = _ := by simp [sets, Nat.mul_comm]

/-- The `b`-th power of the shifted degree is bounded by the falling factorial,
so the factorials in the two binomial coefficients cancel. -/
private theorem shiftedDegree_moment (hf : (completeBipartiteGraph (Fin b) (Fin t)).Free G) :
    ∑ v, (G.degree v + 1 - b) ^ b ≤ (t - 1) * (Fintype.card V) ^ b := by
  calc
    _ ≤ ∑ v, (G.degree v).descFactorial b :=
      sum_le_sum fun v _ => Nat.pow_sub_le_descFactorial _ _
    _ = b.factorial * ∑ v, (G.degree v).choose b := by
      simp only [Nat.descFactorial_eq_factorial_mul_choose, mul_sum]
    _ ≤ b.factorial * ((t - 1) * (Fintype.card V).choose b) :=
      Nat.mul_le_mul_left _ (neighborSets_le hf)
    _ = (t - 1) * (Fintype.card V).descFactorial b := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)

/-- Power mean bounds the sum of shifted degrees. Adding back at most `b` per
vertex gives an edge estimate with a constant depending only on the two parts. -/
private theorem complete_edgeBound {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hn : 1 ≤ n) (hb : 0 < b) (ht : 0 < t)
    (hf : (completeBipartiteGraph (Fin b) (Fin t)).Free G) :
    (G.edgeFinset.card : ℝ) ≤ ((b : ℝ) + t) * (n : ℝ) ^ (2 - 1 / (b : ℝ)) := by
  let d (v : Fin n) := G.degree v + 1 - b
  have hj := pow_sum_le_card_mul_sum_pow (s := univ) (f := d) (fun v _ => Nat.zero_le _) (b - 1)
  rw [Nat.sub_add_cancel hb, card_univ, Fintype.card_fin] at hj
  have hm : ∑ v, d v ^ b ≤ (t - 1) * n ^ b := by
    simpa only [d, Fintype.card_fin] using shiftedDegree_moment hf
  have ht' : t - 1 ≤ t ^ b := (Nat.sub_le t 1).trans (le_self_pow₀ ht hb.ne')
  have hp : (∑ v, d v) ^ b ≤ t ^ b * n ^ (b - 1 + b) := calc
    _ ≤ n ^ (b - 1) * ∑ v, d v ^ b := hj
    _ ≤ n ^ (b - 1) * (t ^ b * n ^ b) :=
      Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul_right _ ht'))
    _ = _ := by rw [pow_add]; ac_rfl
  let p : ℝ := 2 - 1 / (b : ℝ)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hexp : (n : ℝ) ^ (b - 1 + b) = ((n : ℝ) ^ p) ^ b := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.rpow_natCast _ (b - 1 + b)]
    congr 1
    dsimp [p]
    rw [Nat.cast_add, Nat.cast_sub hb, Nat.cast_one]
    field_simp
    ring
  have hd : (↑(∑ v, d v) : ℝ) ≤ t * (n : ℝ) ^ p := by
    apply le_of_pow_le_pow_left₀ hb.ne' (by positivity)
    rw [mul_pow, ← hexp]
    exact_mod_cast hp
  have he : G.edgeFinset.card ≤ b * n + ∑ v, d v := by
    calc
      G.edgeFinset.card ≤ 2 * G.edgeFinset.card := by omega
      _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ v, (b + d v) := sum_le_sum fun v _ => by dsimp [d]; omega
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have hn' : (n : ℝ) ≤ (n : ℝ) ^ p := Real.self_le_rpow_of_one_le (by exact_mod_cast hn) (by
    have : 1 / (b : ℝ) ≤ 1 := (div_le_one hb').mpr (by exact_mod_cast hb : (1 : ℝ) ≤ b)
    dsimp [p]
    linarith)
  calc
    _ ≤ (b : ℝ) * n + (↑(∑ v, d v) : ℝ) := by exact_mod_cast he
    _ ≤ (b : ℝ) * (n : ℝ) ^ p + t * (n : ℝ) ^ p :=
      add_le_add (mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg _)) hd
    _ = _ := by rw [add_mul]

/-- For fixed positive part sizes `b` and `t`, the extremal number of the complete
bipartite graph is `O(n^(2 - 1/b))`. -/
theorem complete_upper (b t : ℕ) (hb : 0 < b) (ht : 0 < t) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n (completeBipartiteGraph (Fin b) (Fin t)) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (((2 : ℚ) - 1 / (b : ℚ) : ℚ) : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound ((b : ℝ) + t)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hpow := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) (2 - 1 / (b : ℝ))
  simp only [Rat.cast_sub, Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    Real.norm_natCast, Real.norm_of_nonneg hpow]
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by positivity)).mpr
  intro G _ hf
  exact complete_edgeBound hn hb ht hf

end Erdos571

#print axioms Erdos571.complete_upper
