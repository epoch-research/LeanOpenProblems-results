import FormalConjecturesUtil

/-!
A Kővári–Sós–Turán upper bound with a non-optimal constant. Count stars by their centers and by
sets of leaves, followed by the power mean inequality for the adjusted degrees.
-/

open Finset SimpleGraph Filter Asymptotics

namespace Erdos571

private theorem sum_choose_deg {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s t : ℕ} (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    ∑ v, (G.degree v).choose s ≤ (Fintype.card V).choose s * t := by
  classical
  let D := (univ : Finset V).powersetCard s
  let rel := fun (v : V) (l : Finset V) => l ⊆ G.neighborFinset v
  have ha (v : V) : D.bipartiteAbove rel v = (G.neighborFinset v).powersetCard s := by
    ext l
    simp only [Finset.mem_bipartiteAbove, D, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, rel, and_comm]
  have hb (l : Finset V) (hl : l ∈ D) : (univ.bipartiteBelow rel l).card ≤ t := by
    by_contra! h
    obtain ⟨b, hb, hb'⟩ := exists_subset_card_eq h.le
    apply hfree
    refine completeBipartiteGraph_isContained_iff.mpr ⟨l, b, ?_, ?_, ?_⟩
    · simpa using (mem_powersetCard.mp hl).2
    · simpa using hb'
    · intro x hx y hy
      exact (G.mem_neighborFinset _ _ |>.1 (((mem_bipartiteBelow rel).mp (hb hy)).2 hx)).symm
  have eqn := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := D) rel
  simp_rw [ha, card_powersetCard, card_neighborFinset_eq_degree] at eqn
  calc
    _ = _ := eqn
    _ ≤ ∑ _ ∈ D, t := sum_le_sum hb
    _ = _ := by simp [D]

private theorem truncated_degree_powers {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s t : ℕ} (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    ∑ v, (G.degree v + 1 - s) ^ s ≤ (s.factorial * t) * (Fintype.card V) ^ s := by
  classical
  calc
    _ ≤ ∑ v, s.factorial * (G.degree v).choose s := by
      apply sum_le_sum
      intro v _
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.pow_sub_le_descFactorial _ _
    _ = s.factorial * ∑ v, (G.degree v).choose s := (mul_sum _ _ _).symm
    _ ≤ s.factorial * ((Fintype.card V).choose s * t) := by gcongr; exact sum_choose_deg hfree
    _ ≤ _ := by
      rw [mul_right_comm, mul_assoc]
      gcongr
      exact Nat.choose_le_pow _ _

private theorem kst_edge_bound {n s t : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hfree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) :
    (G.edgeFinset.card : ℝ) ≤ (((s.factorial * t : ℕ) : ℝ) ^ (s : ℝ)⁻¹ + s) * (n : ℝ) ^ (2 - (s : ℝ)⁻¹) := by
  classical
  let f := fun v : Fin n => (G.degree v + 1 - s : ℕ)
  have hpow : ∑ v, f v ^ s ≤ s.factorial * t * n ^ s := by
    simpa [f] using truncated_degree_powers hfree
  have hpow' : ∑ v, (f v : ℝ) ^ (s : ℝ) ≤ (s.factorial * t : ℕ) * (n : ℝ) ^ (s : ℝ) := by
    simp_rw [Real.rpow_natCast]; exact_mod_cast hpow
  have hs' : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have sn : (s : ℝ) ≠ 0 := by linarith
  have npos : (0 : ℝ) < n := by linarith
  have hm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (f := fun v => (f v : ℝ)) univ hs'
    (fun _ _ => Nat.cast_nonneg _)
  simp only [card_univ, Fintype.card_fin] at hm
  have hp' : (∑ v, (f v : ℝ)) ^ (s : ℝ) ≤ (s.factorial * t : ℕ) * (n : ℝ) ^ ((2 - (s : ℝ)⁻¹) * s) := calc
    _ ≤ (n : ℝ) ^ ((s : ℝ) - 1) * ∑ v, (f v : ℝ) ^ (s : ℝ) := hm
    _ ≤ (n : ℝ) ^ ((s : ℝ) - 1) * ((s.factorial * t : ℕ) * (n : ℝ) ^ (s : ℝ)) := by gcongr
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_add npos]
      congr 2
      field_simp
      ring
  have hp : ∑ v, (f v : ℝ) ≤ ((s.factorial * t : ℕ) : ℝ) ^ (s : ℝ)⁻¹ * (n : ℝ) ^ (2 - (s : ℝ)⁻¹) := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by linarith : (0 : ℝ) < s)).mp
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ sn, Real.rpow_one]
    exact hp'
  have hnle : (n : ℝ) ≤ (n : ℝ) ^ (2 - (s : ℝ)⁻¹) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn'
      (show (1 : ℝ) ≤ 2 - (s : ℝ)⁻¹ from by have := inv_le_one_of_one_le₀ hs'; linarith)
  have heN : 2 * G.edgeFinset.card ≤ ∑ v, (f v + s) := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact sum_le_sum fun v _ => (by dsimp [f]; omega)
  have he : (G.edgeFinset.card : ℝ) ≤ (∑ v, (f v : ℝ)) + n * s := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at heN
    exact_mod_cast (by omega : G.edgeFinset.card ≤ (∑ v, f v) + n * s)
  calc
    _ ≤ _ := he
    _ ≤ _ + (n : ℝ) ^ (2 - (s : ℝ)⁻¹) * (s : ℝ) := add_le_add hp (by gcongr)
    _ = _ := by ring

/-- The Kővári–Sós–Turán big-O upper bound for excluding a complete bipartite graph. -/
theorem completeBipartite_upper (s t : ℕ) (hs : 1 ≤ s) :
    (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (2 - (s : ℝ)⁻¹)) := by
  classical
  rw [isBigO_iff]
  refine ⟨((s.factorial * t : ℕ) : ℝ) ^ (s : ℝ)⁻¹ + s, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) from Nat.cast_nonneg _), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg _ (by positivity)]
  intro G _ hG
  simpa using kst_edge_bound hn hs hG

end Erdos571
