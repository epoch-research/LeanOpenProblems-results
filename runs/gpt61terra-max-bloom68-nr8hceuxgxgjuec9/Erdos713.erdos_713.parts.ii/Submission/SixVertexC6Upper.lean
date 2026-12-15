import Submission.SixVertexC6Split
import Submission.SixVertexMaxCut
import Submission.SixVertexC6Lower

/-!
# The `C₆` upper bound and rationality of its exponent

A max cut preserves at least half the edges.  Splitting that bipartite graph
into two `C₄`-free parts preserves all remaining edges, and the breadth-first
Moore bound bounds each part.  This gives an elementary, non-sharp form of the
Bondy--Simonovits `O(n^(4/3))` upper bound.  Coupled with the prime-field
construction in `SixVertexC6Lower`, it fixes any positive equivalent power at
`4/3`.  No literature extremal theorem is assumed.
-/

open SimpleGraph Filter Asymptotics

namespace Erdos713SixVertexC6

open scoped Classical in
/-- Every `C₆`-free graph has the stated explicit natural-number edge bound. -/
theorem C6_free_edge_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hfree : (cycleGraph 6).Free G) :
    G.edgeFinset.card ≤ 4 * (Fintype.card V * (Nat.nthRoot 3 (Fintype.card V) + 1)) := by
  classical
  obtain ⟨H, hHG, hbip, hhalf⟩ := Erdos713SixVertexMaxCut.exists_bipartite_subgraph_half G
  have hHfree : (cycleGraph 6).Free H := fun h => hfree (h.trans (IsContained.of_le hHG))
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  have hs := Erdos713SmallSide.bipartiteWith_compl hst
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hb := Erdos713SixVertexC6Split.bipartite_C6_free_edge_bound H s hs hHfree
  omega

open scoped Classical in
/-- The explicit upper bound applies to the extremal number. -/
theorem extremal_C6_nthRoot_le (n : ℕ) :
    extremalNumber n (cycleGraph 6) ≤ 4 * (n * (Nat.nthRoot 3 n + 1)) := by
  classical
  unfold extremalNumber
  apply Finset.sup_le
  intro G hG
  have hfree : (cycleGraph 6).Free G := by simpa using hG
  simpa only [Fintype.card_fin] using C6_free_edge_bound G hfree

/-- The natural-number cube root is bounded by the real cube root. -/
theorem nthRoot_three_le_rpow (n : ℕ) :
    (Nat.nthRoot 3 n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
  have hpow : (Nat.nthRoot 3 n : ℝ)^3 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.pow_nthRoot_le (n := 3) (a := n) (Or.inl (by decide : 3 ≠ 0)))
  have hcube : ((n : ℝ) ^ (1 / 3 : ℝ))^3 = (n : ℝ) := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  apply (pow_le_pow_iff_left₀ (by positivity)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by norm_num : 3 ≠ 0)).mp
  rw [hcube]
  exact hpow

/-- A non-sharp real-power form of the `C₆` upper bound. -/
theorem extremal_C6_le_rpow (n : ℕ) (hn : 1 ≤ n) :
    (extremalNumber n (cycleGraph 6) : ℝ) ≤ 8 * (n : ℝ) ^ (4 / 3 : ℝ) := by
  have hnat : (extremalNumber n (cycleGraph 6) : ℝ) ≤
      4 * ((n : ℝ) * ((Nat.nthRoot 3 n : ℝ) + 1)) := by
    exact_mod_cast extremal_C6_nthRoot_le n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := by linarith
  have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) hn1 (by norm_num)
  have hr : (Nat.nthRoot 3 n : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    have hroot := nthRoot_three_le_rpow n
    linarith
  have hprod : (n : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) = (n : ℝ) ^ (4 / 3 : ℝ) := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add hnp _ _).symm
      _ = _ := by norm_num
  calc
    _ ≤ 4 * ((n : ℝ) * ((Nat.nthRoot 3 n : ℝ) + 1)) := hnat
    _ = (4 * (n : ℝ)) * ((Nat.nthRoot 3 n : ℝ) + 1) := by ring
    _ ≤ (4 * (n : ℝ)) * (2 * (n : ℝ) ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 8 * (n : ℝ) ^ (4 / 3 : ℝ) := by rw [← hprod]; ring

open scoped Classical in
/-- The elementary `O(n^(4/3))` upper bound. -/
theorem extremal_C6_isBigO :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n (cycleGraph 6) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using extremal_C6_le_rpow n hn

/-- Any positive equivalent power for `C₆` has exponent at most `4/3`. -/
theorem exponent_le_four_thirds {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n (cycleGraph 6) : ℝ))
      (fun n : ℕ => c * (n : ℝ)^a)) : a ≤ 4 / 3 := by
  by_contra hnot
  have ha : (4 / 3 : ℝ) < a := lt_of_not_ge hnot
  have hlittle : Asymptotics.IsLittleO atTop (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) :=
    (Erdos713C4Upper.natCast_rpow_isLittleO_of_lt ha).const_mul_right (ne_of_gt hc)
  have hbig : Asymptotics.IsBigO atTop (fun n : ℕ => c * (n : ℝ) ^ a)
      (fun n : ℕ => (n : ℝ) ^ (4 / 3 : ℝ)) := heq.isBigO_symm.trans extremal_C6_isBigO
  have hfreq : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (4 / 3 : ℝ) ≠ 0 := by
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (Real.rpow_pos_of_pos hn' _)
  exact hlittle.not_isBigO hfreq hbig

/-- The two independently proved bounds determine any positive equivalent
power for `C₆`. -/
theorem power_exponent {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n (cycleGraph 6) : ℝ))
      (fun n : ℕ => c * (n : ℝ)^a)) : a = 4 / 3 :=
  le_antisymm (exponent_le_four_thirds hc heq) (exponent_ge_four_thirds heq)

/-- The Erdős 713 rationality conclusion for the six-cycle. -/
theorem rationality {a c : ℝ} (hc : 0 < c)
    (heq : Asymptotics.IsEquivalent atTop (fun n : ℕ => (extremalNumber n (cycleGraph 6) : ℝ))
      (fun n : ℕ => c * (n : ℝ)^a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  have ha := power_exponent hc heq
  exact ⟨4 / 3, by norm_num [ha]⟩

end Erdos713SixVertexC6
