import Submission.RankTwo

/-!
# Conditional localization of a counterexample

If the matching formula fails, it fails at a least positive rank (for the same
`k`), at one of two adjacent crossing values, strictly above the perfect
boundary. Attainment supplies an actual hypergraph witness. These are
conditional existence statements, not counterexamples or a proof of general EMC.
-/

namespace Erdos1020.CriticalCounterexample
open CriticalReduction

/-- Least positive failing rank; ranks one and two cannot be the minimum. -/
theorem exists_minimal_rank (R k : ℕ) (hR : 3 ≤ R) (hk : 0 < k)
    (hfail : ¬ Formula R k) :
    ∃ r, 3 ≤ r ∧ r ≤ R ∧ (∀ q, 0 < q → q < r → Formula q k) ∧ ¬ Formula r k := by
  classical
  have hex : ∃ r, 0 < r ∧ ¬ Formula r k := ⟨R, by omega, hfail⟩
  let r := Nat.find hex
  have hs : 0 < r ∧ ¬ Formula r k := Nat.find_spec hex
  have hmin : ∀ q, 0 < q → q < r → Formula q k := by
    intro q hq hqr
    by_contra h
    exact Nat.find_min hex hqr ⟨hq, h⟩
  have hr : 3 ≤ r := by
    by_contra h
    have heq : r = 1 ∨ r = 2 := by omega
    rcases heq with heq | heq
    · exact hs.2 (heq ▸ CriticalReduction.formula_one k hk)
    · exact hs.2 (heq ▸ CriticalReduction.formula_rank_two k hk)
  exact ⟨r, hr, Nat.find_min' hex ⟨by omega, hfail⟩, hmin, hs.2⟩

private lemma matching_size_ge_three (r k : ℕ) (hr : 3 ≤ r) (hk : 0 < k)
    (hfail : ¬ Formula r k) : 3 ≤ k := by
  by_contra h
  have heq : k = 1 ∨ k = 2 := by omega
  rcases heq with rfl | rfl
  · apply hfail
    intro n hn
    have hchoose : (r-1).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [A, B, hchoose, sSup_admissibleEdgeCounts_one]
  · apply hfail
    intro n hn
    rw [A, B_eq_original n r 2 (by decide) (by omega)]
    exact Erdos1020.formula_two r (by omega) n hn

private lemma above_mul (r k n : ℕ) (hr : 0 < r) (hk : 0 < k)
    (hn : r*k-1 ≤ n)
    (hfail : max (A r k) (B n r k) < sSup (admissibleEdgeCounts n r k)) : r*k < n := by
  by_contra h
  have hp : 0 < r*k := Nat.mul_pos hr hk
  have heq : n = r*k-1 ∨ n = r*k := by omega
  have hs : sSup (admissibleEdgeCounts n r k) = A r k := by
    rcases heq with rfl | rfl
    · exact sSup_admissibleEdgeCounts_of_lt_mul _ r k (by omega)
    · exact sSup_admissibleEdgeCounts_at_mul r k hr hk
  rw [hs] at hfail
  exact (not_lt_of_ge (le_max_left _ _)) hfail

/-- A failure at any rank localizes to the least failing rank and one of the two
crossing endpoints. The perfect boundary excludes both `r*k-1` and `r*k`. -/
theorem exists_minimal_rank_critical_failure (R k : ℕ) (hR : 3 ≤ R) (hk : 0 < k)
    (hfail : ¬ Formula R k) :
    ∃ r N n, 3 ≤ r ∧ r ≤ R ∧ 3 ≤ k ∧
      (∀ q, 0 < q → q < r → Formula q k) ∧
      r*k ≤ N ∧ N ≤ r*k-1+(k-1) ∧
      B (N-1) r k ≤ A r k ∧ A r k ≤ B N r k ∧
      (n = N-1 ∨ n = N) ∧ r*k < n ∧ n ≤ r*k-1+(k-1) ∧
      max (A r k) (B n r k) < sSup (admissibleEdgeCounts n r k) := by
  obtain ⟨r, hr, hrR, hmin, hbad⟩ := exists_minimal_rank R k hR hk hfail
  have hk3 := matching_size_ge_three r k hr hk hbad
  have hlower : Formula (r-1) k := hmin (r-1) (by omega) (by omega)
  obtain ⟨N, hN, hU, hp, hc⟩ := exists_crossing r k (by omega) (by omega)
  have hnot : ¬ (sSup (admissibleEdgeCounts (N-1) r k) ≤ A r k ∧
      sSup (admissibleEdgeCounts N r k) ≤ B N r k) := by
    intro h
    exact hbad (two_critical_values r k N (by omega) (by omega) (by omega)
      hp hc hlower h.1 h.2)
  have hex : ∃ n, (n = N-1 ∨ n = N) ∧ r*k-1 ≤ n ∧ n ≤ r*k-1+(k-1) ∧
      max (A r k) (B n r k) < sSup (admissibleEdgeCounts n r k) := by
    by_cases hprev : sSup (admissibleEdgeCounts (N-1) r k) ≤ A r k
    · refine ⟨N, Or.inr rfl, by omega, hU, ?_⟩
      rw [max_eq_right hc]
      exact lt_of_not_ge (fun h ↦ hnot ⟨hprev,h⟩)
    · refine ⟨N-1, Or.inl rfl, by omega, by omega, ?_⟩
      rw [max_eq_left hp]
      exact lt_of_not_ge hprev
  obtain ⟨n, hnN, hn, hnU, hbadn⟩ := hex
  exact ⟨r,N,n,hr,hrR,hk3,hmin,hN,hU,hp,hc,hnN,
    above_mul r k n (by omega) hk hn hbadn,hnU,hbadn⟩

/-- Attainment turns the localized failure into a genuine finite hypergraph
witness, retaining the least-rank property and the crossing endpoint. -/
theorem exists_critical_hypergraph (R k : ℕ) (hR : 3 ≤ R) (hk : 0 < k)
    (hfail : ¬ Formula R k) :
    ∃ r N n, ∃ H : Hypergraph (Fin n), 3 ≤ r ∧ r ≤ R ∧ 3 ≤ k ∧
      (∀ q, 0 < q → q < r → Formula q k) ∧
      r*k ≤ N ∧ N ≤ r*k-1+(k-1) ∧
      B (N-1) r k ≤ A r k ∧ A r k ≤ B N r k ∧
      (n = N-1 ∨ n = N) ∧ r*k < n ∧ n ≤ r*k-1+(k-1) ∧
      H.vertexSet = Set.univ ∧ (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      max (A r k) (B n r k) < H.edgeSet.ncard := by
  obtain ⟨r,N,n,hr,hrR,hk3,hmin,hN,hU,hp,hc,hnN,hn,hnU,hbad⟩ :=
    exists_minimal_rank_critical_failure R k hR hk hfail
  obtain ⟨H,hv,hu,hm,hcard⟩ := sSup_mem_admissibleEdgeCounts n r k hk
  refine ⟨r,N,n,H,hr,hrR,hk3,hmin,hN,hU,hp,hc,hnN,hn,hnU,hv,hu,hm,?_⟩
  rwa [hcard]

/-- Original-expression version: any proposed original counterexample implies a
real counterexample in the bounded critical interval at the least failing rank.
The matching size `k` is unchanged. -/
theorem exists_critical_hypergraph_of_original_failure (R k n₀ : ℕ)
    (hR : 3 ≤ R) (hk : 0 < k) (hn₀ : R*k-1 ≤ n₀)
    (hfail : sSup (admissibleEdgeCounts n₀ R k) ≠
      max ((R*k-1).choose R) (n₀.choose R - (n₀-k+1).choose R)) :
    ∃ r n, ∃ H : Hypergraph (Fin n), 3 ≤ r ∧ r ≤ R ∧ 3 ≤ k ∧
      (∀ q, 0 < q → q < r → Formula q k) ∧
      r*k < n ∧ n ≤ r*k-1+(k-1) ∧
      H.vertexSet = Set.univ ∧ (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      max ((r*k-1).choose r) (n.choose r - (n-k+1).choose r) < H.edgeSet.ncard := by
  have hbad : ¬ Formula R k := fun h ↦ hfail (h.original (by omega) hk n₀ hn₀)
  obtain ⟨r,N,n,H,hr,hrR,hk3,hmin,_,_,_,_,_,hn,hnU,hv,hu,hm,hcount⟩ :=
    exists_critical_hypergraph R k hR hk hbad
  refine ⟨r,n,H,hr,hrR,hk3,hmin,hn,hnU,hv,hu,hm,?_⟩
  have hkn : k ≤ n := by nlinarith
  simpa only [A, B_eq_original n r k hk hkn] using hcount

end Erdos1020.CriticalCounterexample
