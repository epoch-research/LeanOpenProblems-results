import Submission.CriticalCounterexample

/-! Discrete convexity sharpens the critical interval; no upper bound on arbitrary
matching-free families is asserted here. -/
namespace Erdos1020.CriticalReduction

lemma choose_symmetric (q d : ℕ) : ∀ t, t ≤ q →
    2 * q.choose d ≤ (q-t).choose d + (q+t).choose d := by
  cases d with
  | zero => simp
  | succ d =>
    intro t
    induction t with
    | zero => intro _; simp; omega
    | succ t ih =>
      intro ht
      have hi := ih (by omega)
      have hlo := Nat.choose_succ_succ' (q-(t+1)) d
      have hhi := Nat.choose_succ_succ' (q+t) d
      have hmono := Nat.choose_le_choose d (show q-(t+1) ≤ q+t by omega)
      rw [show q-(t+1)+1 = q-t by omega] at hlo
      rw [show q+(t+1) = q+t+1 by omega, hhi]
      omega

lemma choose_midpoint (a b q d : ℕ) (h : 2*q ≤ a+b) :
    2*q.choose d ≤ a.choose d + b.choose d := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [Nat.add_comm] using this b a (by omega) (by omega)
  by_cases ha : q ≤ a
  · have h₁ := Nat.choose_le_choose d ha
    have h₂ := Nat.choose_le_choose d (ha.trans hab)
    omega
  · have hp := choose_symmetric q d (q-a) (Nat.sub_le _ _)
    have hm := Nat.choose_le_choose d (show q+(q-a) ≤ b by omega)
    rw [Nat.sub_sub_self (by omega : a ≤ q)] at hp
    omega

lemma choose_sum_interval (a s d : ℕ) :
    a.choose (d+1) + (∑ j ∈ Finset.range s, (a+j).choose d) =
      (a+s).choose (d+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc, ih]
    simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Nat.choose_succ_succ (a+s) d).symm

lemma choose_interval_midpoint (n s q d : ℕ) (hs : s ≤ n)
    (hq : 2*q+s+1 ≤ 2*n) :
    s*q.choose d ≤ n.choose (d+1) - (n-s).choose (d+1) := by
  have hsum : s*(2*q.choose d) ≤
      ∑ j ∈ Finset.range s, ((n-s+j).choose d + (n-s+(s-1-j)).choose d) := by
    calc
      s*(2*q.choose d) = ∑ _j ∈ Finset.range s, 2*q.choose d := by simp
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦
        choose_midpoint _ _ q d (by have := Finset.mem_range.mp hj; omega)
  rw [Finset.sum_add_distrib,
    Finset.sum_range_reflect (fun j ↦ (n-s+j).choose d) s] at hsum
  have heq := choose_sum_interval (n-s) s d
  rw [Nat.sub_add_cancel hs] at heq
  have hsub := Nat.sub_add_cancel (Nat.choose_le_choose (d+1) (Nat.sub_le n s))
  nlinarith

/-- The star dominates by `rk + floor((k-1)/2)`. -/
theorem A_le_B_sharp_crossover (r k : ℕ) (hr : 0 < r) (hk : 0 < k) :
    A r k ≤ B (r*k+(k-1)/2) r k := by
  have hkr : k ≤ r*k := by simpa using Nat.mul_le_mul_right k hr
  have hp : 0 < r*k := Nat.mul_pos hr hk
  have h := choose_interval_midpoint (r*k+(k-1)/2) (k-1) (r*k-1) (r-1)
    (by omega) (by omega)
  rw [Nat.sub_add_cancel hr, ← boundary_ratio r k hr hk] at h
  exact h

/-- A crossing pair exists in the sharper interval. -/
theorem exists_sharp_crossing (r k : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k) :
    ∃ N, r*k ≤ N ∧ N ≤ r*k+(k-1)/2 ∧
      B (N-1) r k ≤ A r k ∧ A r k ≤ B N r k := by
  classical
  let P := fun n ↦ r*k ≤ n ∧ A r k ≤ B n r k
  have hU : P (r*k+(k-1)/2) :=
    ⟨by omega, A_le_B_sharp_crossover r k (by omega) (by omega)⟩
  have hex : ∃ n, P n := ⟨_, hU⟩
  let N := Nat.find hex
  have hs : P N := Nat.find_spec hex
  refine ⟨N, hs.1, Nat.find_min' hex hU, ?_, hs.2⟩
  by_cases heq : N = r*k
  · rw [heq]; exact Nat.sub_le _ _
  · have hpred : r*k ≤ N-1 := by have := hs.1; omega
    have hmin : ¬ P (N-1) := Nat.find_min hex (by have := hs.1; omega)
    have hnot : ¬ A r k ≤ B (N-1) r k := fun h ↦ hmin ⟨hpred,h⟩
    omega

end Erdos1020.CriticalReduction

namespace Erdos1020.CriticalCounterexample
open CriticalReduction

/-- Any failure has an actual witness in the sharper half-width critical interval. -/
theorem exists_sharp_critical_hypergraph (R k : ℕ) (hR : 3 ≤ R) (hk : 0 < k)
    (hfail : ¬ Formula R k) :
    ∃ r n, ∃ H : Hypergraph (Fin n), 3 ≤ r ∧ r ≤ R ∧ 3 ≤ k ∧
      r*k < n ∧ n ≤ r*k+(k-1)/2 ∧ H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (¬ ∃ M ⊆ H.edgeSet, M.ncard = k ∧ M.PairwiseDisjoint id) ∧
      max (A r k) (B n r k) < H.edgeSet.ncard := by
  obtain ⟨_,_,_,_,_,hk3,_⟩ := exists_minimal_rank_critical_failure R k hR hk hfail
  obtain ⟨r,hr,hrR,hmin,hbad⟩ := exists_minimal_rank R k hR hk hfail
  have hlower := hmin (r-1) (by omega) (by omega)
  obtain ⟨N,hN,hU,hp,hc⟩ := exists_sharp_crossing r k (by omega) (by omega)
  have hnot : ¬ (sSup (admissibleEdgeCounts (N-1) r k) ≤ A r k ∧
      sSup (admissibleEdgeCounts N r k) ≤ B N r k) := by
    intro h
    exact hbad (two_critical_values r k N (by omega) (by omega) (by omega)
      hp hc hlower h.1 h.2)
  have hex : ∃ n, r*k-1 ≤ n ∧ n ≤ r*k+(k-1)/2 ∧
      max (A r k) (B n r k) < sSup (admissibleEdgeCounts n r k) := by
    by_cases hprev : sSup (admissibleEdgeCounts (N-1) r k) ≤ A r k
    · refine ⟨N, by omega, hU, ?_⟩
      rw [max_eq_right hc]
      exact lt_of_not_ge (fun h ↦ hnot ⟨hprev,h⟩)
    · refine ⟨N-1, by omega, by omega, ?_⟩
      rw [max_eq_left hp]
      exact lt_of_not_ge hprev
  obtain ⟨n,hn,hnU,hcount⟩ := hex
  have hgt : r*k < n := by
    by_contra h
    have hpos : 0 < r*k := Nat.mul_pos (by omega) hk
    have heq : n = r*k-1 ∨ n = r*k := by omega
    have he : sSup (admissibleEdgeCounts n r k) = A r k := by
      rcases heq with rfl | rfl
      · exact sSup_admissibleEdgeCounts_of_lt_mul _ r k (by omega)
      · exact sSup_admissibleEdgeCounts_at_mul r k (by omega) hk
    rw [he] at hcount
    exact (not_lt_of_ge (le_max_left _ _)) hcount
  obtain ⟨H,hv,hu,hm,hcard⟩ := sSup_mem_admissibleEdgeCounts n r k hk
  refine ⟨r,n,H,hr,hrR,hk3,hgt,hnU,hv,hu,hm,?_⟩
  rwa [hcard]

end Erdos1020.CriticalCounterexample

namespace Erdos1020.CriticalReduction

/-- For forbidden size three or four, the entire rank induction is equivalent to
one critical upper bound per rank. This does not supply those upper bounds. -/
theorem small_matching_iff_single_critical (k : ℕ) (hk : 3 ≤ k) (hk4 : k ≤ 4) :
    (∀ r, 3 ≤ r → Formula r k) ↔
    (∀ r, 3 ≤ r → sSup (admissibleEdgeCounts (r*k+1) r k) ≤ B (r*k+1) r k) := by
  have hhalf : (k-1)/2 = 1 := by omega
  constructor
  · intro h r hr
    rw [h r hr (r*k+1) (by omega)]
    apply max_le
    · simpa only [hhalf] using A_le_B_sharp_crossover r k (by omega) (by omega)
    · exact le_rfl
  · intro h R hR
    by_contra hbad
    obtain ⟨r,n,H,hr,_,_,hn,hnU,hv,hu,hm,hcount⟩ :=
      CriticalCounterexample.exists_sharp_critical_hypergraph R k hR (by omega) hbad
    rw [hhalf] at hnU
    have heq : n = r*k+1 := by omega
    subst n
    have hmem : H.edgeSet.ncard ∈ admissibleEdgeCounts (r*k+1) r k :=
      ⟨H,hv,hu,hm,rfl⟩
    have hcard := le_csSup (admissibleEdgeCounts_bddAbove (r*k+1) r k) hmem
    have hupper := h r hr
    have hmax := le_max_right (A r k) (B (r*k+1) r k)
    omega

end Erdos1020.CriticalReduction
