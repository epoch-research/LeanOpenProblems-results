import Submission.ESBase

/-! Decomposition of a capped extension vector into constant-height layers. Each layer
reserves the weight of one more choice than its number of real labels. -/

namespace ES

/-- A weight concentrated at `S` contributes to exactly the coordinates in `S`. -/
private theorem singleLayerCoord {V : Type} [Fintype V] [DecidableEq V]
    (S : Finset V) (a : ℚ) (x : V) :
    (∑ T : Finset V, if x ∈ T then (if T = S then a else 0) else 0) =
      if x ∈ S then a else 0 := by
  rw [Finset.sum_eq_single S]
  · simp
  · intro T _ hT
    simp [hT]
  · simp

/-- Peel layers of constant height from the positive support, charging one
extra copy of each layer's height to the reserve. -/
theorem capDecomp {V : Type} [Fintype V] [DecidableEq V] (m : ℚ) (p : V → ℚ)
    (hp : Cap m p) : ∃ u : Finset V → ℚ, (∀ S, 0 ≤ u S) ∧
      (∀ x, p x = ∑ S : Finset V, if x ∈ S then u S else 0) ∧
      m = ∑ S : Finset V, u S * ((S.card : ℚ) + 1) := by
  induction hS : (Finset.univ.filter fun x => 0 < p x) using Finset.strongInduction
      generalizing m p with | H S ih
  have memS (x : V) : x ∈ S ↔ 0 < p x := by simp [← hS]
  have pzero {x : V} (hx : x ∉ S) : p x = 0 :=
    le_antisymm (le_of_not_gt (fun h => hx ((memS x).2 h))) (hp.1 x)
  by_cases hne : S.Nonempty
  · obtain ⟨k, hk, hmin⟩ := S.exists_min_image p hne
    let q (x : V) := p x - (if x ∈ S then p k else 0)
    let m' := m - p k * ((S.card : ℚ) + 1)
    have qzero {x : V} (hx : x ∉ S) : q x = 0 := by simp [q, hx, pzero hx]
    have hsum : (∑ x, q x) = (∑ x, p x) - (S.card : ℚ) * p k := by
      simp [q, Finset.sum_sub_distrib, nsmul_eq_mul]
    -- The new reserve is the old reserve minus `p k`.
    have hmass : (∑ x, q x) ≤ m' := by
      rw [hsum]
      dsimp only [m']
      linarith only [hp.2.2 k]
    have hq : Cap m' q := by
      refine ⟨?_, hmass, ?_⟩
      · intro x
        by_cases hx : x ∈ S
        · simpa only [q, if_pos hx, sub_nonneg] using hmin x hx
        · exact (qzero hx).ge
      · intro x
        by_cases hx : x ∈ S
        · rw [hsum]
          simp only [q, if_pos hx, m']
          linarith only [hp.2.2 x]
        · simpa only [qzero hx, add_zero] using hmass
    have hlt : (Finset.univ.filter fun x => 0 < q x) ⊂ S := by
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨k, hk, by simp [q, hk]⟩
      intro x hx
      by_contra hn
      exact (ne_of_gt (Finset.mem_filter.mp hx).2) (qzero hn)
    obtain ⟨v, hv, hvx, hcost⟩ := ih _ hlt m' q hq rfl
    refine ⟨fun T => v T + (if T = S then p k else 0), ?_, ?_, ?_⟩
    · intro T
      exact add_nonneg (hv T) (ite_nonneg (hp.1 k) le_rfl)
    · intro x
      simp only [ite_add_zero, Finset.sum_add_distrib, singleLayerCoord, ← hvx x]
      exact (sub_add_cancel (p x) _).symm
    · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, ← hcost]
      exact (sub_add_cancel m _).symm
  · have hpzero (x : V) : p x = 0 := pzero (fun hx => hne ⟨x, hx⟩)
    have hm : 0 ≤ m := by simpa [hpzero] using hp.2.1
    refine ⟨fun T => if T = ∅ then m else 0, fun _ => ite_nonneg hm le_rfl, ?_, ?_⟩
    · intro x
      simp [singleLayerCoord, hpzero]
    · simp [ite_mul]

end ES
