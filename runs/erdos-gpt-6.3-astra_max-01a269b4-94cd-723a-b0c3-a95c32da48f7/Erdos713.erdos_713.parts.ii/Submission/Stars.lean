import Mathlib

open Finset SimpleGraph

namespace Erdos713

variable {V : Type*} [Fintype V] {s b : ℕ}

/-- The number of stars with `s` leaves, summed over the possible centers. -/
lemma count_stars_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hf : (completeBipartiteGraph (Fin s) (Fin b)).Free G) :
    ∑ v, (G.degree v).choose s ≤ (Fintype.card V).choose s * b := by
  classical
  let A := univ.powersetCard s (α := V)
  let R : V → Finset V → Prop := fun v S => S ⊆ G.neighborFinset v
  have key (v : V) : A.bipartiteAbove R v = (G.neighborFinset v).powersetCard s := by
    ext S
    simp [A, R, mem_powersetCard, and_comm]
  have hc : A.card = (Fintype.card V).choose s := by simp [A]
  calc
    _ = ∑ v, (A.bipartiteAbove R v).card := by simp_rw [key, card_powersetCard,
        card_neighborFinset_eq_degree]
    _ = ∑ S ∈ A, (univ.bipartiteBelow R S).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _S ∈ A, b := by
      apply sum_le_sum
      intro S hS
      by_contra! h
      obtain ⟨T, hT, hcard⟩ := exists_subset_card_eq h.le
      apply hf
      refine completeBipartiteGraph_isContained_iff.mpr
        ⟨S, T, by simpa using (mem_powersetCard.mp hS).2, by simpa using hcard, ?_⟩
      intro u hu v hv
      have hsub : S ⊆ G.neighborFinset v := ((mem_bipartiteBelow R).mp (hT hv)).2
      exact (G.mem_neighborFinset _ _ |>.mp (hsub hu)).symm
    _ = _ := by simp [hc]

/-- A coarse comparison from powers to falling factorials. -/
lemma pow_le_choose (d s : ℕ) :
    d ^ s ≤ (2 * s) ^ s + (2 ^ s * s.factorial) * d.choose s := by
  by_cases h : d ≤ 2 * s
  · exact (Nat.pow_le_pow_left h s).trans (Nat.le_add_right ..)
  apply le_trans _ (Nat.le_add_left ..)
  calc
    _ ≤ (2 * (d + 1 - s)) ^ s := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2 ^ s * d.descFactorial s := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (d.pow_sub_le_descFactorial s)
    _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]

/-- A bound on the star sum also bounds the number of edges. -/
lemma star_power_of_count (G : SimpleGraph V) [DecidableRel G.Adj] (hs : 0 < s)
    (hcount : ∑ v, (G.degree v).choose s ≤ (Fintype.card V).choose s * b) :
    G.edgeFinset.card ^ s ≤ ((2 * s) ^ s + 2 ^ s * s.factorial * b) *
      Fintype.card V ^ (s - 1 + s) := by
  have hn : Fintype.card V ≤ Fintype.card V ^ s := Nat.le_self_pow (by omega) _
  have hd : ∑ v, (G.degree v) ^ s ≤
      ((2 * s) ^ s + 2 ^ s * s.factorial * b) * Fintype.card V ^ s := by
    calc
      _ ≤ ∑ v, ((2 * s) ^ s + 2 ^ s * s.factorial * (G.degree v).choose s) :=
        sum_le_sum fun _ _ => pow_le_choose _ _
      _ = Fintype.card V * (2 * s) ^ s + 2 ^ s * s.factorial *
          ∑ v, (G.degree v).choose s := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, mul_sum]
      _ ≤ Fintype.card V ^ s * (2 * s) ^ s + 2 ^ s * s.factorial *
          (Fintype.card V ^ s * b) := by
            apply Nat.add_le_add (Nat.mul_le_mul_right _ hn)
            exact Nat.mul_le_mul_left _ (hcount.trans
              (Nat.mul_le_mul_right _ (Nat.choose_le_pow ..)))
      _ = _ := by ring
  have hp := pow_sum_le_card_mul_sum_pow (s := univ) (f := fun v => G.degree v)
    (fun _ _ => Nat.zero_le _) (s - 1)
  rw [Nat.sub_add_cancel hs, card_univ, G.sum_degrees_eq_twice_card_edges] at hp
  calc
    _ ≤ (2 * G.edgeFinset.card) ^ s := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := hp
    _ ≤ _ := Nat.mul_le_mul_left _ hd
    _ = _ := by rw [Nat.cast_id, pow_add]; ring

/-- A power-form Kővári–Sós–Turán bound, not optimizing constants. -/
lemma stars_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hs : 0 < s)
    (hf : (completeBipartiteGraph (Fin s) (Fin b)).Free G) :
    G.edgeFinset.card ^ s ≤ ((2 * s) ^ s + 2 ^ s * s.factorial * b) *
      Fintype.card V ^ (s - 1 + s) := by
  exact star_power_of_count G hs (count_stars_le G hf)

lemma stars_bound_ex {W : Type*} (H : SimpleGraph W) (hs : 0 < s)
    (h : H ⊑ completeBipartiteGraph (Fin s) (Fin b)) (n : ℕ) :
    (extremalNumber n H) ^ s ≤ ((2 * s) ^ s + 2 ^ s * s.factorial * b) * n ^ (s - 1 + s) := by
  apply (Nat.pow_le_pow_left h.extremalNumber_le s).trans
  let K := completeBipartiteGraph (Fin s) (Fin b)
  change (extremalNumber n K) ^ s ≤ _
  rcases Nat.eq_zero_or_pos (extremalNumber n K) with hk|hk
  · rw [hk, zero_pow hs.ne']
    exact Nat.zero_le _
  have hlt : extremalNumber n K - 1 < extremalNumber (Fintype.card (Fin n)) K := by
    rw [Fintype.card_fin]; omega
  obtain ⟨G, _, hG, hsize⟩ := (lt_extremalNumber_iff K _).mp hlt
  have hbound := stars_bound G hs hG
  rw [Fintype.card_fin] at hbound
  exact (Nat.pow_le_pow_left (show extremalNumber n K ≤ G.edgeFinset.card by omega) s).trans hbound

end Erdos713
