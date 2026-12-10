import FormalConjecturesUtil

/-! # The exponent-one case of Erdős problem 571 -/

open Filter SimpleGraph Finset
namespace Erdos571

/-- A star is forbidden exactly when every degree is smaller than its number of leaves. -/
theorem free_star_iff_degree_lt {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (s : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin s)).Free G ↔ ∀ v, G.degree v < s := by
  classical
  change (¬ _ ⊑ G) ↔ _
  rw [completeBipartiteGraph_isContained_iff]
  constructor
  · intro h v
    by_contra! ha
    obtain ⟨t, ht, hs⟩ := Finset.exists_subset_card_eq (s := G.neighborFinset v) ha
    apply h
    refine ⟨{v}, t, by simp, by simpa using hs, ?_⟩
    intro x hx y hy
    obtain rfl : x = v := by simpa using hx
    exact (G.mem_neighborFinset _ _).mp (ht hy)
  · rintro h ⟨l, r, hl, hr, hc⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by simpa using hl)
    have hle : r ⊆ G.neighborFinset v := fun y hy =>
      (G.mem_neighborFinset _ _).mpr (hc (by simp) hy)
    have hle' := Finset.card_le_card hle
    rw [hr, Fintype.card_fin, card_neighborFinset_eq_degree] at hle'
    exact (Nat.not_lt_of_ge hle') (h v)

theorem extremalNumber_claw (k : ℕ) :
    extremalNumber (k + 3) (completeBipartiteGraph (Fin 1) (Fin 3)) = k + 3 := by
  classical
  apply le_antisymm
  · rw [← Fintype.card_fin (k+3), extremalNumber_le_iff]
    intro G _ hG
    have h := (free_star_iff_degree_lt G 3).mp hG
    have : ∑ v, G.degree v ≤ ∑ _v : Fin (k + 3), 2 :=
      sum_le_sum fun v _ => Nat.le_of_lt_succ (h v)
    rw [G.sum_degrees_eq_twice_card_edges] at this
    simp at this ⊢
    omega
  · let C := cycleGraph (k+3)
    have h : (completeBipartiteGraph (Fin 1) (Fin 3)).Free C :=
      (free_star_iff_degree_lt C 3).mpr fun v => by simp [C, cycleGraph_degree_three_le]
    have hc := C.sum_degrees_eq_twice_card_edges
    simp [C, cycleGraph_degree_three_le] at hc
    have hc' : C.edgeFinset.card = k+3 := by dsimp [C]; omega
    simpa [hc'] using card_edgeFinset_le_extremalNumber h

/-- The linear endpoint of the rational exponents problem. -/
theorem erdos_571_at_one :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ ((1 : ℚ) : ℝ)) := by
  let K := completeBipartiteGraph (Fin 1) (Fin 3)
  let e : Fin 1 ⊕ Fin 3 ≃ Fin 4 := finSumFinEquiv
  let I := Iso.map e K
  refine ⟨4, K.map e, ?_, EventuallyEq.isTheta ?_⟩
  · apply Colorable.of_hom I.symm.toHom
    simpa only [Fintype.card_bool] using (CompleteBipartiteGraph.bicoloring (Fin 1) (Fin 3)).colorable
  · filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [← extremalNumber_congr_right I, K, extremalNumber_claw]

end Erdos571
