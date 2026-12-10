import FormalConjecturesUtil

/-! # Finite witnesses and the linear endpoint of Erdős 571 -/

open Filter SimpleGraph Finset

namespace Erdos571

/-- Transfer a finite labelled bipartite witness to the exact numbering required in the problem. -/
theorem fin_witness {α : ℚ} {V : Type*} [Fintype V] (H : SimpleGraph V)
    (hb : H.IsBipartite)
    (ht : Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (α : ℝ))) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  let G := H.map (Fintype.equivFin V).toEmbedding
  let e : H ≃g G := SimpleGraph.Iso.map (Fintype.equivFin V) H
  refine ⟨_, G, Colorable.of_hom e.symm.toHom hb, ?_⟩
  simpa only [extremalNumber_congr_right e.symm] using ht

private theorem free_star_iff_degree_lt (V : Type*) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    (completeBipartiteGraph (Fin 1) (Fin k)).Free G ↔ ∀ v, G.degree v < k := by
  classical
  change (¬_ ⊑ _) ↔ _
  rw [completeBipartiteGraph_isContained_iff]
  simp only [Fintype.card_fin]
  constructor
  · intro h v
    by_contra! hh
    obtain ⟨t, ht, hc⟩ := Finset.exists_subset_card_eq (s := G.neighborFinset v) hh
    apply h
    refine ⟨{v}, t, by simp, hc, ?_⟩
    intro a ha b hb
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at ha
    subst a
    exact G.mem_neighborFinset v b |>.mp (ht hb)
  · intro h ⟨s, t, hs, ht, hc⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
    have hsub : t ⊆ G.neighborFinset v := by
      intro b hb
      exact (G.mem_neighborFinset v b).mpr (hc (by simp) hb)
    have hh := Finset.card_le_card hsub
    rw [ht, card_neighborFinset_eq_degree] at hh
    exact (h v).not_ge hh

/-- For `n ≥ 3` the claw-free-as-a-subgraph extremal number is attained by the cycle. -/
theorem extremalNumber_claw (n : ℕ) (hn : 3 ≤ n) :
    extremalNumber n (completeBipartiteGraph (Fin 1) (Fin 3)) = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  let H := completeBipartiteGraph (Fin 1) (Fin 3)
  apply le_antisymm
  · rw [← Fintype.card_fin (k + 3), extremalNumber_le_iff]
    intro G _ hG
    have hd := (free_star_iff_degree_lt _ G 3).mp hG
    have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun v => G.degree v) (g := fun _ => 2)
      (fun v _ => Nat.le_of_lt_succ (hd v))
    rw [G.sum_degrees_eq_twice_card_edges] at hsum
    simp at hsum ⊢
    omega
  · let C := cycleGraph (k + 3)
    have hd (v : Fin (k + 3)) : C.degree v = 2 := cycleGraph_degree_three_le
    have hf : H.Free C := (free_star_iff_degree_lt _ C 3).mpr fun v => by simp [hd]
    have hcard := C.sum_degrees_eq_twice_card_edges
    simp [hd] at hcard
    have hle := card_edgeFinset_le_extremalNumber hf
    simp at hle
    dsimp [H] at hle
    omega

/-- The endpoint `α = 1` of Erdős 571. -/
theorem linear_endpoint :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
        Asymptotics.IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => (n : ℝ) ^ ((1 : ℚ) : ℝ)) := by
  apply fin_witness (H := completeBipartiteGraph (Fin 1) (Fin 3))
  · simpa using (CompleteBipartiteGraph.bicoloring (Fin 1) (Fin 3)).colorable
  · apply Filter.EventuallyEq.isTheta
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    simp [extremalNumber_claw n hn]

end Erdos571
