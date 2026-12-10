import Mathlib

/-! # The linear endpoint, finite relabelling, and isolated-vertex padding -/

open Filter Asymptotics SimpleGraph Finset

namespace Erdos571Audit

/-- Exactly the conclusion for one rational exponent in the spec. -/
def Realized (α : ℚ) : Prop :=
  ∃ q : ℕ, ∃ H : SimpleGraph (Fin q), H.IsBipartite ∧
    (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α : ℝ))


/-- Relabeling a finite vertex type by Fin does not affect the assertion. -/
theorem realized_of_fintype {V : Type*} [Fintype V] {H : SimpleGraph V} {α : ℚ}
    (hb : H.IsBipartite)
    (hθ : (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (α : ℝ))) :
    Realized α := by
  let e := H.overFinIso rfl
  refine ⟨Fintype.card V, H.overFin rfl, Colorable.of_hom e.symm.toHom hb, ?_⟩
  simpa only [← extremalNumber_congr_right e] using hθ

/-- In the non-induced sense, containing a k-leaf star just requires k neighbors of one vertex. -/
theorem contains_star_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    completeBipartiteGraph (Fin 1) (Fin k) ⊑ G ↔ ∃ v, k ≤ G.degree v := by
  classical
  rw [completeBipartiteGraph_isContained_iff]
  simp only [Fintype.card_fin]
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
    refine ⟨v, ?_⟩
    rw [← ht, ← card_neighborFinset_eq_degree]
    exact card_le_card fun w hw ↦ (G.mem_neighborFinset v w).mpr (hst (by simp) hw)
  · rintro ⟨v, hv⟩
    obtain ⟨t, hsub, ht⟩ := Finset.exists_subset_card_eq (s := G.neighborFinset v) hv
    refine ⟨{v}, t, by simp, ht, ?_⟩
    intro x hx w hw
    obtain rfl : x = v := by simpa using hx
    exact (G.mem_neighborFinset _ _).mp (hsub hw)

abbrev claw := completeBipartiteGraph (Fin 1) (Fin 3)

/-- The cycle on n vertices attains the handshake bound for claw-free graphs. -/
theorem extremalNumber_claw (n : ℕ) (hn : 3 ≤ n) : extremalNumber n claw = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  apply le_antisymm
  · have h : extremalNumber (Fintype.card (Fin (k + 3))) claw ≤ k + 3 := by
      apply (extremalNumber_le_iff claw _).mpr
      intro B inst hfree
      have hd (v) : B.degree v ≤ 2 := by
        by_contra! h
        exact hfree ((contains_star_iff B 3).mpr ⟨v, h⟩)
      have hsum : ∑ v, B.degree v ≤ ∑ _v : Fin (k + 3), 2 := sum_le_sum fun v _ ↦ hd v
      rw [B.sum_degrees_eq_twice_card_edges] at hsum
      simp at hsum
      omega
    simpa using h
  · have hf : claw.Free (cycleGraph (k + 3)) := by
      intro hc
      obtain ⟨v, hv⟩ := (contains_star_iff _ 3).mp hc
      simp only [cycleGraph_degree_three_le] at hv
      omega
    have hcard := (cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
    simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      at hcard
    have he := card_edgeFinset_le_extremalNumber hf
    rw [Fintype.card_fin] at he
    omega

theorem realized_one : Realized 1 := by
  apply realized_of_fintype (H := claw)
  · simpa using (CompleteBipartiteGraph.bicoloring (Fin 1) (Fin 3)).colorable
  · apply Filter.EventuallyEq.isTheta
    filter_upwards [eventually_ge_atTop 3] with n hn
    simp [extremalNumber_claw n hn]

/-- Padding the host with isolated vertices cannot create a forbidden graph without isolated vertices. -/
theorem free_map_of_no_isolates {U V W : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (e : V ↪ W) (hn : ∀ v, ∃ w, H.Adj v w) (hf : H.Free G) : H.Free (G.map e) := by
  rintro ⟨f⟩
  have hmem (v : U) : ∃ x, e x = f v := by
    obtain ⟨w, hvw⟩ := hn v
    obtain ⟨x, y, _, hx, _⟩ := (map_adj e G _ _).mp (f.toHom.map_adj hvw)
    exact ⟨x, hx⟩
  choose g hg using hmem
  apply hf
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro u v huv
    apply (map_adj_apply (f := e)).mp
    rw [hg, hg]
    exact f.toHom.map_adj huv
  · intro u v hu
    apply f.injective
    change f u = f v
    change g u = g v at hu
    rw [← hg, ← hg, hu]

theorem edges_le_extremalNumber_of_card_le {U V : Type*} [Fintype V]
    {H : SimpleGraph U} {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (hc : Fintype.card V ≤ n) (hn : ∀ v, ∃ w, H.Adj v w) (hf : H.Free G) :
    G.edgeFinset.card ≤ extremalNumber n H := by
  classical
  obtain ⟨e⟩ : Nonempty (V ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
  have h := card_edgeFinset_le_extremalNumber (free_map_of_no_isolates e hn hf)
  simpa only [Fintype.card_fin, card_edgeFinset_map] using h

end Erdos571Audit
