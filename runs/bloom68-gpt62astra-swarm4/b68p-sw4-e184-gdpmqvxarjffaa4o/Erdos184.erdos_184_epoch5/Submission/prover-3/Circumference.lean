import FormalConjecturesUtil

/-! A long-cycle estimate, and a dyadic bound on the number of cycles. -/

open SimpleGraph
namespace Erdos184.Core

variable {V : Type*} [Fintype V]

def BoundedCycles (G : SimpleGraph V) (k : ℕ) := ∀ u (p : G.Walk u u), p.IsCycle → p.length ≤ k

open scoped Classical in
theorem low_degree [Nonempty V] {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (h : BoundedCycles G k) : ∃ u, G.degree u ≤ k := by
  classical
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  use u
  have hs : G.neighborFinset u ⊆ (Finset.range k).image p.getVert := by
    intro w hw
    have hu : G.Adj u w := (G.mem_neighborFinset u w).mp hw
    have hm : w ∈ p.support := by
      by_contra hm
      have := hmax w v (p.cons hu.symm) (hp.cons hm)
      simp at this
    let q := p.takeUntil w hm
    have hi : q.length < k := by
      by_contra! hi
      let r := Walk.cons hu.symm q
      have hr : 3 ≤ r.length := by simp [r]; omega
      have hc : r.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
        ⟨by simpa [r] using hp.takeUntil hm, hr⟩
      have := h w r hc
      simp only [r, Walk.length_cons] at this
      omega
    exact Finset.mem_image.mpr ⟨q.length, Finset.mem_range.mpr hi, p.getVert_length_takeUntil hm⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

open scoped Classical in
theorem card_edges_of_bounded_aux (n k : ℕ) (hk : 2 ≤ k) : ∀ {V : Type*} [Fintype V]
    (G : SimpleGraph V), Fintype.card V = n → BoundedCycles G k → G.edgeFinset.card ≤ k * n := by
  classical
  induction n with
  | zero =>
    intro V _ G hn _
    simpa [hn] using G.card_edgeFinset_le_card_choose_two
  | succ n ih =>
    intro V _ G hn h
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := low_degree hk h
    let s := ({v}ᶜ : Set V)
    have hs : Fintype.card s = n := by
      dsimp only [s]
      rw [Fintype.card_compl_set, Set.card_singleton, hn]
      omega
    have hb : BoundedCycles (G.induce s) k := by
      intro w p hp
      let i : G.induce s →g G := ⟨Subtype.val, fun h ↦ h⟩
      simpa using h (i w) (p.map i) (hp.map (f := i) Subtype.coe_injective)
    have hn' := ih (G.induce s) hs hb
    dsimp only [s] at hn'
    have he := G.card_edgeFinset_induce_compl_singleton v
    rw [G.card_edgeFinset_deleteIncidenceSet v] at he
    have hn'' : G.edgeFinset.card - G.degree v ≤ k * n := by
      rw [← he]
      convert! hn' using 1
    rw [Nat.mul_succ]
    omega

open scoped Classical in
theorem card_edges_of_bounded {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (h : BoundedCycles G k) :
    G.edgeFinset.card ≤ k * Fintype.card V := card_edges_of_bounded_aux _ k hk G rfl h

open scoped Classical in
theorem exists_long_cycle (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (hm : k * Fintype.card V < G.edgeFinset.card) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ k < p.length := by
  by_contra! hf
  exact (Nat.not_lt_of_ge (card_edges_of_bounded hk hf)) hm

end Erdos184.Core
