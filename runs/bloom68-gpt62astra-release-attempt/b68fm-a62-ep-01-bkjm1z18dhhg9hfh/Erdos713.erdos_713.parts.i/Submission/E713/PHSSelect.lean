import Submission.E713.PrismUpperDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A maximal subgraph with a degree cap and an edge budget. Unless the budget
is exhausted, its saturated vertices cover every edge that was not kept. -/

noncomputable section
open Finset SimpleGraph
open scoped Classical
namespace Erdos713Partial.Prism.PHS

variable {V : Type} [Fintype V]

private lemma added_degree (H : SimpleGraph V) (x y : V) :
    (H ⊔ edge x y).degree x ≤ H.degree x + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_sup]
  refine (card_union_le ..).trans (Nat.add_le_add_left ?_ _)
  rw [← card_singleton y]
  apply card_le_card
  intro w hw
  rcases (edge_adj ..).mp ((mem_neighborFinset _ _ _).mp hw) with ⟨h | h, hne⟩
  · exact mem_singleton.mpr h.2
  · exact (hne h.2.symm).elim

private lemma added_fits {H : SimpleGraph V} {D : ℕ} {x y : V}
    (hH : Dmax H ≤ D) (hx : H.degree x < D) (hy : H.degree y < D) :
    Dmax (H ⊔ edge x y) ≤ D := by
  apply Finset.sup_le
  intro v hv
  by_cases vx : v = x
  · subst v; convert! (added_degree H x y).trans hx
  by_cases vy : v = y
  · subst v; rw [edge_comm x y]; convert! (added_degree H y x).trans hy
  apply le_trans _ ((Finset.le_sup (f := fun u ↦ H.degree u) hv).trans hH)
  apply card_le_card
  intro w hw
  simp only [mem_neighborFinset] at hw
  rcases hw with h | h
  · exact (mem_neighborFinset _ _ _).mpr h
  · rcases ((edge_adj ..).mp h).1 with h | h
    · exact (vx h.1).elim
    · exact (vy h.1).elim

/-- Either attain `T`, or certify that all missed edges meet a set of at most
`2*T/D` vertices, without a coloring or an assumption on the original degrees. -/
theorem select (G : SimpleGraph V) (T D : ℕ) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeFinset.card ≤ T ∧ Dmax H ≤ D ∧
      (H.edgeFinset.card = T ∨ ∃ U : Finset V, U.card * D ≤ 2*T ∧
        ∀ ⦃x y⦄, G.Adj x y → ¬H.Adj x y → x ∈ U ∨ y ∈ U) := by
  let P (H : SimpleGraph V) := H ≤ G ∧ H.edgeFinset.card ≤ T ∧ Dmax H ≤ D
  have hb : P ⊥ := by
    refine ⟨bot_le, ?_, Finset.sup_le fun v _ ↦ ?_⟩
    · convert! (show (⊥ : SimpleGraph V).edgeFinset.card ≤ T by simp)
    · simp [degree]
  obtain ⟨H, hH, hmax⟩ := (univ.filter P).exists_max_image
    (fun H ↦ H.edgeFinset.card) ⟨⊥, mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  obtain ⟨hHG, hT, hD⟩ := (mem_filter.mp hH).2
  refine ⟨H, hHG, hT, hD, ?_⟩
  rcases hT.eq_or_lt with he | he
  · exact Or.inl he
  let U := univ.filter (fun v ↦ D ≤ H.degree v)
  refine Or.inr ⟨U, ?_, ?_⟩
  · calc
      U.card * D = ∑ _v ∈ U, D := by simp
      _ ≤ ∑ v ∈ U, H.degree v := sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
      _ ≤ ∑ v, H.degree v := sum_le_sum_of_subset (subset_univ U)
      _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
      _ ≤ _ := Nat.mul_le_mul_left 2 hT
  · intro x y hxy hmiss
    by_contra! h
    have hx : H.degree x < D := by simpa [U] using h.1
    have hy : H.degree y < D := by simpa [U] using h.2
    have heq : (fun A : SimpleGraph V ↦ A.edgeFinset.card) (H ⊔ edge x y) =
        H.edgeFinset.card + 1 := by convert! H.card_edgeFinset_sup_edge hmiss hxy.ne
    have hP : P (H ⊔ edge x y) := ⟨sup_le hHG ((edge_le_iff G).mpr (.inr hxy)),
      heq.trans_le he, added_fits hD hx hy⟩
    exact Nat.not_succ_le_self _ (heq.symm.trans_le (hmax _ (mem_filter.mpr ⟨mem_univ _, hP⟩)))

end Erdos713Partial.Prism.PHS
