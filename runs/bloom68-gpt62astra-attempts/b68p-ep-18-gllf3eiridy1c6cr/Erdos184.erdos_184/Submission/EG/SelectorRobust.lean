import Submission.EG.SelectorHall

/-!
# Smooth degree selectors in a robust graph

For a failed cut `S,Y`, the column-slot budget already shows `b * #Y < #S / 3`
(before rounding). Truncate `S` to `T` of size at most half the order and at
least a third of `#S`. Robustness at `T`, forbidding `Y \\ T`, pays the cut
in uncapped incidences. No expansion of the selected graph is asserted.
-/

namespace EG.Selector
open Finset

/-- Robustness implies the two-sided cut bound for any uniform quota `3*k ≤ s`.
The order bound excludes the singleton where robustness has no nonempty test. -/
theorem robust_cutBound {V : Vs} {E : Ed} {b s k : ℕ} (hr : Robust V E b s)
    (hv : 2 ≤ V.card) (hk : 3*k ≤ s) : CutBound V V (nbr E V) (fun _ => k) (3*b*k) := by
  intro S hS Y hY
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  by_cases hpaid : S.card*k ≤ Y.card*(3*b*k)
  · omega
  have hsmall : 3*(b*Y.card) < S.card := Nat.lt_of_mul_lt_mul_right (a := k) (b := 3*(b*Y.card)) (c := S.card) (by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using lt_of_not_ge hpaid)
  obtain ⟨T,hTS,hT⟩ := exists_subset_card_eq (min_le_left S.card (V.card / 2))
  have hSV := card_le_card hS
  have hthird : S.card ≤ 3*T.card := by omega
  have hhalf : 2*T.card ≤ V.card := by omega
  have hpos : 0 < T.card := by omega
  have hz : Y \ T ⊆ V \ T := fun z hz =>
    mem_sdiff.mpr ⟨hY (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
  have hforbid : b*(Y \ T).card < T.card :=
    (Nat.mul_le_mul_left b (card_le_card sdiff_subset)).trans_lt (by omega)
  have hcross := hr T (hTS.trans hS) hpos hhalf (Y \ T) hz hforbid
  have hout : (cross E T (V \ (T ∪ (Y \ T)))).card ≤
      ∑ x ∈ S, ((nbr E V x ∩ V) \ Y).card := by
    rw [← card_incidences]
    apply card_le_card_of_surjOn (fun p : ℕ × ℕ => s(p.1,p.2))
    intro e he
    obtain ⟨hE,x,hx,y,hy,rfl⟩ := mem_filter.mp he
    obtain ⟨hyV,hn⟩ := mem_sdiff.mp hy
    refine ⟨(x,y), mem_incidences.mpr ⟨hTS hx, mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨mem_filter.mpr ⟨hyV,hE⟩,hyV⟩, ?_⟩⟩, rfl⟩
    intro hyY
    by_cases hyT : y ∈ T
    · exact hn (mem_union_left _ hyT)
    · exact hn (mem_union_right _ (mem_sdiff.mpr ⟨hyY,hyT⟩))
  calc
    S.card*k ≤ (3*T.card)*k := Nat.mul_le_mul_right k hthird
    _ = (3*k)*T.card := by ac_rfl
    _ ≤ s*T.card := Nat.mul_le_mul_right _ hk
    _ ≤ _ := hcross.trans (hout.trans (Nat.le_add_right ..))

/-- Directed neighbor lists with general quota and explicit incoming cap. -/
theorem exists_robust_selection {V : Vs} {E : Ed} {b s k : ℕ} (hr : Robust V E b s)
    (hv : 2 ≤ V.card) (hk : 3*k ≤ s) :
    ∃ L, IsSelection V V (nbr E V) (fun _ => k) (3*b*k) L :=
  exists_of_cutBound (robust_cutBound hr hv hk)

theorem IsSelection.edge_mem {U H V : Vs} {E : Ed} {L : ℕ → Vs} {q : ℕ → ℕ} {d x y : ℕ}
    (h : IsSelection U H (nbr E V) q d L) (hy : y ∈ L x) : s(x,y) ∈ E :=
  (mem_filter.mp (mem_inter.mp (h.allowed x hy)).1).2

/-- The degree lists in the audit, with no width threshold needed. For `s ≥ 8`
they are nonempty at every vertex. -/
theorem exists_robust_selector {V : Vs} {E : Ed} {b s : ℕ} (hOn : On V E)
    (hr : Robust V E b s) (hv : 2 ≤ V.card) :
    ∃ L : ℕ → Vs, (∀ x ∉ V, L x = ∅) ∧ (∀ x ∈ V, (L x).card = s/8) ∧
      (∀ x y, y ∈ L x → x ∈ V ∧ y ∈ V ∧ x ≠ y ∧ s(x,y) ∈ E) ∧
      ∀ y, incoming V L y ≤ 3*b*(s/8) := by
  obtain ⟨L,h⟩ := exists_robust_selection (k := s/8) hr hv (by omega)
  refine ⟨L, h.empty_off, h.card_eq, ?_, h.incoming_le⟩
  intro x y hy
  have he := h.edge_mem hy
  obtain ⟨hx,hyV,hne⟩ := hOn x y he
  exact ⟨hx,hyV,hne,he⟩

/-- Forget orientation, merging reciprocal choices rather than counting them twice. -/
def selectedEdges (U : Vs) (L : ℕ → Vs) : Ed :=
  (incidences U L).image fun p => s(p.1,p.2)

@[simp] theorem mk_mem_selectedEdges {U : Vs} {L : ℕ → Vs} {x y : ℕ} :
    s(x,y) ∈ selectedEdges U L ↔ x ∈ U ∧ y ∈ L x ∨ y ∈ U ∧ x ∈ L y := by
  rw [selectedEdges, mem_image]
  constructor
  · rintro ⟨⟨a,c⟩,hp,he⟩
    obtain ⟨ha,hc⟩ := mem_incidences.mp hp
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨ha,hc⟩
    · exact .inr ⟨ha,hc⟩
  · rintro (⟨hx,hy⟩ | ⟨hy,hx⟩)
    · exact ⟨(x,y),mem_incidences.mpr ⟨hx,hy⟩,rfl⟩
    · exact ⟨(y,x),mem_incidences.mpr ⟨hy,hx⟩,Sym2.eq_swap⟩

theorem card_selectedEdges_le (U : Vs) (L : ℕ → Vs) :
    (selectedEdges U L).card ≤ ∑ x ∈ U, (L x).card :=
  card_image_le.trans_eq (card_incidences U L)

theorem IsSelection.selectedEdges_subset {U H V : Vs} {E : Ed} {L : ℕ → Vs} {q : ℕ → ℕ} {d : ℕ}
    (h : IsSelection U H (nbr E V) q d L) : selectedEdges U L ⊆ E := by
  intro e he
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp he
  exact h.edge_mem (mem_incidences.mp hp).2

theorem nbr_selectedEdges_subset (U V : Vs) (L : ℕ → Vs) (x : ℕ) :
    nbr (selectedEdges U L) V x ⊆ L x ∪ (U.filter fun y => x ∈ L y) := by
  intro y hy
  rcases mk_mem_selectedEdges.mp (mem_filter.mp hy).2 with ⟨_,hm⟩ | ⟨hm,hn⟩
  · exact mem_union_left _ hm
  · exact mem_union_right _ (mem_filter.mpr ⟨hm,hn⟩)

/-- The undirected version: all degrees in this spanning subgraph lie between
`k` and `(1+3*b)*k`. Take `k = s/8` (audit) or `k = s/4` (route-and-peel). -/
theorem exists_robust_degree_subgraph {V : Vs} {E : Ed} {b s k : ℕ} (hOn : On V E)
    (hr : Robust V E b s) (hv : 2 ≤ V.card) (hk : 3*k ≤ s) :
    ∃ F ⊆ E, On V F ∧ ∀ x ∈ V, k ≤ (nbr F V x).card ∧ (nbr F V x).card ≤ (1+3*b)*k := by
  obtain ⟨L,h⟩ := exists_robust_selection hr hv hk
  refine ⟨selectedEdges V L,h.selectedEdges_subset,fun x y he => hOn x y (h.selectedEdges_subset he),?_⟩
  intro x hx
  constructor
  · rw [← h.card_eq x hx]
    exact card_le_card fun y hy => mem_filter.mpr ⟨(mem_inter.mp (h.allowed x hy)).2,
      mk_mem_selectedEdges.mpr (.inl ⟨hx,hy⟩)⟩
  · calc
      _ ≤ _ := card_le_card (nbr_selectedEdges_subset V V L x)
      _ ≤ (L x).card + incoming V L x := card_union_le ..
      _ ≤ k + 3*b*k := Nat.add_le_add (h.card_eq x hx).le (h.incoming_le x)
      _ = _ := by ring

end EG.Selector
