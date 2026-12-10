import Submission.EG.SelectorRobust

/-!
# Reserving spokes into palettes

A list degree lower bound and a reverse degree upper bound imply the capped Hall
test by double counting. When reserving a second family, delete the *undirected*
edges of the first reservation, not just the ordered incidences it selected.
-/

namespace EG.Selector
open Finset

/-- If the lists have at least `k` entries in `H`, the reverse list degrees are
at most `D > 0`, and `m*D ≤ k*r` with `r ≤ D`, then quota `m` fits in cap `r`. -/
theorem cappedHall_of_degrees {U H : Vs} {P : ℕ → Vs} {k D m r : ℕ}
    (hrow : ∀ x ∈ U, k ≤ (P x ∩ H).card) (hcol : ∀ y ∈ H, incoming U P y ≤ D)
    (hD : 0 < D) (hr : r ≤ D) (hscale : m*D ≤ k*r) :
    CappedHall U H P (fun _ => m) r := by
  intro S hS
  have htotal : S.card*k ≤ ∑ y ∈ H, incoming S P y := calc
    _ = ∑ _x ∈ S, k := by simp
    _ ≤ ∑ x ∈ S, (P x ∩ H).card := sum_le_sum fun x hx => hrow x (hS hx)
    _ = _ := (sum_incoming ..).symm
  have hmin (y : ℕ) (hy : y ∈ H) : incoming S P y * r ≤ min r (incoming S P y) * D := by
    have hyD := (incoming_mono hS (fun _ _ => Subset.rfl) y).trans (hcol y hy)
    by_cases h : r ≤ incoming S P y
    · rw [min_eq_left h, Nat.mul_comm r D]; exact Nat.mul_le_mul_right r hyD
    · rw [min_eq_right (le_of_not_ge h)]; exact Nat.mul_le_mul_left _ hr
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  apply Nat.le_of_mul_le_mul_right (c := D) _ hD
  calc
    S.card*m*D ≤ S.card*k*r := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left S.card hscale
    _ ≤ (∑ y ∈ H, incoming S P y)*r := Nat.mul_le_mul_right r htotal
    _ ≤ _ := by rw [sum_mul, sum_mul]; exact sum_le_sum hmin

/-- The two assignments use different *unordered* edges, even where a `B`–`C`
edge could be proposed in opposite directions by the two passes. -/
structure ReservedSpokes (V B C : Vs) (P : ℕ → Vs) (m r : ℕ) (LB LC : ℕ → Vs) : Prop where
  first : IsSelection (V \ B) B P (fun _ => m) r LB
  second : IsSelection (V \ C) C P (fun _ => m) r LC
  edge_disjoint : Disjoint (selectedEdges (V \ B) LB) (selectedEdges (V \ C) LC)
  card_le : (selectedEdges (V \ B) LB ∪ selectedEdges (V \ C) LC).card ≤ 2*m*V.card

/-- A vertex was either a sender in the first pass or eligible as an arrival,
not both. Hence at most `max m r` undirected edges at it have been taken. -/
theorem IsSelection.spoke_degree_le {V B : Vs} {L P : ℕ → Vs} {m r : ℕ}
    (h : IsSelection (V \ B) B P (fun _ => m) r L) (A : Vs) (x : ℕ) :
    (nbr (selectedEdges (V \ B) L) A x).card ≤ max m r := by
  by_cases hx : x ∈ V \ B
  · have hsub : nbr (selectedEdges (V \ B) L) A x ⊆ L x := by
      intro y hy
      rcases mk_mem_selectedEdges.mp (mem_filter.mp hy).2 with ⟨_,hm⟩ | ⟨_,hm⟩
      · exact hm
      · exact ((mem_sdiff.mp hx).2 (mem_inter.mp (h.allowed y hm)).2).elim
    exact (card_le_card hsub).trans ((h.card_eq x hx).le.trans (le_max_left ..))
  · have hsub : nbr (selectedEdges (V \ B) L) A x ⊆ (V \ B).filter fun y => x ∈ L y := by
      intro y hy
      rcases mk_mem_selectedEdges.mp (mem_filter.mp hy).2 with ⟨ha,_⟩ | ⟨ha,hm⟩
      · exact (hx ha).elim
      · exact mem_filter.mpr ⟨ha,hm⟩
    exact (card_le_card hsub).trans ((h.incoming_le x).trans (le_max_right ..))

theorem IsSelection.card_spokes_le {V B : Vs} {P L : ℕ → Vs} {m r : ℕ}
    (h : IsSelection (V \ B) B P (fun _ => m) r L) :
    (selectedEdges (V \ B) L).card ≤ V.card*m := calc
  _ ≤ ∑ x ∈ V \ B, (L x).card := card_selectedEdges_le ..
  _ = (V \ B).card*m := sum_const_nat h.card_eq
  _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

/-- The first palette needs `k` choices per sender. The second needs `k + max m r`
before the first reservation. Both use the same right degree bound on the input.
No disjointness assumption on `B,C` is needed for the edge-disjoint reservations. -/
theorem exists_reserved_spokes {V B C : Vs} {P : ℕ → Vs} {k D m r : ℕ}
    (hB : ∀ x ∈ V \ B, k ≤ (P x ∩ B).card)
    (hC : ∀ x ∈ V \ C, k + max m r ≤ (P x ∩ C).card)
    (hcol : ∀ y ∈ B ∪ C, incoming V P y ≤ D)
    (hD : 0 < D) (hr : r ≤ D) (hscale : m*D ≤ k*r) :
    ∃ LB LC, ReservedSpokes V B C P m r LB LC := by
  have cap (A : Vs) (Q : ℕ → Vs) (hQ : ∀ x, Q x ⊆ P x) (y : ℕ) (hy : y ∈ B ∪ C) :
      incoming (V \ A) Q y ≤ D :=
    (incoming_mono sdiff_subset (fun x _ => hQ x) y).trans (hcol y hy)
  obtain ⟨LB,h1⟩ := exists_of_cappedHall (cappedHall_of_degrees hB
    (fun y hy => cap B P (fun _ => Subset.rfl) y (mem_union_left _ hy)) hD hr hscale)
  let F := selectedEdges (V \ B) LB
  let Q (x : ℕ) := P x \ nbr F C x
  have hsub (x : ℕ) : Q x ⊆ P x := sdiff_subset
  have hrow (x : ℕ) (hx : x ∈ V \ C) : k ≤ (Q x ∩ C).card := by
    have heq : Q x ∩ C = (P x ∩ C) \ nbr F C x := by ext y; simp [Q, and_right_comm]
    rw [heq]
    have hcut := card_le_card_sdiff_add_card (s := P x ∩ C) (t := nbr F C x)
    have hdeg : (nbr F C x).card ≤ max m r := h1.spoke_degree_le C x
    have := hC x hx
    omega
  obtain ⟨LC,h2⟩ := exists_of_cappedHall (cappedHall_of_degrees hrow
    (fun y hy => cap C Q hsub y (mem_union_right _ hy)) hD hr hscale)
  refine ⟨LB,LC,h1,h2.mono_lists hsub,?_,?_⟩
  · refine disjoint_left.mpr fun e heB heC => ?_
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp heC
    obtain ⟨hyQ,hyC⟩ := mem_inter.mp (h2.allowed x (mem_incidences.mp hp).2)
    exact (mem_sdiff.mp hyQ).2 (mem_filter.mpr ⟨hyC,heB⟩)
  · calc
      _ ≤ _ := card_union_le ..
      _ ≤ V.card*m + V.card*m := Nat.add_le_add h1.card_spokes_le h2.card_spokes_le
      _ = _ := by ring

/-- Concrete two-spoke specialization for a selector of width `t` and cap
`3*b*t`. It suffices to retain `t/5` choices in each palette and `t ≥ 1024*b`;
the arrival cap is `48*b` and the two spoke sets together have at most `4*#V` edges. -/
theorem exists_two_spokes {V B C : Vs} {P : ℕ → Vs} {b t : ℕ} (hb : 0 < b)
    (ht : 1024*b ≤ t) (hB : ∀ x ∈ V \ B, t/5 ≤ (P x ∩ B).card)
    (hC : ∀ x ∈ V \ C, t/5 ≤ (P x ∩ C).card)
    (hcol : ∀ y ∈ B ∪ C, incoming V P y ≤ 3*b*t) :
    ∃ LB LC, ReservedSpokes V B C P 2 (48*b) LB LC := by
  apply exists_reserved_spokes (k := t/8+1) (D := 3*b*t)
  · intro x hx; exact le_trans (by omega : t/8+1 ≤ t/5) (hB x hx)
  · intro x hx; exact le_trans (by omega : t/8+1 + max 2 (48*b) ≤ t/5) (hC x hx)
  · exact hcol
  · have : 0 < t := by omega
    positivity
  · calc
      48*b = 3*b*16 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  · calc
      2*(3*b*t) = t*(6*b) := by ring
      _ ≤ (8*(t/8+1))*(6*b) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

/-- With disjoint palettes, a spoke family into `B` meets neither induced router
as an edge set. Apply this also with the two palettes interchanged. -/
theorem IsSelection.disjoint_inside_palettes {V B C : Vs} {E : Ed} {P L : ℕ → Vs}
    {q : ℕ → ℕ} {d : ℕ} (h : IsSelection (V \ B) B P q d L) (hBC : Disjoint B C) :
    Disjoint (selectedEdges (V \ B) L) (inside E B ∪ inside E C) := by
  refine disjoint_left.mpr fun e he hin => ?_
  rcases mem_union.mp hin with heB | heC
  · obtain ⟨_,x,hx,y,hy,rfl⟩ := mem_filter.mp heB
    rcases mk_mem_selectedEdges.mp he with ⟨hs,_⟩ | ⟨hs,_⟩
    · exact (mem_sdiff.mp hs).2 hx
    · exact (mem_sdiff.mp hs).2 hy
  · obtain ⟨_,x,hx,y,hy,rfl⟩ := mem_filter.mp heC
    rcases mk_mem_selectedEdges.mp he with ⟨_,ha⟩ | ⟨_,ha⟩
    · exact disjoint_left.mp hBC (mem_inter.mp (h.allowed x ha)).2 hy
    · exact disjoint_left.mp hBC (mem_inter.mp (h.allowed y ha)).2 hx

end EG.Selector
