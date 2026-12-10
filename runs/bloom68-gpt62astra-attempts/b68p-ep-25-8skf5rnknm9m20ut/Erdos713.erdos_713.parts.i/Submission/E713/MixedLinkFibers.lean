import Submission.E713.MixedLinkDefs

/-! # Pair choices and whole extension fibers

All physical conflict estimates refer to the **original**, unpeeled fibers. -/
namespace E713.MixedLink
open Finset
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : Data X Y} {K L b : ℕ}

def hits (s : Finset (Pair X)) (Z : Finset X) := s.filter fun A ↦ ¬ Disjoint (feet A) Z

theorem hit_iff {A : Pair X} {s : Finset (Pair X)} {Z : Finset X} :
    A ∈ hits s Z ↔ A ∈ s ∧ (A.1 ∈ Z ∨ A.2 ∈ Z) := by
  simp [hits, feet]; tauto

/-- Up to two orientations of a pair through a prescribed physical label. -/
theorem hits_bound {s : Finset (Pair X)} {Q : Finset X} (hs : s ⊆ Q ×ˢ Q) (Z : Finset X) :
    (hits s Z).card ≤ 2 * Z.card * Q.card := by
  calc
    _ ≤ ((Z ×ˢ Q) ∪ (Q ×ˢ Z)).card := card_le_card (by
      intro A hA
      obtain ⟨hs', h1|h2⟩ := hit_iff.mp hA
      · exact mem_union_left _ (mem_product.mpr ⟨h1,(mem_product.mp (hs hs')).2⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨(mem_product.mp (hs hs')).1,h2⟩))
    _ ≤ _ := (card_union_le _ _).trans (by rw [card_product,card_product]; ring_nf; rfl)

/-- Splitting the full pool, not the surviving sublink. -/
theorem off_bound {s : Finset (Pair X)} {Q : Finset X} (hs : s ⊆ Q ×ˢ Q) (Z : Finset X) :
    s.card ≤ (off s Z).card + 2 * Z.card * Q.card := by
  have h : (off s Z).card + (hits s Z).card = s.card := card_filter_add_card_filter_not _
  rw [← h]; exact Nat.add_le_add_left (hits_bound hs Z) _

theorem F_subset (d : Data X Y) (h : Y) : d.F h ⊆ d.row h ×ˢ d.row h := by
  intro A hA
  simpa [Data.row] using (mem_N d).mp (((mem_F d).mp hA).2)

theorem FF_subset (d : Data X Y) (h y : Y) : d.FF h y ⊆ d.common h y ×ˢ d.common h y := by
  intro A hA
  obtain ⟨hh,hy⟩ := mem_inter.mp hA
  have ⟨h1,h2⟩ := mem_product.mp (F_subset d h hh)
  have ⟨h3,h4⟩ := mem_product.mp (F_subset d y hy)
  exact mem_product.mpr ⟨mem_inter.mpr ⟨h1,h3⟩,mem_inter.mpr ⟨h2,h4⟩⟩

theorem turn_subset (d : Data X Y) (h y : Y) : d.turn h y ⊆ d.common h y ×ˢ d.common h y := by
  unfold Data.turn; split <;> simp_all [FF_subset]

theorem turn_cap (bd : Bounds d K L b) (h y : Y) : (d.turn h y).card ≤ L^2 := by
  unfold Data.turn; split
  · rename_i hc
    exact (card_le_card (FF_subset d h y)).trans (by
      rw [card_product, ← sq]; exact Nat.pow_le_pow_left (bd.cap _ _ hc.2.1) _)
  · simp_all

theorem off_turn (d : Data X Y) (t y : Y) (Z : Finset X) (hz : Z.card ≤ 6) :
    (d.turn t y).card ≤ 2 * (off (d.turn t y) Z).card := by
  have hd := off_bound (turn_subset d t y) Z
  have hzc : 2 * Z.card * (d.common t y).card ≤ 12 * (d.common t y).card := by gcongr; omega
  unfold Data.turn at hd ⊢; split at hd <;> rename_i hcond
  · simp only [if_pos hcond]; omega
  · simp [if_neg hcond]

theorem off_hub (bd : Bounds d K L b) {h : Y} (hh : h ∈ d.H) (Z : Finset X) (hz : Z.card ≤ 6) :
    b ≤ 2 * (off (d.F h) Z).card := by
  have := off_bound (F_subset d h) Z
  have hzc : 2 * Z.card * (d.row h).card ≤ 12 * (d.row h).card := by gcongr; omega
  have := bd.rich _ hh
  have := (bd.pointLayer _ hh).1
  omega

theorem feet_le (A : Pair X) : (feet A).card ≤ 2 := card_le_two

theorem feet2_le (A B : Pair X) : (feet A ∪ feet B).card ≤ 4 :=
  (card_union_le _ _).trans (Nat.add_le_add (feet_le A) (feet_le B))

theorem feet3_le (A B C : Pair X) : (feet A ∪ feet B ∪ feet C).card ≤ 6 :=
  (card_union_le _ _).trans (Nat.add_le_add (feet2_le A B) (feet_le C))

theorem off_one {A B : Pair X} {s : Finset (Pair X)} : B ∈ off s (feet A) ↔ B ∈ s ∧ Sep B A := by
  simp [off,Sep]
theorem off_two {A B C : Pair X} {s : Finset (Pair X)} :
    C ∈ off s (feet A ∪ feet B) ↔ C ∈ s ∧ Sep C A ∧ Sep C B := by
  simp [off,Sep,disjoint_union_right]
theorem off_three {A B C D : Pair X} {s : Finset (Pair X)} :
    D ∈ off s (feet A ∪ feet B ∪ feet C) ↔ D ∈ s ∧ Sep D A ∧ Sep D B ∧ Sep D C := by
  simp [off,Sep,disjoint_union_right]

/-- At fixed sites's source, middle label and new spoke, there are no additional
restrictions on the new pair beyond avoiding the six old physical labels. -/
theorem cell_eq_off {p : Site X Y} {y t B} (e : Ext d p y t B) :
    d.cell p y t = off (d.turn t y) (feet p.a ∪ feet p.u ∪ feet p.v) := by
  ext C; rw [mem_cell,off_three]
  exact ⟨fun f ↦ ⟨f.turnB,f.ba,f.bu,f.bv⟩,
    fun ⟨ht,ha,hu,hv⟩ ↦ ⟨e.good,e.turnA,ht,e.vF,e.ne,ha,hu,hv⟩⟩

theorem cell_subset (d : Data X Y) (p : Site X Y) (y t : Y) : d.cell p y t ⊆ d.turn t y :=
  fun _ h ↦ ((mem_cell d).mp h).turnB

/-- Even *all* the physical blockers at a site consume at most one quarter of
its original degree, fiber by fiber. (`58*4 < 1000-12`.) -/
theorem physical_charge (d : Data X Y) (p : Site X Y) (y t : Y) {Z : Finset X} (hz : Z.card ≤ 29) :
    4 * (hits (d.cell p y t) Z).card ≤ (d.cell p y t).card := by
  by_cases he : (d.cell p y t).Nonempty
  · obtain ⟨B,hB⟩ := he
    have e := (mem_cell _).mp hB
    have hf := ((mem_turn _).mp e.turnB).1
    have ht : d.turn t y = d.FF t y := if_pos hf
    have hkeep := off_bound (turn_subset d t y) (feet p.a ∪ feet p.u ∪ feet p.v)
    rw [← cell_eq_off e,ht] at hkeep
    have hh := hits_bound ((cell_subset d p y t).trans (turn_subset d t y)) Z
    have h1 : 2 * (feet p.a ∪ feet p.u ∪ feet p.v).card * (d.common t y).card ≤
        12 * (d.common t y).card := by
      have := feet3_le p.a p.u p.v; gcongr; omega
    have h2 : 2 * Z.card * (d.common t y).card ≤ 58 * (d.common t y).card := by gcongr; omega
    obtain ⟨_,_,hhf⟩ := hf
    omega
  · rw [not_nonempty_iff_eq_empty.mp he]; simp [hits]

/-- A supported finite sum with a uniform summand bound. -/
theorem sum_supported {α : Type*} [Fintype α] {f : α → ℕ} (s : Finset α) (c : ℕ)
    (hs : ∀ x, f x ≠ 0 → x ∈ s) (hc : ∀ x ∈ s, f x ≤ c) :
    ∑ x, f x ≤ s.card * c :=
  (sum_le_sum_of_ne_zero (fun x _ hx ↦ hs x hx)).trans (sum_le_card_nsmul s f c hc)

private theorem point_fiber (d : Data X Y) (A V : Pair X) (z : Y) (f : Y → ℕ) (c : ℕ)
    (hcap : ∀ t, f t ≤ c)
    (hs : ∀ t, f t ≠ 0 → z ∈ d.N A ∧ t ∈ d.N V ∧ d.I.Adj z t) :
    ∑ t, f t ≤ d.R A V * c := by
  by_cases h : z ∈ d.N A
  · exact (sum_supported ((d.N V).filter (d.I.Adj z)) c
      (fun t ht ↦ mem_filter.mpr (hs t ht).2) (fun t _ ↦ hcap t)).trans
      (Nat.mul_le_mul_right _ (le_sup (f := fun p ↦ ((d.N V).filter (d.I.Adj p)).card) h))
  · have hz t : f t = 0 := by by_contra hn; exact h (hs t hn).1
    simp [hz]

theorem middle_charge (bd : Bounds d K L b) (p : Site X Y) (y : Y) :
    ∑ t, (d.cell p y t).card ≤ d.R p.a p.v * L^2 := by
  apply point_fiber
  · intro t; exact (card_le_card (cell_subset _ _ _ _)).trans (turn_cap bd _ _)
  · intro t ht
    obtain ⟨B,hB⟩ := card_pos.mp (Nat.pos_of_ne_zero ht)
    have e := (mem_cell _).mp hB
    exact ⟨e.incidences.1,e.incidences.2.2.2,(((mem_turn _).mp e.turnB).1.2.1).symm⟩

theorem spoke_charge (bd : Bounds d K L b) (p : Site X Y) (t : Y) :
    ∑ y, (d.cell p y t).card ≤ d.R p.v p.a * L^2 := by
  apply point_fiber
  · intro y; exact (card_le_card (cell_subset _ _ _ _)).trans (turn_cap bd _ _)
  · intro y hy
    obtain ⟨B,hB⟩ := card_pos.mp (Nat.pos_of_ne_zero hy)
    have e := (mem_cell _).mp hB
    exact ⟨e.incidences.2.2.2,e.incidences.1,((mem_turn _).mp e.turnB).1.2.1⟩

end
end E713.MixedLink
