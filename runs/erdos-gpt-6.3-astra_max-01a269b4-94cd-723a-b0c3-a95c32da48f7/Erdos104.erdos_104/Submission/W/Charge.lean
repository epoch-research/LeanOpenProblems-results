import Submission.W.Tree

/-! Charging assignments to the loss of excess mass along a tree of partitions. -/
noncomputable section
namespace Erdos104.W
open Erdos104 D A M

namespace ChargeAux
open Finset
open scoped Classical

/-- The potential of a cell of mass `P` is `max (P - r) 0`. Only heavy children
contribute to the next potential. A positive charge `z` is covered by the loss. -/
lemma potential_drop {γ : Type} (C : Finset γ) (m : γ → ℝ) {r P z : ℝ}
    (hr : 0 < r) (hm : ∀ U ∈ C, 0 ≤ m U) (ht : ∑ U ∈ C, m U ≤ P)
    (h : 0 < z → z ≤ r ∧ 2*r ≤ P ∧ ∀ U ∈ C, z ≤ P - m U) :
    z + ∑ U ∈ C, max (m U - r) 0 ≤ max (P - r) 0 := by
  let H := C.filter fun U => r < m U
  have he : ∑ U ∈ C, max (m U - r) 0 = ∑ U ∈ H, (m U - r) := by
    unfold H
    rw [sum_filter]
    refine sum_congr rfl fun U _ => ?_
    split
    · next hu => exact max_eq_left (sub_nonneg.mpr hu.le)
    · next hu => exact max_eq_right (sub_nonpos.mpr (not_lt.mp hu))
  rw [he]
  rcases H.eq_empty_or_nonempty with h0 | hH
  · rw [h0, sum_empty, add_zero]
    rcases le_or_gt z 0 with hz | hz
    · exact hz.trans (le_max_right _ _)
    · exact le_trans (by linarith only [(h hz).1, (h hz).2.1]) (le_max_left _ _)
  have hs : H ⊆ C := filter_subset _ _
  have hp : ∑ U ∈ H, m U ≤ P :=
    (sum_le_sum_of_subset_of_nonneg hs (fun U hU _ => hm U hU)).trans ht
  refine le_trans ?_ (le_max_left _ _)
  rcases eq_or_lt_of_le (show 1 ≤ H.card from card_pos.mpr hH) with h1 | h2
  · obtain ⟨U,hU⟩ := card_eq_one.mp h1.symm
    have hUC : U ∈ C := hs (by rw [hU]; exact mem_singleton_self _)
    rw [hU, sum_singleton] at hp ⊢
    rcases le_or_gt z 0 with hz | hz
    · linarith only [hz, hp]
    · linarith only [(h hz).2.2 U hUC]
  · rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hz : z ≤ r := (le_or_gt z 0).elim (fun e => e.trans hr.le) (fun e => (h e).1)
    have hc : (2 : ℝ) ≤ H.card := by exact_mod_cast (show 2 ≤ H.card from h2)
    linarith only [hp, hz, mul_le_mul_of_nonneg_right hc hr.le]

variable {J : ℕ} {α β : Type}

/-- Distinct cells at one level count disjoint fibers of the location map. -/
lemma sum_cells (T : Tree J) (i : ℕ) (C : Finset (Set Pt)) {S : Set Pt}
    (hC : ∀ U ∈ C, ∃ x ∈ S, T.atPt i x = U) (a : Finset α) (p : α → Pt) :
    ∑ U ∈ C, mass a p U = ((a.filter fun e => T.atPt i (p e) ∈ C).card : ℝ) := by
  rw [← sum_card_fiberwise_eq_card_filter a C (fun e => T.atPt i (p e)), Nat.cast_sum]
  refine sum_congr rfl fun U hU => ?_
  obtain ⟨x, -, rfl⟩ := hC U hU
  apply congrArg (fun s : Finset α => (s.card : ℝ))
  ext e
  rw [mem_cut, mem_filter]
  refine and_congr_right fun _ => ⟨T.part i x (p e), fun he => ?_⟩
  rw [← he]
  exact T.mem _ _

/-- Pass from a level of cells to a containing region `S`, retaining only cells
that meet the population `a` still to be charged. No branching bound is needed. -/
lemma through_level (T : Tree J) (i : ℕ) (S : Set Pt)
    (a : Finset α) (p : α → Pt) (b : Finset β) (q : β → Pt)
    {w r z : ℝ} (hw : 0 < w) (hr : 0 < r)
    (hs : ∀ x ∈ S, T.atPt i x ⊆ S)
    (h : 0 < z → z ≤ r ∧ 2*r ≤ mass b q S ∧
      ∀ x ∈ S, z ≤ mass b q S - mass b q (T.atPt i x))
    (ih : ∀ x, w * mass a p (T.atPt i x) ≤ max (mass b q (T.atPt i x) - r) 0) :
    z + w * mass a p S ≤ max (mass b q S - r) 0 := by
  let C := (cut a p S).image fun e => T.atPt i (p e)
  have hC : ∀ U ∈ C, ∃ x ∈ S, T.atPt i x = U := by
    intro U hU
    obtain ⟨e, he, rfl⟩ := mem_image.mp hU
    exact ⟨p e, (mem_cut.mp he).2, rfl⟩
  have hb : ∑ U ∈ C, mass b q U ≤ mass b q S := by
    rw [sum_cells T i C hC]
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro e he
    obtain ⟨he, hu⟩ := mem_filter.mp he
    obtain ⟨x, hx, heq⟩ := hC _ hu
    refine mem_cut.mpr ⟨he, hs x hx ?_⟩
    rw [heq]
    exact T.mem _ _
  have ha : mass a p S ≤ ∑ U ∈ C, mass a p U := by
    rw [sum_cells T i C hC]
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro e he
    exact mem_filter.mpr ⟨(mem_cut.mp he).1, mem_image_of_mem _ he⟩
  have hw' : w * mass a p S ≤ ∑ U ∈ C, max (mass b q U - r) 0 := by
    refine (mul_le_mul_of_nonneg_left ha hw.le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun U hU => ?_
    obtain ⟨x, -, rfl⟩ := hC U hU
    exact ih x
  refine (add_le_add_right hw' z).trans
    (potential_drop C (mass b q) hr (fun _ _ => Nat.cast_nonneg _) hb ?_)
  intro hz
  obtain ⟨h₁, h₂, h₃⟩ := h hz
  refine ⟨h₁, h₂, fun U hU => ?_⟩
  obtain ⟨x, hx, rfl⟩ := hC U hU
  exact h₃ x hx

/-- Split the outstanding labels in the cell into those paid now and those
passed to the next level. -/
lemma split_level (T : Tree J) (a : Finset α) (p : α → Pt) (f : α → ℕ) (i : ℕ) (x : Pt) :
    mass (a.filter fun e => i ≤ f e) p (T.atPt i x) =
      (assigned T a p f i x).card + mass (a.filter fun e => i+1 ≤ f e) p (T.atPt i x) := by
  let d := cut (a.filter fun e => i ≤ f e) p (T.atPt i x)
  have heq : d.filter (fun e => f e = i) = assigned T a p f i x := by
    ext e
    simp only [d, assigned, mem_filter, mem_cut]
    grind
  have hne : d.filter (fun e => ¬ f e = i) = cut (a.filter fun e => i+1 ≤ f e) p (T.atPt i x) := by
    ext e
    simp only [d, mem_filter, mem_cut]
    grind
  have hd := card_filter_add_card_filter_not (s := d) (fun e => f e = i)
  rw [heq, hne] at hd
  unfold mass
  rw [← Nat.cast_add, hd]

end ChargeAux

open ChargeAux Finset in
theorem charge {α β : Type} {J : ℕ} (T : Tree J)
    (a : Finset α) (p : α → Pt) (f : α → ℕ) (b : Finset β) (q : β → Pt)
    {w r : ℝ} (hw : 0 < w) (hr : 0 < r)
    (h : ∀ i x, (assigned T a p f i x).Nonempty →
      w*(assigned T a p f i x).card ≤ r ∧ 2*r ≤ mass b q (T.atPt i x) ∧
      ∀ y ∈ T.atPt i x, w*(assigned T a p f i x).card ≤
        mass b q (T.atPt i x) - mass b q (T.atPt (i+1) y)) :
    w*a.card ≤ b.card := by
  let P : ℕ → Prop := fun i => ∀ x, w * mass (a.filter fun e => i ≤ f e) p (T.atPt i x) ≤
    max (mass b q (T.atPt i x) - r) 0
  have hzero : P 0 := by
    refine Nat.decreasingInduction' (P := P) ?_ (Nat.zero_le (a.sup f + 1)) ?_
    · intro i _ _ ih x
      rw [split_level, mul_add]
      refine through_level T (i+1) (T.atPt i x) _ p b q hw hr ?_ ?_ ih
      · intro y hy
        rw [← T.part i x y hy]
        exact T.sub i y
      · intro hz
        apply h i x
        by_contra he
        rw [not_nonempty_iff_eq_empty.mp he] at hz
        simp at hz
    · intro x
      have he : a.filter (fun e => a.sup f + 1 ≤ f e) = ∅ :=
        filter_eq_empty_iff.mpr fun _ he => not_lt.mpr (le_sup (f := f) he)
      rw [he]
      simp [mass, cut]
  -- Treat the whole plane as an uncharged parent of the level-zero cells.
  have htop := through_level T 0 Set.univ a p b q (z := 0) hw hr
    (fun _ _ => Set.subset_univ _) (by simp) (by simpa [P] using hzero)
  simpa [mass, cut] using htop.trans (max_le (sub_le_self _ hr.le) (Nat.cast_nonneg _))

end Erdos104.W
