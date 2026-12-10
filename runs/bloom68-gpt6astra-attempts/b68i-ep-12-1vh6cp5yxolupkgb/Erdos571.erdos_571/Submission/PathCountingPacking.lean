import Submission.PathCountingLong

/-! Collision-free packing of light middle paths between two fixed apices. -/

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

/-- Greedy finite packing with a uniform conflict budget. The relation includes
self-conflicts, so the budget already accounts for the selected element. -/
theorem finite_packing {A : Type*} [DecidableEq A] (P : Finset A)
    (R : A → A → Prop) [DecidableRel R] (C : ℕ)
    (hrefl : ∀ p ∈ P, R p p) (hsymm : ∀ p q, R p q → R q p)
    (hbound : ∀ p ∈ P, (P.filter (R p)).card ≤ C) :
    ∃ S ⊆ P, P.card ≤ C * S.card ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬R p q := by
  induction P using Finset.strongInductionOn
  rename_i P ih
  by_cases hP : P.Nonempty
  · obtain ⟨p, hp⟩ := hP
    let T := P.filter (fun q => ¬R p q)
    have hsub : T ⊂ P := by
      apply ssubset_iff_subset_ne.mpr
      refine ⟨filter_subset _ _, ?_⟩
      intro he
      have hh : p ∈ T := he.symm ▸ hp
      exact (mem_filter.mp hh).2 (hrefl p hp)
    obtain ⟨S, hST, hcard, hsep⟩ := ih T hsub
      (fun q hq => hrefl q (mem_filter.mp hq).1)
      (fun q hq => (Finset.card_le_card (Finset.filter_subset_filter _ (filter_subset _ _))).trans
        (hbound q (mem_filter.mp hq).1))
    have hpS : p ∉ S := fun hh => (mem_filter.mp (hST hh)).2 (hrefl p hp)
    refine ⟨insert p S, insert_subset_iff.mpr ⟨hp, hST.trans (filter_subset _ _)⟩, ?_, ?_⟩
    · have hsplit := Finset.card_filter_add_card_filter_not (s := P) (R p)
      have hb := hbound p hp
      rw [card_insert_of_notMem hpS]
      change _ + T.card = P.card at hsplit
      nlinarith only [hsplit, hcard, hb]
    · intro a ha b hb hab hr
      rcases mem_insert.mp ha with rfl | ha
      · rcases mem_insert.mp hb with rfl | hb
        · exact hab rfl
        · exact (mem_filter.mp (hST hb)).2 hr
      · have haS : a ∈ S := ha
        rcases mem_insert.mp hb with hbp | hb
        · subst b
          exact (mem_filter.mp (hST haS)).2 (hsymm _ _ hr)
        · exact hsep a haS b hb hab hr
  · exact ⟨∅, empty_subset _, by simp [not_nonempty_iff_eq_empty.mp hP], by simp⟩

namespace OrderedPath

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

def middle (p : OrderedPath G (k + 2)) : OrderedPath G k := p.segment 1 k (by omega)

@[simp] theorem middle_first (p : OrderedPath G (k + 2)) : p.middle.first = p.second := rfl

@[simp] theorem middle_last (p : OrderedPath G (k + 2)) : p.middle.last = p.init.last := by
  apply congrArg p
  apply Fin.ext
  simp [middle, first, last, segment, Nat.add_comm]

@[simp] theorem middle_interior (p : OrderedPath G (k + 2)) (i : Fin (k - 1)) :
    p.middle.interior i = p ⟨i.val + 2, by omega⟩ := by
  apply congrArg p
  apply Fin.ext
  dsimp [middle, interior, segment]
  omega

theorem end_middle_end_injective :
    Function.Injective (fun p : OrderedPath G (k + 2) => (p.first, p.middle, p.last)) := by
  intro p q hh
  apply ext
  intro i
  by_cases hi₀ : i.val = 0
  · have he : i = 0 := Fin.ext hi₀
    simpa [first, he] using congrArg Prod.fst hh
  · by_cases hi₁ : i.val = k + 2
    · have he : i = Fin.last (k + 2) := Fin.ext hi₁
      simpa [last, he] using congrArg (fun t => t.2.2) hh
    · have he := congrArg (fun r : OrderedPath G k => r ⟨i.val - 1, by omega⟩)
        (congrArg (fun t => t.2.1) hh)
      have hv : 1 + (i.val - 1) = i.val := by omega
      simpa [middle, segment, hv] using he

end OrderedPath

/-- A general cut-position collision bound from just the two relevant fibres. -/
theorem cut_position_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {L M : ℕ} (P : Finset (OrderedPath G L))
    (u v z : V) (hends : ∀ p ∈ P, p.first = u ∧ p.last = v)
    (a : ℕ) (ha : a ≤ L)
    (hleft : ((P.image (fun p => p.segment 0 a (by omega))).filter
      (fun q => q.first = u ∧ q.last = z)).card ≤ M)
    (hright : ((P.image (fun p => p.segment a (L - a) (by omega))).filter
      (fun q => q.first = z ∧ q.last = v)).card ≤ M) :
    (P.filter (fun p => p ⟨a, by omega⟩ = z)).card ≤ M ^ 2 := by
  let X := (P.image (fun p => p.segment 0 a (by omega))).filter
    (fun q => q.first = u ∧ q.last = z)
  let Y := (P.image (fun p => p.segment a (L - a) (by omega))).filter
    (fun q => q.first = z ∧ q.last = v)
  have hb : (P.filter (fun p => p ⟨a, by omega⟩ = z)).card ≤ (X ×ˢ Y).card := by
    apply Finset.card_le_card_of_injOn (fun p =>
      (p.segment 0 a (by omega), p.segment a (L - a) (by omega)))
    · intro p hp
      rcases mem_filter.mp hp with ⟨hp, hpz⟩
      apply mem_product.mpr
      constructor
      · refine mem_filter.mpr ⟨mem_image_of_mem _ hp, ?_, ?_⟩
        · simpa [OrderedPath.segment, OrderedPath.first] using (hends p hp).1
        · simpa [OrderedPath.segment, OrderedPath.last] using hpz
      · refine mem_filter.mpr ⟨mem_image_of_mem _ hp, ?_, ?_⟩
        · simpa [OrderedPath.segment, OrderedPath.first] using hpz
        · have hh : a + (L - a) = L := Nat.add_sub_of_le ha
          simpa [OrderedPath.segment, OrderedPath.last, Fin.last, hh] using (hends p hp).2
    · exact (OrderedPath.cut_injective a ha).injOn
  calc
    _ ≤ X.card * Y.card := hb.trans_eq (card_product X Y)
    _ ≤ M * M := Nat.mul_le_mul hleft hright
    _ = M ^ 2 := by ring

/-- A fixed vertex occurs in at most `(k-1)M²` middle interiors of a fixed-apex
light family. Prefixes and suffixes both have lengths between two and `k`. -/
theorem middle_vertex_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k M : ℕ} (P : Finset (OrderedPath G (k + 2)))
    (hP : ShortSegmentBound G P k M) (u v z : V)
    (hends : ∀ p ∈ P, p.first = u ∧ p.last = v) :
    (P.filter (fun p => ∃ i, p.middle.interior i = z)).card ≤ (k - 1) * M ^ 2 := by
  have hi (i : Fin (k - 1)) :
      (P.filter (fun p => p.middle.interior i = z)).card ≤ M ^ 2 := by
    have hleft := hP 0 (i.val + 2) (by omega) (by omega) (by omega) u z
    have hright := hP (i.val + 2) (k + 2 - (i.val + 2)) (by omega) (by omega) (by omega) z v
    simpa only [OrderedPath.middle_interior] using
      cut_position_bound P u v z hends (i.val + 2) (by omega) hleft hright
  have hh := card_filter_exists_le P (univ : Finset (Fin (k - 1)))
    (fun p i => p.middle.interior i = z)
  simp only [mem_univ, true_and] at hh
  calc
    _ ≤ ∑ i : Fin (k - 1), (P.filter (fun p => p.middle.interior i = z)).card := hh
    _ ≤ ∑ _i : Fin (k - 1), M ^ 2 := Finset.sum_le_sum (fun i _ => hi i)
    _ = (k - 1) * M ^ 2 := by simp

/-- At most `M` long paths have one specified middle endpoint pair. -/
theorem middle_endpoint_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k M : ℕ} (hk : 0 < k) (P : Finset (OrderedPath G (k + 2)))
    (hP : ShortSegmentBound G P k M) (u v x y : V)
    (hends : ∀ p ∈ P, p.first = u ∧ p.last = v) :
    (P.filter (fun p => p.middle.first = x ∧ p.middle.last = y)).card ≤ M := by
  apply le_trans (Finset.card_le_card_of_injOn OrderedPath.middle ?_ ?_)
    (hP 1 k (by omega) hk le_rfl x y)
  · intro p hp
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  · intro p hp q hq hh
    apply OrderedPath.end_middle_end_injective
    exact Prod.ext ((hends p (mem_filter.mp hp).1).1.trans (hends q (mem_filter.mp hq).1).1.symm)
      (Prod.ext hh ((hends p (mem_filter.mp hp).1).2.trans (hends q (mem_filter.mp hq).1).2.symm))

/-- The exact conflict relation for packing middle paths. Endpoint-interior
collisions are removed separately by colouring; endpoint sharing is allowed. -/
def MiddleConflict {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (p q : OrderedPath G (k + 2)) : Prop :=
  (p.middle.first = q.middle.first ∧ p.middle.last = q.middle.last) ∨
    ∃ i i', p.middle.interior i = q.middle.interior i'

/-- Greedy packing loses only a constant depending on `k` and `M`. -/
theorem pack_light_middle_paths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k M : ℕ} (hk : 0 < k) (P : Finset (OrderedPath G (k + 2)))
    (hP : ShortSegmentBound G P k M) (u v : V)
    (hends : ∀ p ∈ P, p.first = u ∧ p.last = v) :
    ∃ S ⊆ P, P.card ≤ (M + (k - 1) ^ 2 * M ^ 2) * S.card ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬MiddleConflict p q := by
  classical
  apply finite_packing P MiddleConflict (M + (k - 1) ^ 2 * M ^ 2)
  · intro p _
    exact Or.inl ⟨rfl, rfl⟩
  · intro p q hpq
    rcases hpq with ⟨h₁, h₂⟩ | ⟨i, i', hh⟩
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨i', i, hh.symm⟩
  · intro p hp
    have he : (P.filter (fun q => p.middle.first = q.middle.first ∧ p.middle.last = q.middle.last)).card ≤ M := by
      simpa only [eq_comm] using middle_endpoint_bound hk P hP u v p.middle.first p.middle.last hends
    have hi : (P.filter (fun q => ∃ i i', p.middle.interior i = q.middle.interior i')).card ≤
        (k - 1) ^ 2 * M ^ 2 := by
      have hh := card_filter_exists_le P (univ : Finset (Fin (k - 1)))
        (fun q i => ∃ i', p.middle.interior i = q.middle.interior i')
      simp only [mem_univ, true_and] at hh
      calc
        _ ≤ ∑ i : Fin (k - 1), (P.filter (fun q => ∃ i', p.middle.interior i = q.middle.interior i')).card := hh
        _ ≤ ∑ _i : Fin (k - 1), (k - 1) * M ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          simpa only [eq_comm] using middle_vertex_bound P hP u v (p.middle.interior i) hends
        _ = (k - 1) ^ 2 * M ^ 2 := by simp; ring
    have hs : P.filter (MiddleConflict p) =
        (P.filter (fun q => p.middle.first = q.middle.first ∧ p.middle.last = q.middle.last)) ∪
        (P.filter (fun q => ∃ i i', p.middle.interior i = q.middle.interior i')) := by
      ext q
      simp only [mem_filter, mem_union, MiddleConflict]
      tauto
    rw [hs]
    exact (card_union_le _ _).trans (Nat.add_le_add he hi)

end Turan.PathCounting
