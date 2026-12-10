import Mathlib

/-!
# Simultaneous control of interval counts on participating lines

A signed interval beginning at a retained mark on any of its lines contains at most a fixed
multiple of its count of original marks in pair-crossing flags. The flag positions need not be
injective: multiple lines may concur. All estimates are for finite sets without limits.
-/

namespace Erdos101.IntervalControl

open Finset

variable {α β γ : Type*} [LinearOrder γ]

/-- Count labels whose scalar position belongs to the closed interval `[l,r]`. -/
def count (s : Finset α) (pos : α → γ) (l r : γ) : ℕ :=
  (s.filter fun x => l ≤ pos x ∧ pos x ≤ r).card

lemma count_mono {s t : Finset α} (hst : s ⊆ t) (pos : α → γ) (l r : γ) :
    count s pos l r ≤ count t pos l r :=
  Finset.card_le_card (fun _ hx => Finset.mem_filter.mpr ⟨hst (Finset.mem_filter.mp hx).1,
    (Finset.mem_filter.mp hx).2⟩)

private theorem forward (s : Finset α) (v : Finset β) (a : α → γ) (b : β → γ) (C : ℕ)
    (bad : ∀ x ∈ s, ∃ u, a x ≤ u ∧ C * count s a (a x) u ≤ count v b (a x) u) :
    C * s.card ≤ v.card := by
  classical
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨x, hx, hm⟩ := s.exists_min_image a hn
    obtain ⟨u, hxu, hu⟩ := bad x hx
    let s' := s.filter (fun i => u < a i)
    let v' := v.filter (fun j => u < b j)
    have hs' : s' ⊂ s := Finset.filter_ssubset.mpr ⟨x, hx, not_lt.mpr hxu⟩
    have htail : C * s'.card ≤ v'.card := by
      apply ih s' hs'
      intro y hy
      obtain ⟨hys, hyu⟩ := Finset.mem_filter.mp hy
      obtain ⟨t, ht, hyt⟩ := bad y hys
      refine ⟨t, ht, ?_⟩
      apply (Nat.mul_le_mul_left _ (count_mono hs'.subset _ _ _)).trans
      apply hyt.trans
      apply Finset.card_le_card
      intro i hi
      obtain ⟨hiv, hli, hri⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hiv, hyu.trans_le hli⟩, hli, hri⟩
    have hhead : C * (s.filter fun i => a i ≤ u).card ≤ (v.filter fun j => b j ≤ u).card := by
      have hh : (s.filter fun i => a i ≤ u).card ≤ count s a (a x) u :=
        Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
          hm i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
      apply (Nat.mul_le_mul_left C hh).trans (hu.trans _)
      exact Finset.card_le_card (fun _ hj => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,
        (Finset.mem_filter.mp hj).2.2⟩)
    have hs := Finset.card_filter_add_card_filter_not (s := s) (fun i => a i ≤ u)
    have hv := Finset.card_filter_add_card_filter_not (s := v) (fun j => b j ≤ u)
    simp only [not_le] at hs hv
    dsimp [s', v'] at htail
    rw [← hs, ← hv, Nat.mul_add]
    exact Nat.add_le_add hhead htail

lemma count_dual (s : Finset α) (a : α → γ) (l r : γ) :
    count s (OrderDual.toDual ∘ a) (OrderDual.toDual l) (OrderDual.toDual r) = count s a r l := by
  classical
  unfold count
  congr 1
  ext i
  simp only [mem_filter, Function.comp_apply, OrderDual.toDual_le_toDual]
  tauto

/-- At all but `2 |V| / C` marks, *every* closed signed interval with that mark as one end
has crossing flag count at most `C` times its mark count. -/
def Regular (E : Finset α) (V : Finset β) (a : α → γ) (b : β → γ) (C : ℕ) (x : α) : Prop :=
  (∀ u, a x ≤ u → count V b (a x) u ≤ C * count E a (a x) u) ∧
  (∀ u, u ≤ a x → count V b u (a x) ≤ C * count E a u (a x))

noncomputable def failures (E : Finset α) (V : Finset β) (a : α → γ) (b : β → γ)
    (C : ℕ) : Finset α := by classical exact E.filter fun x => ¬ Regular E V a b C x

/-- One-dimensional weak type bound; multiplicities are represented by labels. -/
theorem failures_card (E : Finset α) (V : Finset β) (a : α → γ) (b : β → γ) (C : ℕ) :
    C * (failures E V a b C).card ≤ 2 * V.card := by
  classical
  let s := E.filter fun x => ∃ u, a x ≤ u ∧ C * count E a (a x) u < count V b (a x) u
  let t := E.filter fun x => ∃ u, u ≤ a x ∧ C * count E a u (a x) < count V b u (a x)
  have hs : C * s.card ≤ V.card := by
    apply forward s V a b
    intro x hx
    obtain ⟨u, hu, h⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨u, hu, (Nat.mul_le_mul_left C (count_mono (Finset.filter_subset _ E) _ _ _)).trans h.le⟩
  have ht : C * t.card ≤ V.card := by
    apply forward t V (OrderDual.toDual ∘ a) (OrderDual.toDual ∘ b)
    intro x hx
    obtain ⟨u, hu, h⟩ := (Finset.mem_filter.mp hx).2
    refine ⟨OrderDual.toDual u, hu, ?_⟩
    change C * count t (OrderDual.toDual ∘ a) (OrderDual.toDual (a x)) (OrderDual.toDual u) ≤
        count V (OrderDual.toDual ∘ b) (OrderDual.toDual (a x)) (OrderDual.toDual u)
    rw [count_dual, count_dual]
    exact (Nat.mul_le_mul_left C (count_mono (Finset.filter_subset _ E) _ _ _)).trans h.le
  have hst : failures E V a b C ⊆ s ∪ t := by
    intro x hx
    obtain ⟨hx, hf⟩ := Finset.mem_filter.mp hx
    by_contra h
    simp only [mem_union, s, t, mem_filter, hx, true_and, not_or, not_exists, not_and, not_lt] at h
    exact hf h
  calc
    C * (failures E V a b C).card ≤ C * (s.card + t.card) :=
      Nat.mul_le_mul_left _ ((Finset.card_le_card hst).trans (Finset.card_union_le ..))
    _ ≤ 2 * V.card := by rw [Nat.mul_add, two_mul]; exact Nat.add_le_add hs ht

/-- Simultaneous selection on all lines incident with each retained event. The interval
counts on the right refer to the original event roster on its line, not to the thinned set. -/
theorem regular_on_rosters {ι : Type*} (I : Finset ι) (E : Finset α)
    (s : ι → Finset α) (v : ι → Finset β) (a : ι → α → γ) (b : ι → β → γ) (C : ℕ) :
    ∃ G ⊆ E, C * (E.card - G.card) ≤ 2 * ∑ i ∈ I, (v i).card ∧
      ∀ x ∈ G, ∀ i ∈ I, x ∈ s i → Regular (s i) (v i) (a i) (b i) C x := by
  classical
  let B := I.biUnion fun i => failures (s i) (v i) (a i) (b i) C
  refine ⟨E \ B, Finset.sdiff_subset, ?_, ?_⟩
  · have h : E.card - (E \ B).card ≤ B.card := by
      have hp := Finset.card_sdiff_add_card_inter E B
      have hq := Finset.card_le_card (Finset.inter_subset_right (s₁ := E) (s₂ := B))
      omega
    calc
      _ ≤ C * B.card := Nat.mul_le_mul_left C h
      _ ≤ C * ∑ i ∈ I, (failures (s i) (v i) (a i) (b i) C).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ ≤ _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun _ _ => failures_card ..
  · intro x hx i hi hxi
    by_contra hn
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hxi, hn⟩⟩)

section Lines

variable {ι : Type*}

/-- For actual lines `y=m_i x+b_i`, first-coordinate of the intersection of `i,j` when
`m_i ≠ m_j`. -/
noncomputable def crossing (m h : ι → ℝ) (i j : ι) : ℝ := (h j - h i) / (m i - m j)

lemma crossing_eq {m h : ι → ℝ} {i j : ι} {x y : ℝ} (hij : m i ≠ m j)
    (hi : y = m i * x + h i) (hj : y = m j * x + h j) : crossing m h i j = x := by
  apply (div_eq_iff (sub_ne_zero.mpr hij)).mpr
  linear_combination hi - hj

/-- A concrete finite signed-ray frequency theorem in the usual slope-intercept chart. An
incident tuple can alternatively be any labelled subset of its true incidences. No other
assumptions on the events (e.g. general positions at unused crossings) are required. -/
theorem line_regular_roots [DecidableEq ι] (I : Finset ι) (E : Finset α) (m h : ι → ℝ)
    (X : α → ℝ) (S : ι → Finset α) (C : ℕ) :
    ∃ G ⊆ E, C * (E.card - G.card) ≤ 2 * I.card ^ 2 ∧
      ∀ x ∈ G, ∀ i ∈ I, x ∈ S i → Regular (S i) (I.filter (fun j => m j ≠ m i))
        X (crossing m h i) C x := by
  classical
  obtain ⟨G, hGE, hcost, hreg⟩ := regular_on_rosters I E S
    (fun i => I.filter (fun j => m j ≠ m i)) (fun _ => X) (crossing m h) C
  refine ⟨G, hGE, hcost.trans (Nat.mul_le_mul_left 2 ?_), hreg⟩
  calc
    ∑ i ∈ I, (I.filter (fun j => m j ≠ m i)).card ≤ ∑ _i ∈ I, I.card :=
      Finset.sum_le_sum fun _ _ => Finset.card_filter_le ..
    _ = _ := by simp [pow_two]

end Lines

end Erdos101.IntervalControl
