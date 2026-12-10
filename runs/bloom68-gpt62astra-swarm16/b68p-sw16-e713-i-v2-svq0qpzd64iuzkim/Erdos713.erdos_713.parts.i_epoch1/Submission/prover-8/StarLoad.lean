import Submission.StarDefs

/-!
# Center and leaf loads of ordered stars

At a small link, fixing one leaf leaves at most `r ^ 3` choices at a given center.
At a flexible link, fixing the center and the other three leaves gives at least
`l - 3` alternatives for the chosen slot. Resetting that slot recovers the
original target, so the flexible bound needs only one division, across all centers.
-/

namespace Erdos713.StarAtom

open Finset Function
open scoped Classical

variable {A B : Type*}

/-- At each center pair, either all left fibers are small, or every nonempty
left fiber has degree at least `l`. The choice may depend on both centers. -/
def LeftDegreeSplit (L : Links A B) (r l : ℕ) : Prop :=
  ∀ u v, (∀ x, (leftFiber (L u v) x).card ≤ r) ∨
    (∀ x, 0 < (leftFiber (L u v) x).card → l ≤ (leftFiber (L u v) x).card)

/-- Distinct opposite centers whose link at `u` can supply leaf `y`. -/
noncomputable def leafCenters [Fintype B] (L : Links A B) (u y : A) : Finset B :=
  univ.filter fun v => ∃ x, (x, y) ∈ L u v

@[simp] theorem mem_leafCenters [Fintype B] {L : Links A B} {u y : A} {v : B} :
    v ∈ leafCenters L u y ↔ ∃ x, (x, y) ∈ L u v := by simp [leafCenters]

private lemma card_piFinset_fin_le {k p : ℕ} (f : Fin k → Finset A) (h : ∀ j, (f j).card ≤ p) :
    (Fintype.piFinset f).card ≤ p ^ k := by
  rw [Fintype.card_piFinset]
  simpa only [card_univ, Fintype.card_fin] using
    prod_le_pow_card univ (fun j => (f j).card) p (fun j _ => h j)

variable [Fintype A] [Fintype B]

/-- Fixing the opposite center gives a product of `k` left-fiber upper bounds. -/
theorem card_targets_center_le (L : Links A B) {k : ℕ} (s : State A B k) (v : B) {p : ℕ}
    (hp : ∀ x, (leftFiber (L s.1 v) x).card ≤ p) :
    ((targets L s).filter fun t => t.1 = v).card ≤ p ^ k := by
  calc
    _ ≤ (Fintype.piFinset fun j => leftFiber (L s.1 v) (s.2 j)).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro t ht
        obtain ⟨ht, hv⟩ := mem_filter.mp ht
        apply Fintype.mem_piFinset.mpr
        intro j
        rw [mem_leftFiber, ← hv]
        exact (mem_targets.mp ht).2.2 j
      · intro t ht w hw h
        exact Prod.ext ((mem_filter.mp ht).2.trans (mem_filter.mp hw).2.symm) h
    _ ≤ _ := card_piFinset_fin_le _ fun j => hp _

/-- Small-link part of the load: a slot-fixed target is encoded by its center
and its three other leaves. Only centers incident to `y` can occur. -/
theorem card_targets_small_slot_le (L : Links A B) (s : State A B 4) (i : Fin 4) (y : A)
    {S : Finset (State B A 4)} {r d : ℕ}
    (hS : S ⊆ (targets L s).filter fun t => t.2 i = y)
    (hsmall : ∀ t ∈ S, ∀ x, (leftFiber (L s.1 t.1) x).card ≤ r)
    (hd : (leafCenters L s.1 y).card ≤ d) : S.card ≤ d * r ^ 3 := by
  let C := S.image Prod.fst
  have hC : C ⊆ leafCenters L s.1 y := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
    obtain ⟨ht', hy⟩ := mem_filter.mp (hS ht)
    exact mem_leafCenters.mpr ⟨s.2 i, hy ▸ (mem_targets.mp ht').2.2 i⟩
  let words (v : B) := Fintype.piFinset fun j : Fin 3 => leftFiber (L s.1 v) (s.2 (i.succAbove j))
  calc
    S.card ≤ (C.sigma words).card := by
      apply card_le_card_of_injOn
        (fun t : State B A 4 => (⟨t.1, t.2 ∘ i.succAbove⟩ : Σ _ : B, Fin 3 → A))
      · intro t ht
        have hrel := mem_targets.mp (mem_filter.mp (hS ht)).1
        exact mem_sigma.mpr ⟨mem_image_of_mem _ ht,
          Fintype.mem_piFinset.mpr fun j => mem_leftFiber.mpr (hrel.2.2 _)⟩
      · intro t ht w hw he
        apply Prod.ext (congrArg Sigma.fst he)
        have hrest := congrArg (fun z : Σ _ : B, Fin 3 → A => z.2) he
        funext j
        rcases eq_or_ne j i with rfl | hj
        · exact (mem_filter.mp (hS ht)).2.trans (mem_filter.mp (hS hw)).2.symm
        · obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
          exact congrFun hrest b
    _ = ∑ v ∈ C, (words v).card := card_sigma _ _
    _ ≤ ∑ _v ∈ C, r ^ 3 := by
      apply sum_le_sum
      intro v hv
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hv
      exact card_piFinset_fin_le _ fun j => hsmall t ht _
    _ = C.card * r ^ 3 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card hC).trans hd)

private lemma replace_slot_mem_targets {L : Links A B} {s : State A B 4} {t : State B A 4}
    (ht : t ∈ targets L s) (i : Fin 4) {a : A} (hR : a ∈ leftFiber (L s.1 t.1) (s.2 i))
    (hfresh : a ∉ (univ.erase i).image t.2) : (t.1, update t.2 i a) ∈ targets L s := by
  obtain ⟨hs, hinj, harms⟩ := mem_targets.mp ht
  have havoid (j : Fin 4) (hj : j ≠ i) : t.2 j ≠ a := fun he =>
    hfresh (mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ _⟩, he⟩)
  apply mem_targets.mpr
  refine ⟨hs, ?_, ?_⟩
  · change Injective (update t.2 i a)
    intro j k h
    by_cases hj : j = i <;> by_cases hk : k = i
    · exact hj.trans hk.symm
    · exact (havoid k hk (by simpa only [hj, update_self, update_of_ne hk] using h.symm)).elim
    · exact (havoid j hj (by simpa only [hk, update_self, update_of_ne hj] using h)).elim
    · exact hinj (by simpa only [update_of_ne hj, update_of_ne hk] using h)
  · intro j
    change (s.2 j, update t.2 i a j) ∈ L s.1 t.1
    rcases eq_or_ne j i with rfl | hj
    · simpa only [update_self] using mem_leftFiber.mp hR
    · simpa only [update_of_ne hj] using harms j

/-- Flexible-link part, without division. For each `t ∈ S`, all but at most
three candidates for slot `i` give targets. Resetting slot `i` to `y` maps all
these targets back to `t`, so different originals have disjoint alternatives. -/
theorem card_targets_flex_slot_mul_le (L : Links A B) (s : State A B 4) (i : Fin 4) (y : A)
    {S : Finset (State B A 4)} {l : ℕ}
    (hS : S ⊆ (targets L s).filter fun t => t.2 i = y)
    (hflex : ∀ t ∈ S, l ≤ (leftFiber (L s.1 t.1) (s.2 i)).card) :
    S.card * (l - 3) ≤ (targets L s).card := by
  let reset (w : State B A 4) : State B A 4 := (w.1, update w.2 i y)
  calc
    _ = ∑ _t ∈ S, (l - 3) := by simp
    _ ≤ ∑ t ∈ S, ((targets L s).filter fun w => reset w = t).card := by
      apply sum_le_sum
      intro t ht
      obtain ⟨ht', hy⟩ := mem_filter.mp (hS ht)
      let used := (univ.erase i).image t.2
      let fiber := leftFiber (L s.1 t.1) (s.2 i)
      have hu : used.card ≤ 3 := calc
        _ ≤ (univ.erase i).card := card_image_le
        _ = 3 := by simp [card_erase_of_mem]
      calc
        l - 3 ≤ fiber.card - used.card := tsub_le_tsub (hflex t ht) hu
        _ ≤ (fiber \ used).card := le_card_sdiff _ _
        _ ≤ _ := by
          apply card_le_card_of_injOn (fun a : A => (t.1, update t.2 i a))
          · intro a ha
            obtain ⟨hR, hfresh⟩ := mem_sdiff.mp ha
            refine mem_filter.mpr ⟨replace_slot_mem_targets ht' i hR hfresh, Prod.ext rfl ?_⟩
            change update (update t.2 i a) i y = t.2
            rw [update_idem, ← hy, update_eq_self]
          · intro a _ b _ h
            exact update_injective t.2 i (congrArg Prod.snd h)
    _ = ((targets L s).filter fun w => reset w ∈ S).card := sum_card_fiberwise_eq_card_filter ..
    _ ≤ _ := card_filter_le _ _

/-- One-slot load under the linkwise dichotomy. Only the supporting-center
bound for the specified `y` is needed. Division is natural (rounded down). -/
theorem card_targets_slot_le (L : Links A B) (s : State A B 4) (i : Fin 4) (y : A)
    {r l d : ℕ} (hsplit : LeftDegreeSplit L r l) (hd : (leafCenters L s.1 y).card ≤ d)
    (hl : 3 < l) :
    ((targets L s).filter fun t => t.2 i = y).card ≤ d * r ^ 3 + (targets L s).card / (l - 3) := by
  let T := (targets L s).filter fun t => t.2 i = y
  let small (t : State B A 4) := ∀ x, (leftFiber (L s.1 t.1) x).card ≤ r
  have hs : (T.filter small).card ≤ d * r ^ 3 :=
    card_targets_small_slot_le L s i y (filter_subset ..) (fun _ ht => (mem_filter.mp ht).2) hd
  have hf : (T.filter fun t => ¬ small t).card ≤ (targets L s).card / (l - 3) := by
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hl)).mpr
    apply card_targets_flex_slot_mul_le L s i y (filter_subset ..)
    intro t ht
    obtain ⟨ht, hnot⟩ := mem_filter.mp ht
    have harm := (mem_targets.mp (mem_filter.mp ht).1).2.2 i
    exact (hsplit s.1 t.1).resolve_left hnot (s.2 i) (card_pos.mpr ⟨_, mem_leftFiber.mpr harm⟩)
  calc
    _ = (T.filter small).card + (T.filter fun t => ¬ small t).card :=
      (card_filter_add_card_filter_not (s := T) small).symm
    _ ≤ _ := Nat.add_le_add hs hf

/-- Load of a leaf anywhere in the target, by union over the four slots. -/
theorem card_targets_leaf_le (L : Links A B) (s : State A B 4) (y : A)
    {r l d : ℕ} (hsplit : LeftDegreeSplit L r l) (hd : (leafCenters L s.1 y).card ≤ d)
    (hl : 3 < l) :
    ((targets L s).filter fun t => ∃ i, t.2 i = y).card ≤
      4 * (d * r ^ 3 + (targets L s).card / (l - 3)) := by
  let T (i : Fin 4) := (targets L s).filter fun t => t.2 i = y
  calc
    _ ≤ (univ.biUnion T).card := by
      apply card_le_card
      intro t ht
      obtain ⟨ht', i, hi⟩ := mem_filter.mp ht
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨ht', hi⟩⟩
    _ ≤ (univ : Finset (Fin 4)).card * _ :=
      card_biUnion_le_card_mul _ _ _ fun i _ => card_targets_slot_le L s i y hsplit hd hl
    _ = _ := by simp

end Erdos713.StarAtom
