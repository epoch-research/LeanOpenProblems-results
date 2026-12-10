import FormalConjecturesUtil

/-! # Lifting bounded templates and loose books into dense cluster pairs

The number of template vertices is independent of the width of the appended books.
All finite estimates are integral. -/

namespace Erdos713.DenseLift

open Finset Function

variable {V I : Type*}

/-- Non-neighbors of one host vertex in a cell. -/
noncomputable def holes (G : SimpleGraph V) (C : Finset V) (x : V) : Finset V := by
  classical exact C.filter fun y => ¬ G.Adj x y

@[simp] theorem mem_holes {G : SimpleGraph V} {C : Finset V} {x y : V} :
    y ∈ holes G C x ↔ y ∈ C ∧ ¬ G.Adj x y := by classical simp [holes]

/-- Number of ordered missing pairs in a block, counting diagonal pairs as missing. -/
noncomputable def missing (G : SimpleGraph V) (C D : Finset V) : ℕ :=
  ∑ x ∈ C, (holes G D x).card

theorem missing_mono (G : SimpleGraph V) {A B C D : Finset V} (ha : A ⊆ C) (hb : B ⊆ D) :
    missing G A B ≤ missing G C D := by
  classical
  apply le_trans (sum_le_sum fun x (_ : x ∈ A) =>
    card_le_card (show holes G B x ⊆ holes G D x from fun _ h =>
      mem_holes.mpr ⟨hb (mem_holes.mp h).1, (mem_holes.mp h).2⟩))
  exact sum_le_sum_of_subset_of_nonneg ha (by intros; exact Nat.zero_le _)

private theorem badRow_card (G : SimpleGraph V) (A B : Finset V) (p t : ℕ)
    (h : missing G A B ≤ p * (t+1)) :
    (A.filter fun x => t < (holes G B x).card).card ≤ p := by
  classical
  let S := A.filter fun x => t < (holes G B x).card
  have hh : S.card * (t+1) ≤ p*(t+1) := calc
    S.card * (t+1) = ∑ _ ∈ S, (t+1) := by simp
    _ ≤ ∑ x ∈ S, (holes G B x).card := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ missing G A B := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; exact Nat.zero_le _)
    _ ≤ _ := h
  exact Nat.le_of_mul_le_mul_right hh (by omega)

private theorem biUnion_card_le {K : Type*} [Fintype K] [DecidableEq V]
    (s : Finset K) (W : K → Finset V) (w : ℕ) (h : ∀ j ∈ s, (W j).card ≤ w) :
    (s.biUnion W).card ≤ Fintype.card K * w := calc
  _ ≤ ∑ j ∈ s, (W j).card := card_biUnion_le
  _ ≤ ∑ _ ∈ s, w := sum_le_sum h
  _ = s.card * w := by simp
  _ ≤ _ := Nat.mul_le_mul_right w (card_le_univ s)

/-- A fixed template embeds, and every chosen vertex is also typical towards every template
neighbor's entire cell. Distinct roles may use the SAME physical cell. -/
theorem choose_template [Fintype I] [Nonempty V] (T : SimpleGraph I) (G : SimpleGraph V)
    (D : I → Finset V) (p t : ℕ)
    (hsize : ∀ i, Fintype.card I * (p + t + 1) < (D i).card)
    (hmiss : ∀ i j, T.Adj i j → missing G (D i) (D j) ≤ p * (t+1)) :
    ∃ f : I ↪ V, (∀ i, f i ∈ D i) ∧ (∀ i j, T.Adj i j → G.Adj (f i) (f j)) ∧
      ∀ i j, T.Adj i j → (holes G (D j) (f i)).card ≤ t := by
  classical
  let N := Fintype.card I
  let Bad (i j : I) := (D i).filter fun x => t < (holes G (D j) x).card
  let Ne (i : I) := univ.filter (T.Adj i)
  have hrec (s : Finset I) : ∃ f : I → V, Set.InjOn f (s : Set I) ∧
      (∀ i ∈ s, f i ∈ D i) ∧ (∀ i ∈ s, ∀ j ∈ s, T.Adj i j → G.Adj (f i) (f j)) ∧
      (∀ i ∈ s, ∀ j, T.Adj i j → (holes G (D j) (f i)).card ≤ t) := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => Classical.arbitrary V, by simp, by simp, by simp, by simp⟩
    | insert i s hi ih =>
      obtain ⟨f,hI,hD,hE,hT⟩ := ih
      let S := s.filter (T.Adj i)
      let U := (Ne i).biUnion (Bad i)
      let W := S.biUnion (fun j => holes G (D i) (f j))
      let Z := U ∪ W ∪ (s.image f)
      have hU : U.card ≤ N*p := biUnion_card_le _ _ _ fun j hj =>
        badRow_card _ _ _ _ _ (hmiss _ _ (mem_filter.mp hj).2)
      have hW : W.card ≤ N*t := biUnion_card_le _ _ _ fun j hj =>
        hT _ (mem_filter.mp hj).1 _ (mem_filter.mp hj).2.symm
      have hZ : Z.card ≤ N*(p+t+1) := calc
        _ ≤ (U ∪ W).card + (s.image f).card := card_union_le _ _
        _ ≤ (U.card + W.card) + s.card := Nat.add_le_add (card_union_le ..) card_image_le
        _ ≤ (N*p + N*t) + N := Nat.add_le_add (Nat.add_le_add hU hW) (card_le_univ _)
        _ = _ := by ring
      obtain ⟨x, hx, hNot⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hZ (hsize i))
      have hu : x ∉ U := fun hx' => hNot (mem_union_left _ (mem_union_left _ hx'))
      have hw : x ∉ W := fun hx' => hNot (mem_union_left _ (mem_union_right _ hx'))
      have hf (j : I) (hj : j ∈ s) : x ≠ f j := fun hh => hNot (mem_union_right _
        (mem_image.mpr ⟨j, hj, hh.symm⟩))
      have ht' (j : I) (hij : T.Adj i j) : (holes G (D j) x).card ≤ t := by
        by_contra! hs
        exact hu (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩, mem_filter.mpr ⟨hx, hs⟩⟩)
      have he' (j : I) (hj : j ∈ s) (hij : T.Adj i j) : G.Adj (f j) x := by
        by_contra hs
        exact hw (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hj, hij⟩, mem_holes.mpr ⟨hx, hs⟩⟩)
      have hne {j : I} (hj : j ∈ s) : j ≠ i := fun hh => hi (hh ▸ hj)
      refine ⟨Function.update f i x, ?_, ?_, ?_, ?_⟩
      · intro a ha b hb hab
        change a ∈ insert i s at ha
        change b ∈ insert i s at hb
        rcases mem_insert.mp ha with rfl|hsa <;> rcases mem_insert.mp hb with rfl|hsb
        · rfl
        · simp [hne hsb, (hf b hsb)] at hab
        · simp [hne hsa, (hf a hsa).symm] at hab
        · simpa [hne hsa, hne hsb] using hI (show a ∈ s from hsa) (show b ∈ s from hsb)
              (by simpa [hne hsa,hne hsb] using hab)
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · simpa using hx
        · simpa [hne ha] using hD a ha
      · intro a ha b hb hab
        rcases mem_insert.mp ha with rfl|hsa <;> rcases mem_insert.mp hb with rfl|hsb
        · exact False.elim (T.irrefl hab)
        · simpa [hne hsb] using (he' b hsb hab).symm
        · simpa [hne hsa] using he' a hsa hab.symm
        · simpa [hne hsa,hne hsb] using hE _ hsa _ hsb hab
      · intro a ha j haj
        rcases mem_insert.mp ha with rfl|ha
        · simpa using ht' j haj
        · simpa [hne ha] using hT a ha j haj
  obtain ⟨f,hI,hD,hE,hT⟩ := hrec univ
  exact ⟨⟨f, by simpa [Set.injOn_univ] using hI⟩, fun i => hD i (mem_univ i),
    fun i j => hE i (mem_univ i) j (mem_univ j), fun i => hT i (mem_univ i)⟩

/-- Up to `k` distinct matching edges in a pair of cells; the slack on each side need only
be larger than the square root of the total number of missing edges. -/
theorem exact_matching (G : SimpleGraph V) (k w : ℕ) (C D : Finset V)
    (hc : k + w ≤ C.card) (hd : k + w ≤ D.card) (hm : missing G C D < w*w) :
    ∃ f g : Fin k ↪ V, ∀ i, f i ∈ C ∧ g i ∈ D ∧ G.Adj (f i) (g i) := by
  classical
  induction k generalizing C D with
  | zero => exact ⟨⟨Fin.elim0, fun z => z.elim0⟩, ⟨Fin.elim0, fun z => z.elim0⟩, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨x,hx,y,hy,hxy⟩ : ∃ x ∈ C, ∃ y ∈ D, G.Adj x y := by
      by_contra! ha
      have h : missing G C D = C.card * D.card := by
        unfold missing
        apply sum_const_nat
        intro x hx
        suffices holes G D x = D by rw [this]
        exact filter_eq_self.mpr (ha _ hx)
      have := Nat.mul_le_mul (show w ≤ C.card by omega) (show w ≤ D.card by omega)
      omega
    obtain ⟨f,g,hfg⟩ := ih (C.erase x) (D.erase y)
      (by rw [card_erase_of_mem hx]; omega) (by rw [card_erase_of_mem hy]; omega)
      (lt_of_le_of_lt (missing_mono G (erase_subset x C) (erase_subset y D)) hm)
    let F : Fin (k+1) ↪ V := ⟨Fin.cons x f, Fin.cons_injective_iff.mpr ⟨by
      rintro ⟨i,hi⟩; exact (mem_erase.mp (hfg i).1).1 hi, f.injective⟩⟩
    let H : Fin (k+1) ↪ V := ⟨Fin.cons y g, Fin.cons_injective_iff.mpr ⟨by
      rintro ⟨i,hi⟩; exact (mem_erase.mp (hfg i).2.1).1 hi, g.injective⟩⟩
    exact ⟨F,H, Fin.cases ⟨hx,hy,hxy⟩ (fun i =>
      ⟨(mem_erase.mp (hfg i).1).2, (mem_erase.mp (hfg i).2.1).2, (hfg i).2.2⟩)⟩

/-- The matching can supply half of a loose book, using only one pair of cells. It avoids
all forbidden vertices and has prescribed adjacencies to the two fixed centers. -/
theorem half_book (G : SimpleGraph V) (r a : V) (k w t : ℕ) (C D used : Finset V)
    (hc : k + w + used.card + t ≤ C.card) (hd : k + w + used.card + t ≤ D.card)
    (hr : (holes G C r).card ≤ t) (ha : (holes G D a).card ≤ t)
    (hm : missing G C D < w*w) :
    ∃ f g : Fin k ↪ V, ∀ i, f i ∈ C ∧ g i ∈ D ∧ f i ∉ used ∧ g i ∉ used ∧
      G.Adj r (f i) ∧ G.Adj (f i) (g i) ∧ G.Adj (g i) a := by
  classical
  let U := C \ (used ∪ holes G C r)
  let Z := D \ (used ∪ holes G D a)
  have hU : k+w ≤ U.card := by
    have := @card_le_card_sdiff_add_card _ C (used ∪ holes G C r) _
    have := card_union_le used (holes G C r)
    change k + w ≤ (C \ (used ∪ holes G C r)).card
    omega
  have hZ : k+w ≤ Z.card := by
    have := @card_le_card_sdiff_add_card _ D (used ∪ holes G D a) _
    have := card_union_le used (holes G D a)
    change k + w ≤ (D \ (used ∪ holes G D a)).card
    omega
  obtain ⟨f,g,h⟩ := exact_matching G k w U Z hU hZ
    (lt_of_le_of_lt (missing_mono G sdiff_subset sdiff_subset) hm)
  refine ⟨f,g,fun i => ?_⟩
  have h1 := mem_sdiff.mp (h i).1
  have h2 := mem_sdiff.mp (h i).2.1
  simp only [mem_union, not_or, mem_holes, not_and, not_not] at h1 h2
  exact ⟨h1.1,h2.1,h1.2.1,h2.2.1,h1.2.2 h1.1,(h i).2.2,(h2.2.2 h2.1).symm⟩

/-- Distinct representatives outside a common forbidden set, when each list exceeds the budget. -/
theorem fresh_map [Fintype I] [Nonempty V] (D : I → Finset V) (used : Finset V)
    (h : ∀ i, used.card + Fintype.card I < (D i).card) :
    ∃ f : I ↪ V, ∀ i, f i ∈ D i ∧ f i ∉ used := by
  classical
  obtain ⟨f,hf,-⟩ := choose_template (⊥ : SimpleGraph I) (⊥ : SimpleGraph V)
    (fun i => D i \ used) 0 0 (by
      intro i
      have := @card_le_card_sdiff_add_card _ (D i) used _
      have := h i
      simp
      omega) (by intros _ _ he; exact (show False from he).elim)
  exact ⟨f,fun i => mem_sdiff.mp (hf i)⟩

/-- Merge disjoint embeddings into one embedding of a sum. -/
def join {A B V : Type*} (f : A ↪ V) (g : B ↪ V) (h : ∀ a b, f a ≠ g b) : A ⊕ B ↪ V where
  toFun := Sum.elim f g
  inj' := by
    rintro (i|i) (j|j) h'
    · exact congrArg Sum.inl (f.injective h')
    · exact False.elim (h i j h')
    · exact False.elim (h j i h'.symm)
    · exact congrArg Sum.inr (g.injective h')

/-- Slots for the four distinct cells for each center's book: the center, the book anchor,
an exterior neighbor cell of the center, and an exterior neighbor cell of the anchor. -/
abbrev Slot (C : Type*) := (C ⊕ (C × Bool)) ⊕ C

def cent {C} (c : C) : Slot C := .inl (.inl c)
def anch {C} (c : C) : Slot C := .inl (.inr (c,false))
def extL {C} (c : C) : Slot C := .inl (.inr (c,true))
def extR {C} (c : C) : Slot C := .inr c

/-- Grow the distinct quotient labels of the centers into a simultaneous book-reservoir
assignment; only a fixed minimum quotient degree is needed. -/
theorem alloc_book_slots {C QV : Type*} [Fintype C] [Fintype QV] [Nonempty QV]
    (Q : SimpleGraph QV) [DecidableRel Q.Adj] (roots : C ↪ QV)
    (hdeg : ∀ q, 4 * Fintype.card C < Q.degree q) :
    ∃ f : Slot C ↪ QV, (∀ c, f (cent c) = roots c) ∧
      (∀ c, Q.Adj (f (cent c)) (f (anch c))) ∧
      (∀ c, Q.Adj (f (cent c)) (f (extL c))) ∧ ∀ c, Q.Adj (f (anch c)) (f (extR c)) := by
  classical
  let T := univ.map roots
  obtain ⟨g,hg⟩ := fresh_map (fun i : C × Bool => Q.neighborFinset (roots i.1)) T (by
    intro i
    simp only [T,card_map,card_univ,Fintype.card_prod,Fintype.card_bool,SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg (roots i.1); omega)
  let f0 := join roots g (by
    intro c i h'
    exact (hg i).2 (mem_map.mpr ⟨c,mem_univ _,h'⟩))
  let U := univ.map f0
  obtain ⟨k,hk⟩ := fresh_map (fun c : C => Q.neighborFinset (g (c,false))) U (by
    intro c
    simp only [U,card_map,card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      SimpleGraph.card_neighborFinset_eq_degree]
    have := hdeg (g (c,false)); omega)
  let F : Slot C ↪ QV := join f0 k (by
    intro z i h'
    exact (hk i).2 (mem_map.mpr ⟨z, mem_univ _,h'⟩))
  exact ⟨F,fun _ => rfl,fun c => (Q.mem_neighborFinset ..).mp (hg (c,false)).1,
    fun c => (Q.mem_neighborFinset ..).mp (hg (c,true)).1, fun c => (Q.mem_neighborFinset ..).mp (hk c).1⟩

end Erdos713.DenseLift
