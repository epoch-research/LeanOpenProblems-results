import Submission.FlagRouteSample

/-! # Pruning the good-pair sample and choosing coarse subdivision vertices -/
namespace FlagWalk
open Finset Function SimpleGraph FlagGraph713
variable {V : Type*} {G : SimpleGraph V}

open scoped Classical in
/-- If the bad-pair density is at most `1/(10*c)`, discard at most `N/c` rows.
Each surviving row misses at most a tenth.
No assumption on the diagonal and no independence hypothesis. -/
theorem dense_pruning_factor (c : ℕ) {N : ℕ} (hN : 0 < N) (R : Fin N → Fin N → Prop)
    (dense : (c*10) * ((univ : Finset (Fin N × Fin N)).filter (fun z => ¬ R z.1 z.2)).card ≤ N*N) :
    ∃ heavy : Finset (Fin N), c*heavy.card ≤ N ∧
      ∀ i ∉ heavy, ((univ : Finset (Fin N)).filter fun j => ¬ R i j).card ≤ N/10 := by
  classical
  let miss (i : Fin N) := (univ : Finset (Fin N)).filter fun j => ¬ R i j
  let heavy := (univ : Finset (Fin N)).filter fun i => N < 10*(miss i).card
  have sumEq : ∑ i, (miss i).card = ((univ : Finset (Fin N × Fin N)).filter (fun z => ¬ R z.1 z.2)).card := by
    simp only [miss, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  have count : heavy.card*N ≤ 10 * ∑ i, (miss i).card := calc
    _ = ∑ _ ∈ heavy, N := by simp
    _ ≤ ∑ i ∈ heavy, 10*(miss i).card := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    _ ≤ ∑ i, 10*(miss i).card := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = _ := (mul_sum ..).symm
  refine ⟨heavy, Nat.le_of_mul_le_mul_right ?_ hN, ?_⟩
  · rw [sumEq] at count
    calc
      c*heavy.card*N = c*(heavy.card*N) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left c count).trans (by simpa [← Nat.mul_assoc] using dense)
  · intro i hi
    have : ¬ N < 10*(miss i).card := fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩)
    change (miss i).card ≤ N/10
    omega

open scoped Classical in
/-- In particular at one percent ordered failures at least nine tenths survive. -/
theorem dense_pruning {N : ℕ} (hN : 0 < N) (R : Fin N → Fin N → Prop)
    (dense : 100 * ((univ : Finset (Fin N × Fin N)).filter (fun z => ¬ R z.1 z.2)).card ≤ N*N) :
    ∃ heavy : Finset (Fin N), 10*heavy.card ≤ N ∧
      ∀ i ∉ heavy, ((univ : Finset (Fin N)).filter fun j => ¬ R i j).card ≤ N/10 :=
  dense_pruning_factor 10 hN R dense

open scoped Classical in
/-- Greedy embedding in the surviving sample. The lists `nb` need not be symmetric:
we request good pairs for distinct nodes listed at *both* ends. -/
theorem dense_select {N : ℕ} (hN : 0 < N) {A : Type*} [Fintype A]
    (room : 10 * Fintype.card A ≤ N) (nb : A → Finset A) (degree : ∀ i, (nb i).card ≤ 4)
    (R : Fin N → Fin N → Prop) (sym : ∀ {u v}, R u v → R v u)
    (dense : 50 * ((univ : Finset (Fin N × Fin N)).filter (fun z => ¬ R z.1 z.2)).card ≤ N*N) :
    ∃ f : A ↪ Fin N, ∀ a b, a ≠ b → a ∈ nb b → b ∈ nb a → R (f a) (f b) := by
  classical
  let miss (i : Fin N) := (univ : Finset (Fin N)).filter fun j => ¬ R i j
  obtain ⟨heavy, count, light⟩ := dense_pruning_factor 5 hN R dense
  have go (S : Finset A) : ∃ f : A → Fin N,
      Set.InjOn f S ∧ (∀ i ∈ S, f i ∉ heavy) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ∈ nb b → b ∈ nb a → R (f a) (f b) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,hN⟩, by simp, by simp, by simp⟩
    | insert i S hi ih =>
      obtain ⟨f,fi,fl,fr⟩ := ih
      let K := nb i ∩ S
      let blocked := (heavy ∪ S.image f) ∪ K.biUnion (fun b => miss (f b))
      have b₁ : (S.image f).card ≤ Fintype.card A := card_image_le.trans S.card_le_univ
      have b₂ : (K.biUnion fun b => miss (f b)).card ≤ 4*(N/10) := calc
        _ ≤ ∑ b ∈ K, (miss (f b)).card := card_biUnion_le
        _ ≤ ∑ _ ∈ K, N/10 := sum_le_sum fun b hb => light _ (fl b (mem_inter.mp hb).2)
        _ = K.card*(N/10) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card inter_subset_left).trans (degree i))
      have small : blocked.card < (univ : Finset (Fin N)).card := by
        have a := card_union_le heavy (S.image f)
        have c := card_union_le (heavy ∪ S.image f) (K.biUnion fun b => miss (f b))
        simp only [Fintype.card_fin,card_univ]; dsimp only [blocked]; omega
      obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card small
      simp only [blocked, mem_union, not_or, mem_biUnion] at hz
      have sep {a} (ha : a ∈ S) : f a ≠ z := fun e => hz.1.2 (mem_image.mpr ⟨_,ha,e⟩)
      have good {b} (hb : b ∈ S) (hn : b ∈ nb i) : R (f b) z := by
        by_contra h
        exact hz.2 ⟨b,mem_inter.mpr ⟨hn,hb⟩,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      refine ⟨update f i z, ?_, ?_, ?_⟩
      · intro a ha' b hb' e
        rcases mem_insert.mp ha' with rfl|ha <;> rcases mem_insert.mp hb' with rfl|hb
        · rfl
        · exact False.elim ((sep hb).symm (by simpa [update_of_ne (ne_of_mem_of_not_mem hb hi)] using e))
        · exact False.elim (sep ha (by simpa [update_of_ne (ne_of_mem_of_not_mem ha hi)] using e))
        · exact fi ha hb (by simpa [update_of_ne (ne_of_mem_of_not_mem ha hi),update_of_ne (ne_of_mem_of_not_mem hb hi)] using e)
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · simpa using hz.1.1
        · simpa [update_of_ne (ne_of_mem_of_not_mem ha hi)] using fl a ha
      · intro a ha' b hb' hne hab hba
        rcases mem_insert.mp ha' with rfl|ha <;> rcases mem_insert.mp hb' with rfl|hb
        · exact (hne rfl).elim
        · simpa [update_of_ne hne.symm] using sym (good hb hba)
        · simpa [update_of_ne hne] using good ha hab
        · simpa [update_of_ne (ne_of_mem_of_not_mem ha hi), update_of_ne (ne_of_mem_of_not_mem hb hi)] using fr a ha b hb hne hab hba
  obtain ⟨f,fi,_,fr⟩ := go univ
  exact ⟨⟨f,fun _ _ e => fi (mem_univ _) (mem_univ _) e⟩, fun a b => fr a (mem_univ _) b (mem_univ _)⟩

/-- Coarse subdivision nodes. Private slot zero on each incidence is harmless unused space.
Keeping it makes the same construction work for the unsubdivided (`q=1`) pattern. -/
abbrev Anchor (q : ℕ) := (Fin 7 ⊕ Fin 8) ⊕ Inc × Fin q

def knot (q : ℕ) (e : Inc) (n : ℕ) : Anchor q :=
  if n = 0 then .inl (.inl e.val.1) else if h : n < q then .inr (e,⟨n,h⟩) else .inl (.inr e.val.2)

private def anchorNb (q : ℕ) : Anchor q → Finset (Anchor q)
  | .inl (.inl p) => (univ.filter fun e : Inc => e.val.1 = p).image fun e => knot q e 1
  | .inl (.inr l) => (univ.filter fun e : Inc => e.val.2 = l).image fun e => knot q e (q-1)
  | .inr (e,i) => {knot q e (i.val-1), knot q e (i.val+1)}

private theorem degree_anchorNb (q : ℕ) (a : Anchor q) : (anchorNb q a).card ≤ 4 := by
  rcases a with (p|l)|⟨e,i⟩
  · have bound : ∀ p : Fin 7, ((univ : Finset Inc).filter fun e => e.val.1 = p).card ≤ 4 := by decide +kernel
    exact card_image_le.trans (bound p)
  · have bound : ∀ l : Fin 8, ((univ : Finset Inc).filter fun e => e.val.2 = l).card ≤ 4 := by decide +kernel
    exact card_image_le.trans (bound l)
  · exact (card_le_two (a := knot q e (i.val-1)) (b := knot q e (i.val+1))).trans (by decide)

theorem card_route_inc : Fintype.card Inc = 22 := by decide +kernel

theorem card_anchor (q : ℕ) : Fintype.card (Anchor q) = 15 + 22*q := by
  simp [Anchor, Fintype.card_sum, Fintype.card_prod, card_route_inc]

private theorem adjacent_knots {q : ℕ} (e : Inc) (i : Fin q) :
    knot q e i.val ≠ knot q e (i.val+1) ∧
    knot q e i.val ∈ anchorNb q (knot q e (i.val+1)) ∧
    knot q e (i.val+1) ∈ anchorNb q (knot q e i.val) := by
  have hn : i.val+1 ≠ 0 := by omega
  refine ⟨?_,?_,?_⟩
  · by_cases h : i.val+1 < q
    · simp only [knot, if_neg hn, dif_pos h, dif_pos i.isLt]
      split <;> simp [Fin.ext_iff]
    · simp only [knot, if_neg hn, dif_neg h, dif_pos i.isLt]
      split <;> simp
  · by_cases h : i.val+1 < q
    · rw [show knot q e (i.val+1) = .inr (e,⟨i.val+1,h⟩) by simp [knot,h]]
      simp [anchorNb]
    · rw [show knot q e (i.val+1) = .inl (.inr e.val.2) by simp [knot,h]]
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,rfl⟩, congrArg (knot q e) (by omega)⟩
  · by_cases h : i.val = 0
    · rw [show knot q e i.val = .inl (.inl e.val.1) by simp [knot,h]]
      exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,rfl⟩, congrArg (knot q e) (by omega)⟩
    · rw [show knot q e i.val = .inr (e,i) by simp [knot,h,i.isLt]]
      exact mem_insert_of_mem (mem_singleton_self _)

/-- Injectively select all coarse branch flags and switches from the sample. -/
theorem select_anchors_offDiag (C : Complex G) {T q ell M N : ℕ} (hq : q ≤ T+1)
    (room : routeSize T ≤ N) (sample : Fin N → C.F)
    (inj : Injective (labels C sample)) (dense : 50 * badDistinctPairs C ell M sample ≤ N*N) :
    ∃ w : Anchor q → C.F, Injective (labels C w) ∧ ∀ (e : Inc) (i : Fin q),
      Compatible C ell M (w (knot q e i.val)) (w (knot q e (i.val+1))) := by
  have card : 10 * Fintype.card (Anchor q) ≤ N := by rw [card_anchor]; dsimp [routeSize] at room; omega
  classical
  let R (i j : Fin N) := i = j ∨ Compatible C ell M (sample i) (sample j)
  have sym : ∀ {i j}, R i j → R j i := fun h => h.elim (fun e => Or.inl e.symm) (fun c => Or.inr c.symm)
  obtain ⟨f,hf⟩ := dense_select (N := N) (by dsimp [routeSize] at room; omega) card
    (anchorNb q) (degree_anchorNb q) R sym (by simpa only [R,not_or,badDistinctPairs] using dense)
  refine ⟨sample ∘ f, inj.comp (Prod.map_injective.mpr ⟨f.injective, injective_id⟩), ?_⟩
  intro e i
  obtain ⟨h,a,b⟩ := adjacent_knots e i
  exact (hf _ _ h a b).resolve_left (fun ev => h (f.injective ev))

/-- Ordered-pair specialization of anchor selection. -/
theorem select_anchors (C : Complex G) {T q ell M N : ℕ} (hq : q ≤ T+1)
    (room : routeSize T ≤ N) (sample : Fin N → C.F)
    (inj : Injective (labels C sample)) (dense : 100 * badPairs C ell M sample ≤ N*N) :
    ∃ w : Anchor q → C.F, Injective (labels C w) ∧ ∀ (e : Inc) (i : Fin q),
      Compatible C ell M (w (knot q e i.val)) (w (knot q e (i.val+1))) :=
  select_anchors_offDiag C hq room sample inj (dense_distinct_of_dense sample dense)

end FlagWalk
