import Submission.Interfaces

/-!
# Finite coloring and packing for ring schedules

`Schedule.greedyColor` colors a finite set system of rank at most `k` and
vertex multiplicity at most `D`. `Schedule.pack` numbers a family fiberwise:
within each row it fills blocks of size `2*R` and then at most one short block.
In a row marked `same`, all items are used. Other rows require even blocks and
can leave one spare item. The numbering is an equivalence, also for empty rows.
-/

open Finset

namespace EG184.Schedule

variable {I V C : Type*}

open Classical in
/-- Intersecting members get different colors. The `+1` provides a fresh color
when inserting a member, without having to subtract self-incidences. -/
theorem greedyColor (s : Finset I) (support : I → Finset V) (k D : ℕ)
    (hs : ∀ i ∈ s, (support i).card ≤ k)
    (hD : ∀ v, (s.filter fun i => v ∈ support i).card ≤ D) :
    ∃ color : I → Fin (k * D + 1),
      (s : Set I).Pairwise fun i j => color i = color j → Disjoint (support i) (support j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert i t hi ih =>
    have sub : t ⊆ insert i t := subset_insert ..
    have cap (v : V) : (t.filter fun j => v ∈ support j).card ≤ D :=
      (card_le_card (filter_subset_filter _ sub)).trans (hD v)
    obtain ⟨c, hc⟩ := ih (fun j hj => hs j (sub hj)) cap
    let used (v : V) := (t.filter fun j => v ∈ support j).image c
    let bad := (support i).biUnion used
    have hbad : bad.card ≤ k * D :=
      (card_biUnion_le_card_mul _ _ D fun v _ => card_image_le.trans (cap v)).trans
        (Nat.mul_le_mul_right _ (hs i (mem_insert_self ..)))
    obtain ⟨a, -, fresh⟩ := exists_mem_notMem_of_card_lt_card
      (t := (univ : Finset (Fin (k * D + 1)))) (by simpa using Nat.lt_succ_of_le hbad)
    have disj (j) (hj : j ∈ t) (he : a = c j) : Disjoint (support i) (support j) := by
      refine Finset.disjoint_left.mpr fun {_} hv hv' => fresh ?_
      exact mem_biUnion.mpr ⟨_, hv, mem_image.mpr ⟨j, mem_filter.mpr ⟨hj, hv'⟩, he.symm⟩⟩
    refine ⟨Function.update c i a, ?_⟩
    rw [coe_insert, Set.pairwise_insert_of_notMem hi]
    have ne {j} (hj : j ∈ t) : j ≠ i := fun e => hi (e ▸ hj)
    refine ⟨fun j hj l hl hjl => ?_, fun j hj => ?_⟩
    · simpa only [Function.update_of_ne (ne hj), Function.update_of_ne (ne hl)] using hc hj hl hjl
    · simp only [Function.update_self, Function.update_of_ne (ne hj)]
      exact ⟨disj j hj, fun e => (disj j hj e.symm).symm⟩

open Classical in
/-- Sizes of the blocks for one row. Instead of ordering its items in advance,
we will number the resulting slots by any equivalence with the row. -/
private theorem row_sizes (n R : ℕ) (hR : 0 < R) (same : Prop) :
    ∃ (k : ℕ) (s : Fin k → ℕ) (d : ℕ),
      (∀ i, 0 < s i ∧ s i ≤ 2 * R ∧ (¬same → s i % 2 = 0)) ∧
      (∑ i, s i) + d = n ∧ d ≤ (if same then 0 else 1) ∧ k ≤ n / (2 * R) + 1 := by
  classical
  let w := 2 * R
  let q := n / w
  let r := n % w
  let d := if same then 0 else r % 2
  let t := r - d
  have hw : 0 < w := by dsimp [w]; omega
  have hr : r < w := Nat.mod_lt _ hw
  have hqr : q * w + r = n := by simpa [q, r, Nat.mul_comm] using Nat.div_add_mod n w
  have hd : d ≤ (if same then 0 else 1) := by dsimp [d]; split <;> omega
  have hsum : t + d = r := by dsimp [t, d]; split <;> omega
  have ht : ¬same → t % 2 = 0 := by intro h; simp only [t, d, if_neg h]; omega
  have full : 0 < w ∧ w ≤ 2 * R ∧ (¬same → w % 2 = 0) := ⟨hw, le_rfl, by simp [w]⟩
  by_cases hz : t = 0
  · refine ⟨q, fun _ => w, d, fun _ => full, ?_, hd, Nat.le_succ _⟩
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  · refine ⟨q + 1, Fin.cons t (fun _ => w), d, ?_, ?_, hd, le_rfl⟩
    · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      exact ⟨⟨Nat.pos_of_ne_zero hz, by change t ≤ w; omega, ht⟩, fun _ => full⟩
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
      omega

open Classical in
/-- A row-preserving numbering of the original items by block slots and spares.
All the numerical bounds use naturals (in particular `/` is floor division). -/
structure Packing [Fintype I] [Fintype C] (row : I → C) (same : C → Prop) (R : ℕ) where
  count : ℕ
  size : Fin count → ℕ
  group : Fin count → C
  spare : C → ℕ
  number : (((b : Fin count) × Fin (size b)) ⊕ ((c : C) × Fin (spare c))) ≃ I
  group_slot : ∀ b j, row (number (.inl ⟨b, j⟩)) = group b
  group_spare : ∀ c k, row (number (.inr ⟨c, k⟩)) = c
  pos : ∀ b, 0 < size b
  small : ∀ b, size b ≤ 2 * R
  even : ∀ b, ¬same (group b) → size b % 2 = 0
  spare_le : ∀ c, spare c ≤ if same c then 0 else 1
  count_le : count ≤ Fintype.card C + Fintype.card I / (2 * R)

/-- Pack the fibers independently, using at most one short block per row. -/
theorem pack [Fintype I] [Fintype C] (row : I → C) (same : C → Prop) (R : ℕ) (hR : 0 < R) :
    Nonempty (Packing row same R) := by
  classical
  let n (c : C) := Fintype.card {i // row i = c}
  choose k s d hs hsum hd hk using fun c => row_sizes (n c) R hR (same c)
  let B := (c : C) × Fin (k c)
  let tag := (Fintype.equivFin B).symm
  let size (b : Fin (Fintype.card B)) := s (tag b).1 (tag b).2
  let slots (c : C) := (j : Fin (k c)) × Fin (s c j)
  let e (c : C) : (slots c ⊕ Fin (d c)) ≃ {i // row i = c} := Fintype.equivOfCardEq (by
    simpa only [slots, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin] using hsum c)
  let reindex : ((b : Fin (Fintype.card B)) × Fin (size b)) ≃ ((c : C) × slots c) :=
    (Equiv.sigmaCongrLeft (β := fun b : B => Fin (s b.1 b.2)) tag).trans
      (Equiv.sigmaAssoc fun c j => Fin (s c j))
  let number := (Equiv.sumCongr reindex (Equiv.refl ((c : C) × Fin (d c)))).trans <|
    (Equiv.sigmaSumDistrib slots (fun c => Fin (d c))).symm.trans <|
    (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv row)
  refine ⟨{ count := Fintype.card B, size := size, group := fun b => (tag b).1,
            spare := d, number := number, group_slot := fun b j => (e (tag b).1 _).property,
            group_spare := fun c j => (e c _).property, pos := fun b => (hs _ (tag b).2).1,
            small := fun b => (hs _ (tag b).2).2.1, even := fun b => (hs _ (tag b).2).2.2,
            spare_le := hd, count_le := ?_ }⟩
  have total : ∑ c, n c = Fintype.card I := by
    simpa only [Fintype.card_sigma, n] using Fintype.card_congr (Equiv.sigmaFiberEquiv row)
  have floors : ∑ c, n c / (2 * R) ≤ Fintype.card I / (2 * R) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [sum_mul, ← total]
    exact sum_le_sum fun c _ => Nat.div_mul_le_self ..
  calc
    Fintype.card B = ∑ c, k c := by simp [B, Fintype.card_sigma]
    _ ≤ ∑ c, (n c / (2 * R) + 1) := sum_le_sum fun c _ => hk c
    _ = Fintype.card C + ∑ c, n c / (2 * R) := by simp [sum_add_distrib, Nat.add_comm]
    _ ≤ _ := Nat.add_le_add_left floors _

end EG184.Schedule
