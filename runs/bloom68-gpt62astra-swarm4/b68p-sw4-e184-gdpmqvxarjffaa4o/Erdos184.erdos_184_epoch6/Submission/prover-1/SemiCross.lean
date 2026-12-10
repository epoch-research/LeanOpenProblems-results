import Submission.SemiSchema

/-! Heavy crossing edges and weak-pair deletions for a family of vertex blocks. -/

namespace Erdos184.Semi

open Finset SimpleGraph

set_option exponentiation.threshold 1200

private def StrongPair {V : Type*} (G : SimpleGraph V) (A B : Finset V) (r : ℕ) : Prop :=
  ∃ T ⊆ across G A B, T.card = r^1120 ∧ FiberBound T (r^600)

/-- Swapping both coordinates swaps the two fiber bounds of the witness. -/
private lemma StrongPair.symm {V : Type*} {G : SimpleGraph V} {A B : Finset V} {r : ℕ}
    (h : StrongPair G A B r) : StrongPair G B A r := by
  classical
  obtain ⟨T, hT, hc, h₁, h₂⟩ := h
  refine ⟨T.map (Equiv.prodComm V V).toEmbedding, ?_, (card_map _).trans hc, ?_, ?_⟩
  · intro e he
    obtain ⟨ha, hb, hadj⟩ := mem_across.mp (hT (mem_map_equiv.mp he))
    exact mem_across.mpr ⟨hb, ha, hadj.symm⟩
  · intro x
    rw [filter_map, card_map]
    exact h₂ x
  · intro x
    rw [filter_map, card_map]
    exact h₁ x

private lemma fiberBound_subset {V : Type*} {S T : Finset (V × V)} {k : ℕ}
    (h : S ⊆ T) (hT : FiberBound T k) : FiberBound S k := by
  classical
  exact ⟨fun x => (card_le_card (filter_subset_filter _ h)).trans (hT.1 x),
    fun x => (card_le_card (filter_subset_filter _ h)).trans (hT.2 x)⟩

open scoped Classical in
private def LinkIn {V : Type*} (G : SimpleGraph V) (A B R : Finset V) (r : ℕ) : Prop :=
  ∃ T ⊆ across G (A ∩ R) (B ∩ R), r^1075 ≤ T.card ∧ FiberBound T (r^600)

open scoped Classical in
private def WeakOutside {V : Type*} (G : SimpleGraph V) (A B D : Finset V) (r : ℕ) : Prop :=
  let S := across G (A \ D) (B \ D)
  S.card ≤ r^1120 ∧ FiberBound S (r^400)

/-- Two chunks of size at most `r^980` retain the required bounded-degree link. -/
private lemma heavy_chunks {V : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
    {r : ℕ} (hr : 2 ≤ r) (hnhi : Fintype.card V ≤ 2*r^1000) (h : StrongPair G A B r) :
    ∃ R : Finset V, R.card ≤ 2*r^980 ∧ LinkIn G A B R r := by
  classical
  obtain ⟨T, hT, hc, hf⟩ := h
  have hr0 : 0 < r := by omega
  have hn : Fintype.card V ≤ r^980 * r^21 := calc
    _ ≤ 2*r^1000 := hnhi
    _ ≤ r*r^1000 := Nat.mul_le_mul_right _ hr
    _ = r^1001 := (pow_succ' r 1000).symm
    _ = _ := pow_add r 980 21
  obtain ⟨X, _, Y, _, hX, hY, hmass⟩ :=
    exists_dense_chunk T (r^980) (r^21) hn (pow_pos hr0 _)
  let U := T.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)
  have hU : r^1075 ≤ U.card := by
    apply Nat.le_of_mul_le_mul_right (c := (r^21)^2) ?_ (pow_pos (pow_pos hr0 _) _)
    calc r^1075 * (r^21)^2 = r^1117 := by rw [← pow_mul, ← pow_add]
         _ ≤ r^1120 := Nat.pow_le_pow_right hr0 (by decide)
         _ = T.card := hc.symm
         _ ≤ _ := hmass
  refine ⟨X ∪ Y, (card_union_le _ _).trans (by omega), U, ?_, hU,
    fiberBound_subset (filter_subset _ _) hf⟩
  intro e he
  obtain ⟨heT, hx, hy⟩ := mem_filter.mp he
  obtain ⟨ha, hb, hadj⟩ := mem_across.mp (hT heT)
  exact mem_across.mpr ⟨mem_inter.mpr ⟨ha, mem_union_left _ hx⟩,
    mem_inter.mpr ⟨hb, mem_union_right _ hy⟩, hadj⟩

/-- Labels whose fibers in the uncovered edge set are still too large. -/
private def highFibers {α β : Type*} [Fintype β] [DecidableEq β] (E : Finset α) (f : α → β)
    (k : ℕ) : Finset β := univ.filter (fun x => k < (E.filter (fun e => f e = x)).card)

private lemma card_highFibers {α β : Type*} [Fintype β] [DecidableEq β] (E : Finset α) (f : α → β)
    {r : ℕ} (hr : 0 < r) (hE : E.card ≤ r^1120) : (highFibers E f (r^400)).card ≤ r^720 := by
  let L := highFibers E f (r^400)
  apply Nat.le_of_mul_le_mul_right (c := r^400) ?_ (pow_pos hr _)
  calc L.card * r^400 = ∑ _x ∈ L, r^400 := by simp
       _ ≤ ∑ x ∈ L, (E.filter (fun e => f e = x)).card :=
         sum_le_sum fun x hx => (mem_filter.mp hx).2.le
       _ = (E.filter (fun e => f e ∈ L)).card := sum_card_fiberwise_eq_card_filter E L f
       _ ≤ E.card := card_filter_le _ _
       _ ≤ r^1120 := hE
       _ = r^720 * r^400 := pow_add r 720 400

private lemma fiber_le_of_avoids_high {α β : Type*} [Fintype β] [DecidableEq β] {S E : Finset α}
    (f : α → β) {k : ℕ} (hS : S ⊆ E) (havoid : ∀ e ∈ S, f e ∉ highFibers E f k) (x : β) :
    (S.filter (fun e => f e = x)).card ≤ k := by
  by_cases hx : x ∈ highFibers E f k
  · have hempty : S.filter (fun e => f e = x) = ∅ :=
      filter_eq_empty_iff.mpr fun e he hfx => havoid e he (hfx.symm ▸ hx)
    simp [hempty]
  · have hsmall : (E.filter (fun e => f e = x)).card ≤ k :=
      le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact (card_le_card (filter_subset_filter _ hS)).trans hsmall

/-- On a weak pair, delete the cover first; count high-degree vertices only in the remainder. -/
private lemma weak_deletion {V : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
    {r : ℕ} (hr : 0 < r) (h : ¬ StrongPair G A B r) :
    ∃ D : Finset V, D.card ≤ 2*r^520 + 2*r^720 ∧ WeakOutside G A B D r := by
  classical
  have hprod : across G A B ⊆ A ×ˢ B := fun e he =>
    mem_product.mpr ⟨(mem_across.mp he).1, (mem_across.mp he).2.1⟩
  obtain ⟨Z, _, hcap, hm⟩ := (strong_link_or_cover A B (across G A B) hprod
    (r^1120) (r^600)).resolve_left h
  have hZ : Z.card ≤ 2*r^520 := by
    apply Nat.le_of_mul_le_mul_right (c := r^600) ?_ (pow_pos hr _)
    calc Z.card * r^600 ≤ 2*r^1120 := hcap
         _ = (2*r^520) * r^600 := by rw [Nat.mul_assoc, ← pow_add]
  let E := (across G A B).filter (fun e => e.1 ∉ Z ∧ e.2 ∉ Z)
  let L := highFibers E Prod.fst (r^400)
  let R := highFibers E Prod.snd (r^400)
  have hL : L.card ≤ r^720 := card_highFibers E Prod.fst hr hm
  have hR : R.card ≤ r^720 := card_highFibers E Prod.snd hr hm
  let D := Z ∪ (L ∪ R)
  let S := across G (A \ D) (B \ D)
  have hmem {e : V × V} (he : e ∈ S) : e ∈ E ∧ e.1 ∉ L ∧ e.2 ∉ R := by
    obtain ⟨ha, hb, hadj⟩ := mem_across.mp he
    obtain ⟨ha, hx⟩ := mem_sdiff.mp ha
    obtain ⟨hb, hy⟩ := mem_sdiff.mp hb
    simp only [D, mem_union, not_or] at hx hy
    exact ⟨mem_filter.mpr ⟨mem_across.mpr ⟨ha, hb, hadj⟩, hx.1, hy.1⟩, hx.2.1, hy.2.2⟩
  have hSE : S ⊆ E := fun _ he => (hmem he).1
  refine ⟨D, ?_, (card_le_card hSE).trans hm,
    fiber_le_of_avoids_high Prod.fst hSE (fun _ he => (hmem he).2.1),
    fiber_le_of_avoids_high Prod.snd hSE (fun _ he => (hmem he).2.2)⟩
  exact (card_union_le _ _).trans (Nat.add_le_add hZ ((card_union_le _ _).trans (by omega)))

private lemma across_mono {V : Type*} {G : SimpleGraph V} {A A' B B' : Finset V}
    (ha : A ⊆ A') (hb : B ⊆ B') : across G A B ⊆ across G A' B' := by
  intro e he
  obtain ⟨hx, hy, hadj⟩ := mem_across.mp he
  exact mem_across.mpr ⟨ha hx, hb hy, hadj⟩

private lemma LinkIn.mono {V : Type*} {G : SimpleGraph V} {A B R R' : Finset V} {r : ℕ}
    (h : LinkIn G A B R r) (hR : R ⊆ R') : LinkIn G A B R' r := by
  classical
  obtain ⟨T, hT, hc, hf⟩ := h
  exact ⟨T, hT.trans (across_mono (inter_subset_inter_left hR) (inter_subset_inter_left hR)),
    hc, hf⟩

private lemma WeakOutside.mono {V : Type*} {G : SimpleGraph V} {A B D D' : Finset V} {r : ℕ}
    (h : WeakOutside G A B D r) (hD : D ⊆ D') : WeakOutside G A B D' r := by
  classical
  have hs : across G (A \ D') (B \ D') ⊆ across G (A \ D) (B \ D) :=
    across_mono (sdiff_subset_sdiff_right A hD) (sdiff_subset_sdiff_right B hD)
  exact ⟨(card_le_card hs).trans h.1, fiberBound_subset hs h.2⟩

/-- Simultaneous crossing-edge reservoirs and weak-pair deletions for all distinct blocks. -/
theorem crossData_exists {V : Type*} [Fintype V] (G : SimpleGraph V) (P : Finset (Finset V))
    (r : ℕ) (hr : 2^1000 ≤ r) (hnhi : Fintype.card V ≤ 2*r^1000) (hnblocks : P.card ≤ r^3) :
    Nonempty (CrossData G P r) := by
  classical
  have hr4 : 4 ≤ r := (show 4 ≤ 2^1000 by decide).trans hr
  have hr0 : 0 < r := by omega
  have hcost : 2*r^980 ≤ r^981 ∧ 2*r^520 + 2*r^720 ≤ r^981 := by
    have h₁ := Nat.pow_le_pow_right hr0 (by decide : 520 ≤ 980)
    have h₂ := Nat.pow_le_pow_right hr0 (by decide : 720 ≤ 980)
    have h₄ : 4*r^980 ≤ r^981 := (Nat.mul_le_mul_right _ hr4).trans_eq (pow_succ' r 980).symm
    omega
  let J : SimpleGraph ↥P := {
    Adj := fun i j => i ≠ j ∧ StrongPair G i.val j.val r
    symm := ⟨fun i j h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun i h => h.1 rfl⟩ }
  have localPair (p : ↥P × ↥P) : ∃ R D : Finset V, (R ∪ D).card ≤ r^981 ∧
      (J.Adj p.1 p.2 → LinkIn G p.1.val p.2.val R r) ∧
      (p.1 ≠ p.2 → ¬ J.Adj p.1 p.2 → WeakOutside G p.1.val p.2.val D r) := by
    by_cases heq : p.1 = p.2
    · exact ⟨∅, ∅, by simp, fun h => (h.1 heq).elim, fun hne => (hne heq).elim⟩
    by_cases hs : StrongPair G p.1.val p.2.val r
    · obtain ⟨R, hc, hR⟩ := heavy_chunks (by omega) hnhi hs
      exact ⟨R, ∅, by simpa using hc.trans hcost.1, fun _ => hR,
        fun _ hno => (hno ⟨heq, hs⟩).elim⟩
    · obtain ⟨D, hc, hD⟩ := weak_deletion hr0 hs
      exact ⟨∅, D, by simpa using hc.trans hcost.2, fun h => (hs h.2).elim, fun _ _ => hD⟩
  choose R D hcard hlink hweak using localPair
  let pairs := (univ : Finset (↥P × ↥P))
  have hpairs : pairs.card ≤ r^6 := calc
    pairs.card = P.card * P.card := by simp [pairs]
    _ ≤ r^3 * r^3 := Nat.mul_le_mul hnblocks hnblocks
    _ = _ := (pow_add r 3 3).symm
  refine ⟨{ J := J, reserve := pairs.biUnion R, drop := pairs.biUnion D,
            tiny := ?_, link := ?_, weak := ?_ }⟩
  · rw [← biUnion_union]
    calc _ ≤ pairs.card * r^981 := card_biUnion_le_card_mul _ _ _ (fun p _ => hcard p)
         _ ≤ r^6 * r^981 := Nat.mul_le_mul_right _ hpairs
         _ = r^987 := (pow_add r 6 981).symm
         _ ≤ r^995 := Nat.pow_le_pow_right hr0 (by decide)
  · intro i j hij
    exact (hlink (i,j) hij).mono (subset_biUnion_of_mem R (mem_univ (i,j)))
  · intro i j hne hno
    exact (hweak (i,j) hne hno).mono (subset_biUnion_of_mem D (mem_univ (i,j)))

end Erdos184.Semi
