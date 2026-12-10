import Submission.HighminBase

/-! # Robust hosts by iterated separation -/

open Finset SimpleGraph

namespace Erdos184.Highmin

variable {V : Type*}

/-- Distinct hosts have no common vertices and no edges between them. -/
private def HostApart (J : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ u ∈ A, ∀ v ∈ B, ¬ J.Adj u v

private instance (J : SimpleGraph V) : Std.Symm (HostApart J) where
  symm _ _ h := ⟨h.1.symm, fun v hv u hu huv ↦ h.2 u hu v hv huv.symm⟩

private theorem HostApart.shrink {J : SimpleGraph V} {A C D : Finset V}
    (h : HostApart J C D) (hA : A ⊆ C) : HostApart J A D :=
  ⟨h.1.mono_left hA, fun u hu ↦ h.2 u (hA hu)⟩

private theorem HostApart.ne {J : SimpleGraph V} {A B : Finset V}
    (h : HostApart J A B) (hA : A.Nonempty) : A ≠ B := by
  rintro rfl
  obtain ⟨x, hx⟩ := hA
  exact disjoint_left.mp h.1 hx hx

open scoped Classical in
/-- Cut a disconnected induced graph into a reachable side and its complement. -/
private theorem split_disconnected (J : SimpleGraph V) (T : Finset V)
    (h : ¬ (J.induce (↑T : Set V)).Preconnected) :
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ A ∪ B = T ∧ HostApart J A B := by
  classical
  let K := J.induce (↑T : Set V)
  obtain ⟨a, b, hab⟩ : ∃ a b, ¬ K.Reachable a b := by
    simpa only [SimpleGraph.Preconnected, not_forall] using h
  let A := T.filter fun x ↦ ∃ hx : x ∈ T, K.Reachable a ⟨x, hx⟩
  have ha : a.val ∈ A := mem_filter.mpr ⟨a.property, a.property, .rfl⟩
  have hb : b.val ∉ A := fun hb ↦ by
    obtain ⟨_, hr⟩ := (mem_filter.mp hb).2
    exact hab hr
  refine ⟨A, T \ A, ⟨_, ha⟩, ⟨_, mem_sdiff.mpr ⟨b.property, hb⟩⟩,
    union_sdiff_of_subset (filter_subset ..), disjoint_sdiff, ?_⟩
  intro u hu v hv huv
  obtain ⟨huT, hr⟩ := (mem_filter.mp hu).2
  obtain ⟨hvT, hvA⟩ := mem_sdiff.mp hv
  have he : K.Adj ⟨u, huT⟩ ⟨v, hvT⟩ := huv
  exact hvA (mem_filter.mpr ⟨hvT, hvT, hr.trans he.reachable⟩)

variable [Fintype V]

/-- In a partial family, each split has spent at most `k^960` separator vertices. -/
private structure HostState (J : SimpleGraph V) (k : ℕ) (Cs : Finset (Finset V)) : Prop where
  ne : Cs.Nonempty
  nonempty : ∀ C ∈ Cs, C.Nonempty
  apart : (Cs : Set (Finset V)).Pairwise (HostApart J)
  count : Cs.card ≤ k ^ 3
  budget : (sep Cs).card ≤ (Cs.card - 1) * k ^ 960

open scoped Classical in
private theorem sep_after_split {Cs : Finset (Finset V)} {C Y A B : Finset V}
    (hC : C ∈ Cs) (hAB : A ∪ B = C \ Y) :
    sep (insert A (insert B (Cs.erase C))) ⊆ sep Cs ∪ Y := by
  have hold : Cs.biUnion id = C ∪ (Cs.erase C).biUnion id := calc
    Cs.biUnion id = (insert C (Cs.erase C)).biUnion id := by rw [insert_erase hC]
    _ = _ := by rw [biUnion_insert]; rfl
  intro x hx
  simp only [sep, mem_sdiff, mem_univ, true_and, biUnion_insert, id_eq, mem_union, not_or] at hx
  simp only [sep, hold, mem_union, mem_sdiff, mem_univ, true_and, not_or]
  by_cases hy : x ∈ Y
  · exact Or.inr hy
  · refine Or.inl ⟨?_, hx.2.2⟩
    intro hc
    have hxAB : x ∈ A ∪ B := hAB ▸ mem_sdiff.mpr ⟨hc, hy⟩
    exact (mem_union.mp hxAB).elim hx.1 hx.2.1

open scoped Classical in
/-- Splitting one host increases the count by exactly one, and charges only `Y`
    to the separator. The strict count bound makes the new state admissible. -/
private theorem HostState.split {J : SimpleGraph V} {k : ℕ} {Cs : Finset (Finset V)}
    (h : HostState J k Cs) (hroom : Cs.card < k ^ 3) {C Y : Finset V} (hC : C ∈ Cs)
    (hY : Y.card < k ^ 960) (hbad : ¬ (J.induce (↑(C \ Y) : Set V)).Preconnected) :
    ∃ Ds, HostState J k Ds ∧ Ds.card = Cs.card + 1 := by
  obtain ⟨A, B, hA, hB, hcover, hAB⟩ := split_disconnected J (C \ Y) hbad
  have hsub : A ∪ B ⊆ C := hcover ▸ sdiff_subset
  let R := Cs.erase C
  have hrest {D : Finset V} (hD : D ∈ R) : HostApart J C D :=
    h.apart hC (mem_of_mem_erase hD) (ne_of_mem_erase hD).symm
  have hAR {D : Finset V} (hD : D ∈ R) : HostApart J A D :=
    (hrest hD).shrink (subset_union_left.trans hsub)
  have hBR {D : Finset V} (hD : D ∈ R) : HostApart J B D :=
    (hrest hD).shrink (subset_union_right.trans hsub)
  have hAn : A ∉ insert B R := by
    rw [mem_insert]
    exact not_or.mpr ⟨hAB.ne hA, fun ha ↦ (hAR ha).ne hA rfl⟩
  have hBn : B ∉ R := fun hb ↦ (hBR hb).ne hB rfl
  let Ds := insert A (insert B R)
  have hpos := card_pos.mpr h.ne
  have hnum : Ds.card = Cs.card + 1 := by
    simp only [Ds, card_insert_of_notMem hAn, card_insert_of_notMem hBn, R, card_erase_of_mem hC]
    omega
  refine ⟨Ds, ⟨⟨A, mem_insert_self ..⟩, ?_, ?_, by omega, ?_⟩, hnum⟩
  · intro D hD
    rcases mem_insert.mp hD with rfl | hD
    · exact hA
    rcases mem_insert.mp hD with rfl | hD
    · exact hB
    exact h.nonempty D (mem_of_mem_erase hD)
  · have hR : (R : Set (Finset V)).Pairwise (HostApart J) :=
      h.apart.mono (coe_subset.mpr (erase_subset ..))
    simp only [Ds, coe_insert, Set.pairwise_insert_of_symm]
    refine ⟨⟨hR, fun D hD _ ↦ hBR hD⟩, ?_⟩
    intro D hD _
    rcases Set.mem_insert_iff.mp hD with rfl | hD
    · exact hAB
    · exact hAR hD
  · calc
      (sep Ds).card ≤ (sep Cs ∪ Y).card := card_le_card (sep_after_split hC hcover)
      _ ≤ (sep Cs).card + Y.card := card_union_le ..
      _ ≤ (Cs.card - 1) * k ^ 960 + k ^ 960 := Nat.add_le_add h.budget hY.le
      _ = ((Cs.card - 1) + 1) * k ^ 960 := (Nat.succ_mul ..).symm
      _ = (Ds.card - 1) * k ^ 960 := by congr 1; omega

private theorem HostState.disj {J : SimpleGraph V} {k : ℕ} {Cs : Finset (Finset V)}
    (h : HostState J k Cs) : (Cs : Set (Finset V)).PairwiseDisjoint id :=
  fun _ hC _ hD hCD ↦ (h.apart hC hD hCD).1

private theorem HostState.sep_small {J : SimpleGraph V} {k : ℕ} {Cs : Finset (Finset V)}
    (h : HostState J k Cs) : (sep Cs).card ≤ k ^ 963 := calc
  (sep Cs).card ≤ (Cs.card - 1) * k ^ 960 := h.budget
  _ ≤ k ^ 3 * k ^ 960 := Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans h.count)
  _ = k ^ 963 := by simpa only [Nat.reduceAdd] using (pow_add k 3 960).symm

open scoped Classical in
/-- A neighbor not in the same host must have been charged to the separator. -/
private theorem HostState.local_degree {J : SimpleGraph V} {k : ℕ} {Cs : Finset (Finset V)}
    (h : HostState J k Cs) (hk : 1 ≤ k) (hd : ∀ x, 6 * k ^ 997 ≤ J.degree x)
    {C : Finset V} (hC : C ∈ Cs) {v : V} (hv : v ∈ C) :
    5 * k ^ 997 ≤ ((J.neighborFinset v) ∩ C).card := by
  have hsub : J.neighborFinset v ⊆ ((J.neighborFinset v) ∩ C) ∪ sep Cs := by
    intro x hx
    by_cases hc : x ∈ C
    · exact mem_union_left _ (mem_inter.mpr ⟨hx, hc⟩)
    · apply mem_union_right
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hcov
      obtain ⟨D, hD, hxD⟩ := mem_biUnion.mp hcov
      have hCD : C ≠ D := fun e ↦ hc (e ▸ hxD)
      exact (h.apart hC hD hCD).2 v hv x hxD ((J.mem_neighborFinset v x).mp hx)
  have upper : J.degree v ≤ ((J.neighborFinset v) ∩ C).card + (sep Cs).card :=
    (card_le_card hsub).trans (card_union_le ..)
  have hs := h.sep_small.trans (pow_le_pow_right' hk (by decide : 963 ≤ 997))
  have lower := hd v
  omega

open scoped Classical in
/-- Packing the disjoint hosts gives strict slack in the count bound, even before a split. -/
private theorem HostState.count_lt {J : SimpleGraph V} {k : ℕ} {Cs : Finset (Finset V)}
    (h : HostState J k Cs) (hk : 1 ≤ k) (hN : Fintype.card V ≤ 2 * k ^ 1000)
    (hloc : ∀ C ∈ Cs, ∀ v ∈ C, 5 * k ^ 997 ≤ ((J.neighborFinset v) ∩ C).card) :
    Cs.card < k ^ 3 := by
  have hsize (C : Finset V) (hC : C ∈ Cs) : 5 * k ^ 997 ≤ C.card := by
    obtain ⟨v, hv⟩ := h.nonempty C hC
    exact (hloc C hC v hv).trans (card_le_card inter_subset_right)
  have hpack : Cs.card * (5 * k ^ 997) ≤ Fintype.card V := calc
    Cs.card * (5 * k ^ 997) = ∑ _C ∈ Cs, 5 * k ^ 997 := by simp
    _ ≤ ∑ C ∈ Cs, C.card := sum_le_sum hsize
    _ = (Cs.biUnion id).card := (card_biUnion h.disj).symm
    _ ≤ _ := card_le_univ _
  have hquot : Cs.card * 5 ≤ 2 * k ^ 3 := by
    refine Nat.le_of_mul_le_mul_right (c := k ^ 997) ?_ (pow_pos hk _)
    calc
      (Cs.card * 5) * k ^ 997 = Cs.card * (5 * k ^ 997) := Nat.mul_assoc ..
      _ ≤ 2 * k ^ 1000 := hpack.trans hN
      _ = (2 * k ^ 3) * k ^ 997 := by rw [Nat.mul_assoc, ← pow_add]
  have hpos : 1 ≤ k ^ 3 := one_le_pow₀ hk
  omega

open scoped Classical in
/-- A graph with the indicated order and minimum degree admits a family of robust,
    mutually nonadjacent hosts outside a small separator. -/
theorem exists_hosts {V : Type*} [Fintype V] (J : SimpleGraph V) {k : ℕ} (hk : 64 ≤ k)
    (hN₁ : k ^ 1000 ≤ Fintype.card V) (hN₂ : Fintype.card V ≤ 2 * k ^ 1000)
    (hd : ∀ x, 6 * k ^ 997 ≤ J.degree x) : ∃ Cs : Finset (Finset V), HostFamily J k Cs := by
  have hk₁ : 1 ≤ k := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp ((pow_pos hk₁ 1000).trans_le hN₁)
  have start : HostState J k {(univ : Finset V)} := {
    ne := singleton_nonempty _
    nonempty := by
      intro C hC
      obtain rfl : C = univ := mem_singleton.mp hC
      exact univ_nonempty
    apart := by simp
    count := by simpa only [card_singleton] using (one_le_pow₀ hk₁ : 1 ≤ k ^ 3)
    budget := by simp [sep] }
  let states := univ.filter (HostState J k)
  have hs {Ds : Finset (Finset V)} : Ds ∈ states ↔ HostState J k Ds := by simp [states]
  obtain ⟨Cs, hCs, hmax⟩ := exists_max_image states card ⟨_, hs.mpr start⟩
  have h := hs.mp hCs
  have hloc (C : Finset V) (hC : C ∈ Cs) (v : V) (hv : v ∈ C) :=
    h.local_degree hk₁ hd hC hv
  refine ⟨Cs, {
    ne := h.ne
    nonempty := h.nonempty
    disj := h.disj
    card_le := h.count
    sep_le := h.sep_small.trans (pow_le_pow_right' hk₁ (by decide : 963 ≤ 964))
    degree := ?_
    robust := ?_
    nonadj := fun C hC D hD hCD ↦ (h.apart hC hD hCD).2 }⟩
  · intro C hC v hv
    have := hloc C hC v hv
    omega
  · intro C hC Y _ hY
    by_contra hbad
    obtain ⟨Ds, hDs, hnum⟩ := h.split (h.count_lt hk₁ hN₂ hloc) hC hY hbad
    have := hmax Ds (hs.mpr hDs)
    omega

end Erdos184.Highmin
