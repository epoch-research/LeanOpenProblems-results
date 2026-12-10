import Submission.ClassesPeel

/-! # Retaining edges in small blocks

A block pair maximizing the number of supported crossing edges captures at
least a `1 / (#blocks)^2` fraction. Take both blocks for every class pair.
All edge counts here are cardinalities of finsets of actual `Sym2` edges;
there are no ordered-edge multiplicity factors.
-/

namespace EG.Classes

variable {V : Type*} [DecidableEq V]

/-- Unordered edges admitting an endpoint in `C` and the other in `D`. -/
def edgesBetween (E : ES V) (C D : Finset V) : ES V :=
  E.filter fun e => ∃ a ∈ C, ∃ b ∈ D, e = s(a,b)

@[simp] theorem mem_edgesBetween {e : Sym2 V} {E : ES V} {C D : Finset V} :
    e ∈ edgesBetween E C D ↔ e ∈ E ∧ ∃ a ∈ C, ∃ b ∈ D, e = s(a,b) := Finset.mem_filter

theorem edgesBetween_inside_mono (E : ES V) (C D : Finset V) {R H : Finset V} (h : R ⊆ H) :
    edgesBetween (inside E R) C D ⊆ edgesBetween (inside E H) C D := by
  intro e he
  obtain ⟨hin, hends⟩ := mem_edgesBetween.mp he
  obtain ⟨hE, hR⟩ := Finset.mem_filter.mp hin
  exact mem_edgesBetween.mpr ⟨Finset.mem_filter.mpr ⟨hE, hR.trans h⟩, hends⟩

/-- Split `U` into at most `t` blocks of size at most `b`, given `|U| ≤ t*b`. -/
theorem partition_into_blocks (U : Finset V) (t b : ℕ) (h : U.card ≤ t*b) :
    ∃ B, IsPartitionOf U B ∧ B.card ≤ t ∧ ∀ L ∈ B, L.card ≤ b := by
  classical
  induction t generalizing U with
  | zero =>
    have he : U = ∅ := Finset.card_eq_zero.mp (by simpa using h)
    exact ⟨∅, he ▸ IsPartitionOf.empty, by simp, by simp⟩
  | succ t ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, IsPartitionOf.empty, by simp, by simp⟩
    by_cases hs : U.card ≤ b
    · exact ⟨{U}, ⟨by simpa, by simp, by simp⟩, by simp, by simpa⟩
    have hb : 0 < b := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h; simp [h] at hne
    obtain ⟨C, hC, hlen⟩ := Finset.exists_subset_card_eq (s := U) (show b ≤ U.card by omega)
    have he := Finset.card_sdiff_add_card_eq_card hC
    rw [Nat.succ_mul] at h
    obtain ⟨B, hB, hcount, hsz⟩ := ih (U \ C) (by omega)
    refine ⟨insert C B, hB.insert hC (Finset.card_pos.mp (by omega)),
      (Finset.card_insert_le ..).trans (by omega), ?_⟩
    intro L hL
    rcases Finset.mem_insert.mp hL with rfl | hm
    · exact hlen.le
    · exact hsz _ hm

/-- One pair of blocks captures the average number of edges or more. -/
private theorem heavy_block_pair {U : Finset V} {B : Finset (Finset V)} (hU : U.Nonempty)
    (hB : IsPartitionOf U B) {b : ℕ} (hb : ∀ L ∈ B, L.card ≤ b) (E : ES V)
    (C D : Finset V) (hC : C ⊆ U) (hD : D ⊆ U) :
    ∃ H ⊆ U, H.card ≤ 2*b ∧ (edgesBetween E C D).card ≤
      (B.card * B.card) * (edgesBetween (inside E H) C D).card := by
  classical
  let H := fun p : Finset V × Finset V => p.1 ∪ p.2
  let F := fun p => edgesBetween (inside E (H p)) C D
  have hne : B.Nonempty := by
    obtain ⟨x, hx⟩ := hU
    obtain ⟨L, hL, _⟩ := Finset.mem_biUnion.mp (hB.cover ▸ hx)
    exact ⟨L, hL⟩
  obtain ⟨p, hp, hmax⟩ := (B ×ˢ B).exists_max_image (fun q => (F q).card) (hne.product hne)
  have hinc : edgesBetween E C D ⊆ (B ×ˢ B).biUnion F := by
    intro e he
    obtain ⟨hE, a, ha, d, hd, rfl⟩ := mem_edgesBetween.mp he
    obtain ⟨A, hA, haA⟩ := Finset.mem_biUnion.mp (hB.cover ▸ hC ha)
    obtain ⟨L, hL, hdL⟩ := Finset.mem_biUnion.mp (hB.cover ▸ hD hd)
    apply Finset.mem_biUnion.mpr
    refine ⟨(A,L), Finset.mem_product.mpr ⟨hA,hL⟩, mem_edgesBetween.mpr
      ⟨Finset.mem_filter.mpr ⟨hE, ?_⟩, a, ha, d, hd, rfl⟩⟩
    intro x hx
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx) with rfl | rfl
    · exact Finset.mem_union_left _ haA
    · exact Finset.mem_union_right _ hdL
  obtain ⟨hp1,hp2⟩ := Finset.mem_product.mp hp
  refine ⟨H p, Finset.union_subset (hB.subset hp1) (hB.subset hp2), ?_, ?_⟩
  · exact (Finset.card_union_le ..).trans (by linarith only [hb _ hp1, hb _ hp2])
  · simpa only [Finset.card_product] using (Finset.card_le_card hinc).trans
      (Finset.card_biUnion_le_card_mul _ F _ hmax)

/-- Keep a union of two selected blocks for each ordered class pair. The
retained count bound holds for all pairs, not just the rich ones. -/
theorem exists_block_reserve {U : Finset V} {B P : Finset (Finset V)} (hU : U.Nonempty)
    (hB : IsPartitionOf U B) {b : ℕ} (hb : ∀ L ∈ B, L.card ≤ b) (E : ES V)
    (hP : ∀ C ∈ P, C ⊆ U) :
    ∃ R ⊆ U, R.card ≤ (P.card * P.card)*(2*b) ∧ ∀ C ∈ P, ∀ D ∈ P,
      (edgesBetween E C D).card ≤ (B.card * B.card) * (edgesBetween (inside E R) C D).card := by
  classical
  let A := P ×ˢ P
  choose H hHU hsz hretain using fun p : A => heavy_block_pair hU hB hb E p.1.1 p.1.2
    (hP _ (Finset.mem_product.mp p.2).1) (hP _ (Finset.mem_product.mp p.2).2)
  let R := A.attach.biUnion H
  refine ⟨R, Finset.biUnion_subset_iff_forall_subset.mpr (fun p _ => hHU p), ?_, ?_⟩
  · simpa only [Finset.card_attach, A, Finset.card_product] using
      Finset.card_biUnion_le_card_mul A.attach H (2*b) (fun p _ => hsz p)
  · intro C hC D hD
    let p : A := ⟨(C,D), Finset.mem_product.mpr ⟨hC,hD⟩⟩
    have hs : H p ⊆ R := Finset.subset_biUnion_of_mem _ (A.mem_attach p)
    exact (hretain p).trans (Nat.mul_le_mul_left _ (Finset.card_le_card (edgesBetween_inside_mono E C D hs)))

end EG.Classes
