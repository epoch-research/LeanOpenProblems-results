import Submission.E773.Ensemble

/-!
# Matching a dense block of ray indices to one center

Partition the indices by their integer quotient by `J`. The image of each
block under multiplication by `g` fits in a single window of width `R`, so
only the centers for the selected block's window are needed.
-/

namespace E773.Ray

open Finset

/-- A largest member of a finite cover contains at least the average number
of elements when the cover is counted with multiplicity. -/
private lemma large_cover_member {α ι : Type*} {A : Finset α} {I : Finset ι}
    (F : ι → Finset α) (hA : A.Nonempty) (hcover : ∀ a ∈ A, ∃ i ∈ I, a ∈ F i) :
    ∃ i ∈ I, A.card ≤ I.card * (F i).card := by
  classical
  have hsub : A ⊆ I.biUnion F := fun a ha => mem_biUnion.mpr (hcover a ha)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨j, hj, -⟩ := hcover a ha
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image (fun j => (F j).card) ⟨j, hj⟩
  exact ⟨i, hi, (card_le_card hsub).trans (I.card_biUnion_le_card_mul F _ hmax)⟩

/-- Partition `C` into at most `K*M/J + 1` blocks. The cost of rounding the
number of blocks is absorbed using `J ≤ M` and `2 ≤ K`. -/
private lemma dense_index_block (C : Finset ℤ) {J K M : ℕ}
    (hC : C ⊆ Icc 1 ((K * M : ℕ) : ℤ)) (hJ : 1 ≤ J) (hJM : J ≤ M)
    (hK : 2 ≤ K) (hM : M ≤ K * C.card) :
    ∃ s : ℤ, ∃ F ⊆ C, F ⊆ Icc s (s + (J : ℤ)) ∧ J ≤ K ^ 3 * F.card := by
  classical
  let I := Icc (0 : ℤ) ((K * M / J : ℕ) : ℤ)
  let F (i : ℤ) := C.filter fun e => e / (J : ℤ) = i
  have hJ' : 0 < (J : ℤ) := by omega
  have hMpos : 0 < M := by omega
  have hCne : C.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hMpos.trans_le hM))
  have hcover (e : ℤ) (he : e ∈ C) : ∃ i ∈ I, e ∈ F i := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hC he)
    refine ⟨e / J, mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) hJ'.le, ?_⟩,
      mem_filter.mpr ⟨he, rfl⟩⟩
    exact Int.ediv_le_ediv hJ' hu
  obtain ⟨i, -, hcount⟩ := large_cover_member F hCne hcover
  have hcost : I.card * J ≤ K ^ 2 * M := calc
    _ = (K * M / J) * J + J := by
      simp only [I, Int.card_Icc, sub_zero, Int.toNat_natCast_add_one, add_mul, one_mul]
    _ ≤ K * M + M := Nat.add_le_add (Nat.div_mul_le_self _ _) hJM
    _ = (K + 1) * M := by rw [add_mul, one_mul]
    _ ≤ K ^ 2 * M := Nat.mul_le_mul_right _ (calc
      K + 1 ≤ 2 * K := by omega
      _ ≤ K * K := Nat.mul_le_mul_right K hK
      _ = K ^ 2 := (sq K).symm)
  refine ⟨i * (J : ℤ), F i, filter_subset .., ?_, ?_⟩
  · intro e he
    obtain ⟨hl, hu⟩ := (Int.ediv_eq_iff_of_pos hJ').mp (mem_filter.mp he).2
    exact mem_Icc.mpr ⟨hl, hu.le⟩
  · apply (Nat.mul_le_mul_right_iff hMpos).mp
    calc
      J * M ≤ J * (K * (I.card * (F i).card)) :=
        Nat.mul_le_mul_left _ (hM.trans (Nat.mul_le_mul_left _ hcount))
      _ = (I.card * J) * (K * (F i).card) := by ac_rfl
      _ ≤ (K ^ 2 * M) * (K * (F i).card) := Nat.mul_le_mul_right _ hcost
      _ = K ^ 3 * (F i).card * M := by ring

/-- A `K`-center cover on each scaled window gives a single center on a
`J`-block, with `J ≤ K^4 * E.card`. The cover is required only on `C`. -/
theorem exists_matched_ray_block (C : Finset ℤ) (r : ℤ → T) {eps : ℝ} {g J R K M : ℕ}
    (hC : C ⊆ Icc 1 ((K * M : ℕ) : ℤ)) (hJ : 1 ≤ J) (hJM : J ≤ M)
    (hg : 0 < g) (hgJ : g * J ≤ R) (hK : 2 ≤ K) (hM : M ≤ K * C.card)
    (hcover : ∀ s : ℤ, ∃ B : Finset T, B.card ≤ K ∧ ∀ e ∈ C,
      (g : ℤ) * e ∈ Icc s (s + (R : ℤ)) → ∃ b ∈ B, ‖r e - b‖ ≤ eps) :
    ∃ s : ℤ, ∃ E ⊆ C, E ⊆ Icc s (s + (J : ℤ)) ∧ J ≤ K ^ 4 * E.card ∧
      ∃ b : T, ∀ e ∈ E, ‖r e - b‖ ≤ eps := by
  classical
  obtain ⟨s, F, hFC, hFs, hsize⟩ := dense_index_block C hC hJ hJM hK hM
  have hFne : F.Nonempty := card_pos.mp
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (show 0 < J from hJ) hsize))
  obtain ⟨B, hB, hBcover⟩ := hcover ((g : ℤ) * s)
  let near (b : T) := F.filter fun e => ‖r e - b‖ ≤ eps
  have hg' : 0 ≤ (g : ℤ) := by exact_mod_cast hg.le
  have hgJ' : (g : ℤ) * J ≤ R := by exact_mod_cast hgJ
  have hnear (e : ℤ) (he : e ∈ F) : ∃ b ∈ B, e ∈ near b := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp (hFs he)
    have hub : (g : ℤ) * e ≤ (g : ℤ) * s + R := calc
      _ ≤ (g : ℤ) * (s + J) := mul_le_mul_of_nonneg_left hu hg'
      _ = (g : ℤ) * s + (g : ℤ) * J := mul_add ..
      _ ≤ _ := add_le_add le_rfl hgJ'
    obtain ⟨b, hb, hclose⟩ := hBcover e (hFC he)
      (mem_Icc.mpr ⟨mul_le_mul_of_nonneg_left hl hg', hub⟩)
    exact ⟨b, hb, mem_filter.mpr ⟨he, hclose⟩⟩
  obtain ⟨b, -, hcount⟩ := large_cover_member near hFne hnear
  have hsub : near b ⊆ F := filter_subset ..
  refine ⟨s, near b, hsub.trans hFC, hsub.trans hFs, ?_, b, fun e he => (mem_filter.mp he).2⟩
  calc
    J ≤ K ^ 3 * F.card := hsize
    _ ≤ K ^ 3 * (K * (near b).card) :=
      Nat.mul_le_mul_left _ (hcount.trans (Nat.mul_le_mul_right _ hB))
    _ = K ^ 4 * (near b).card := by ring

end E773.Ray
