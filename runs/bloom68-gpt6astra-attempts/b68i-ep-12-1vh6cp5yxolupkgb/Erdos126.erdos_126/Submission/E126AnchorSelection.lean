import Submission.E126AnchorCutoff

/-! Finite anchor selection, including ties, and the large projective-height band. -/
namespace E126Architecture
open Finset

/-- Minimizing the sum over fixed-size subsets chooses the smallest weights;
no linear ordering of the index type, or arbitrary tie-breaking, is needed. -/
lemma anchor_smallest_subset {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ℕ) (m : ℕ) (hm : m ≤ Fintype.card I) :
    ∃ A : Finset I, A.card = m ∧ ∀ i ∈ A, ∀ j ∉ A, w i ≤ w j := by
  have hne : ((Finset.univ : Finset I).powersetCard m).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hm)
  obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image
    ((Finset.univ : Finset I).powersetCard m) (fun A ↦ ∑ i ∈ A, w i) hne
  have hcard : A.card = m := (Finset.mem_powersetCard.mp hA).2
  refine ⟨A, hcard, ?_⟩
  intro i hi j hj
  have hj' : j ∉ A.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
  have hreplace : insert j (A.erase i) ∈ (Finset.univ : Finset I).powersetCard m := by
    apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hi]
    have : 0 < A.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hle := hmin _ hreplace
  rw [Finset.sum_insert hj'] at hle
  have heq := Finset.sum_erase_add A w hi
  omega

/-- Discarding all `2k` anchors, rather than retaining the boundary one, still
leaves three quarters of the vertices when `n ≥ 8k`. Thus diagonal support
is never used, even at the height boundary. -/
theorem exists_anchor_height_band {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℚ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective a)
    (S : Finset ℕ) (hk : 1 ≤ S.card) (hn : 8 * S.card ≤ Fintype.card I)
    (hsupport : ∀ i j, i ≠ j → Interfaces.Supported S (Interfaces.ratioSum (a i / a j)))
    (t : I) :
    ∃ B : Finset I, ∃ h : ℝ, 0 < h ∧ Real.log 2 ≤ h ∧
      3 * Fintype.card I ≤ 4 * B.card ∧
      ∀ i ∈ B, h ≤ hdist (a t) (a i) ∧
        hdist (a t) (a i) ≤ (8 * (S.card : ℝ) + 4) * h := by
  let w : I → ℕ := fun i ↦ ratHeight (a i / a t)
  obtain ⟨A, hcard, hsmall⟩ := anchor_smallest_subset w (2 * S.card) (by omega)
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image A w hA
  let H := w r
  have hheight : ∀ i ∈ A, ratHeight (a i / a t) ≤ H := hmax
  have hH : 2 ≤ H := by
    by_contra! hH
    have heq : ∀ i ∈ A, i = t := by
      intro i hi
      have hone : ratHeight (a i / a t) = 1 := by
        have := ratHeight_one_le (a i / a t)
        have := hheight i hi
        omega
      have he : a i / a t = 1 := (ratHeight_eq_one_iff (div_pos (ha i) (ha t))).mp hone
      apply hinj
      exact (div_eq_one_iff_eq (ha t).ne').mp he
    have hsub : A ⊆ {t} := fun i hi ↦ Finset.mem_singleton.mpr (heq i hi)
    have := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at this
    omega
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hHone : (1 : ℝ) < H := by exact_mod_cast (by omega : 1 < H)
  refine ⟨Aᶜ, Real.log (H : ℝ), Real.log_pos hHone,
    Real.log_le_log (by norm_num) (by exact_mod_cast hH), ?_, ?_⟩
  · have hcomp := Finset.card_add_card_compl A
    omega
  · intro i hi
    have hiA : i ∉ A := Finset.mem_compl.mp hi
    have hlow : H ≤ ratHeight (a i / a t) := hsmall r hr i hiA
    have hupp := anchor_height_cutoff A a (a i) (a t) S H hk hcard hH
      (ha i) (ha t) (fun j _ ↦ ha j) (hinj.injOn) hheight
      (fun j hj ↦ hsupport i j (fun he ↦ hiA (he ▸ hj)))
    rw [hdist_comm (a t) (a i), anchor_hdist_log]
    exact ⟨Real.log_le_log hHpos (by exact_mod_cast hlow),
      by simpa only [anchor_hdist_log] using hupp⟩

end E126Architecture
