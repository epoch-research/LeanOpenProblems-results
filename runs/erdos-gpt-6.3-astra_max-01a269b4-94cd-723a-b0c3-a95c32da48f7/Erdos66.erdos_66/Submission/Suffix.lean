import Submission.SuffixBase
import Submission.Digits

/-! # Fresh suffixes of distant candidates

A path is either entirely fresh on the live digits, or has a last previously
exposed node. In the latter case, sharing the node forces agreement on the
whole input prefix, so progression sparsity pays for that part of the path.
-/
namespace Erdos66.Book
open Finset Real Filter
noncomputable section

variable {B : Book} {q : Params} {b i : ℕ} {s : Finset ℤ} {y z : ℤ}

private def suffix (B : Book) (b i : ℕ) : Finset ℕ :=
  (B.live b).filter fun k ↦ B.rank i < B.rank k

private lemma same_of_node_eq (he : B.node b i y = B.node b i z) :
    B.Same (B.inputs b i) y z := by
  have hp := (Int.natCast_pos.mpr (B.moduli_pos (B.inputs b i))).ne'
  rw [B.same_iff, ← Int.toNat_of_nonneg (Int.emod_nonneg y hp),
    ← Int.toNat_of_nonneg (Int.emod_nonneg z hp)]
  exact congrArg (fun v : Node ↦ (v.2.2 : ℤ)) he

/-- The highest ranked old node witnesses nonfreshness also at every
lower rank, since those input sets are contained in its own. -/
private lemma fresh_cases (B : Book) (b : ℕ) (T : Finset ℤ) (y : ℤ) :
    B.fresh b T y = B.live b ∨
      ∃ i ∈ B.live b, ∃ z ∈ T, B.Same (B.inputs b i) y z ∧ B.fresh b T y = B.suffix b i := by
  by_cases hf : B.live b ⊆ B.fresh b T y
  · exact Or.inl (Subset.antisymm (filter_subset ..) hf)
  obtain ⟨i, hi, hmax⟩ := exists_max_image _ B.rank (sdiff_nonempty.mpr hf)
  obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
  obtain ⟨z, hz, he⟩ : ∃ z ∈ T, B.node b i y = B.node b i z := by
    by_contra! h
    exact hn (mem_filter.mpr ⟨hi, h⟩)
  have hs := same_of_node_eq he
  refine Or.inr ⟨i, hi, z, hz, hs, Subset.antisymm ?_ ?_⟩
  · intro k hk
    obtain ⟨hk, hnew⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hk, lt_of_not_ge fun h ↦ hnew z hz ?_⟩
    apply Same.node
    exact hs.mono fun l hl ↦ mem_filter.mpr ⟨(mem_filter.mp hl).1,
      (mem_filter.mp hl).2.trans_le h⟩
  · intro k hk
    obtain ⟨hk, hki⟩ := mem_filter.mp hk
    by_contra h
    exact hki.not_ge (hmax k (mem_sdiff.mpr ⟨hk, h⟩))

private lemma density_nonneg (B : Book) (I : Finset ℕ) : 0 ≤ B.density I :=
  prod_nonneg fun _ _ ↦ by positivity

open scoped Classical in
private def branchWeight (B : Book) (b : ℕ) (p : ℕ × ℤ) (y : ℤ) : ℝ :=
  if B.Same (B.inputs b p.1) y p.2 then B.density (B.suffix b p.1) else 0

/-- We may overcount, including all witnesses for a shared prefix. -/
private lemma density_cover (B : Book) (b : ℕ) (T : Finset ℤ) (y : ℤ) :
    B.density (B.fresh b T y) ≤ B.density (B.live b) +
      ∑ p ∈ B.live b ×ˢ T, B.branchWeight b p y := by
  have hp (p : ℕ × ℤ) (_ : p ∈ B.live b ×ˢ T) : 0 ≤ B.branchWeight b p y := by
    unfold branchWeight
    split
    · exact B.density_nonneg _
    · exact le_rfl
  rcases B.fresh_cases b T y with h | ⟨i, hi, z, hz, hs, h⟩
  · rw [h]
    exact le_add_of_nonneg_right (sum_nonneg hp)
  · rw [h]
    have hm : (i, z) ∈ B.live b ×ˢ T := mem_product.mpr ⟨hi, hz⟩
    refine le_trans ?_ (le_add_of_nonneg_left (B.density_nonneg _))
    simpa only [branchWeight, if_pos hs] using single_le_sum hp hm

/-- Up to the two endpoints, only the branching digit may be omitted. -/
private lemma few_omissions (B : Book) (b i : ℕ) {W : Finset ℕ}
    (h : ∀ k ∈ B.live b, k = i ∨ k ∈ W) : (B.active b \ W).card ≤ 3 := by
  refine (card_le_card (t := {i, B.lo b, B.hi b - 1}) ?_).trans card_le_three
  intro k hk
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hk
  by_cases hl : k ∈ B.live b
  · exact mem_insert.mpr (.inl ((h k hl).resolve_right hn))
  · simp only [active, live, mem_Ico] at ha hl
    simp only [mem_insert, mem_singleton]
    omega

private lemma suffix_omissions (hr : Set.InjOn B.rank (B.live b)) (hi : i ∈ B.live b) :
    (B.active b \ (B.inputs b i ∪ B.suffix b i)).card ≤ 3 := by
  refine B.few_omissions b i fun k hk ↦ ?_
  rcases lt_trichotomy (B.rank k) (B.rank i) with h | h | h
  · exact Or.inr (mem_union_left _ (mem_filter.mpr ⟨hk, h⟩))
  · exact Or.inl (hr hk hi h)
  · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨hk, h⟩))

/-- Distinct members of a sparse set in the same class force the modulus
of that class to fit within the reach. -/
private lemma modulus_le_reach (hsp : Sparse q b s) (hy : y ∈ s) (hz : z ∈ s)
    (hne : y ≠ z) {I : Finset ℕ} (hs : B.Same I y z) :
    (B.moduli I : ℝ) ≤ reach q b := by
  have hd : (B.moduli I : ℤ) ∣ y - z := Int.modEq_iff_dvd.mp ((B.same_iff _ _ _).mp hs.symm)
  refine le_trans ?_ (hsp.span y hy z hz)
  exact_mod_cast Int.le_abs_of_dvd (sub_ne_zero.mpr hne) hd

private lemma class_card (hsp : Sparse q b s) {R : Finset ℤ} (hR : R ⊆ s)
    {I : Finset ℕ} (hc : ∀ y ∈ R, B.Same I y z) :
    (R.card : ℝ) ≤ 100 * (b+1:ℝ)^2 * √(1 + reach q b / B.moduli I) := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (hsp.prog _ (B.moduli_pos I) (z % B.moduli I))
  exact fun y hy ↦ mem_filter.mpr ⟨hR hy, (B.same_iff _ _ _).mp (hc y hy)⟩

/-- One progression estimate for the all-fresh case and one for each
possible branching digit and previously exposed candidate suffice. -/
theorem far_step_of_saving (hs : FarSaving) : FarStep := by
  classical
  intro q t
  filter_upwards [hs q t] with b hb
  intro B hv hr s hsp j hj hlow T hT ht σ
  have hw := hv b (q.refl b)
  obtain ⟨hbase, hsave⟩ := hb B hw j hj
  let K : ℝ := 1 + (q.L : ℝ) * t
  let A := B.farCost q b j / K
  have hK : 0 < K := by unfold K; positivity
  have hA : 0 ≤ A := by unfold A farCost; positivity
  -- A nonempty group must lie in a single progression of admissible modulus.
  have group (R : Finset ℤ) (hR : R ⊆ s) (I U : Finset ℕ)
      (hI : I ⊆ B.active b) (hU : U ⊆ B.active b) (hd : Disjoint I U)
      (ho : (B.active b \ (I ∪ U)).card ≤ 3)
      (hc : R.Nonempty → (B.moduli (range j ∪ I) : ℝ) ≤ reach q b ∧
        ∃ z : ℤ, ∀ y ∈ R, B.Same (range j ∪ I) y z) :
      (∑ _y ∈ R, B.density U) ≤ A := by
    rcases R.eq_empty_or_nonempty with rfl | hne
    · rw [sum_empty]; exact hA
    obtain ⟨hJ, z, hz⟩ := hc hne
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (class_card hsp hR hz) (B.density_nonneg U)).trans ?_
    unfold A
    rw [le_div_iff₀' hK, ← mul_assoc]
    exact hsave I U hI hU hd ho hJ
  have hall : (∑ _y ∈ s \ T, B.density (B.live b)) ≤ A := by
    refine group _ sdiff_subset ∅ _ (empty_subset _) (B.live_sub b) (by simp) ?_ ?_
    · exact B.few_omissions b 0 fun _ hk ↦ Or.inr (mem_union_right _ hk)
    · rintro ⟨z, hz⟩
      rw [union_empty]
      exact ⟨hbase, z, fun y hy ↦ hlow y (sdiff_subset hy) z (sdiff_subset hz)⟩
  have hbranch : ∀ p ∈ B.live b ×ˢ T, (∑ y ∈ s \ T, B.branchWeight b p y) ≤ A := by
    rintro ⟨i, z⟩ hp
    obtain ⟨hi, hz⟩ := mem_product.mp hp
    have hd : Disjoint (B.inputs b i) (B.suffix b i) := disjoint_left.mpr fun _ hk hl ↦
      (mem_filter.mp hk).2.asymm (mem_filter.mp hl).2
    simp only [branchWeight, ← sum_filter]
    refine group _ ((filter_subset ..).trans sdiff_subset) _ _ (B.inputs_sub b i)
      ((filter_subset ..).trans (B.live_sub b)) hd (suffix_omissions hr hi) ?_
    have hc : ∀ y ∈ (s \ T).filter (fun y ↦ B.Same (B.inputs b i) y z),
        B.Same (range j ∪ B.inputs b i) y z := by
      intro y hy
      obtain ⟨hy, he⟩ := mem_filter.mp hy
      rw [Same, forall_mem_union]
      exact ⟨hlow y (sdiff_subset hy) z (hT hz), he⟩
    rintro ⟨y, hy⟩
    obtain ⟨hys, hyt⟩ := mem_sdiff.mp (mem_filter.mp hy).1
    have hne : y ≠ z := fun he ↦ hyt (he.symm ▸ hz)
    exact ⟨modulus_le_reach hsp hys (hT hz) hne (hc y hy), z, hc⟩
  -- Drop compatibility, sum the cover, and charge at most K copies of A.
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ ↦ B.density_nonneg _)) ?_
  refine le_trans (sum_le_sum fun y _ ↦ B.density_cover b T y) ?_
  rw [sum_add_distrib, sum_comm]
  refine (add_le_add hall (sum_le_card_nsmul _ _ A hbranch)).trans ?_
  rw [nsmul_eq_mul, card_product, ← one_add_mul]
  have hcount : 1 + ((#(B.live b) * #T : ℕ) : ℝ) ≤ K := by
    unfold K
    refine add_le_add le_rfl ?_
    exact_mod_cast Nat.mul_le_mul (hw.len (B.live_sub b)) ht.le
  exact (mul_le_mul_of_nonneg_right hcount hA).trans_eq (mul_div_cancel₀ _ hK.ne')

end
end Erdos66.Book
