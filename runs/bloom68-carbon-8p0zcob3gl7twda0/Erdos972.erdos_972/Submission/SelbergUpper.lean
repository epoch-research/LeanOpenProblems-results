import Submission.FundamentalLemma
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Pointwise 1D & 2D Selberg Upper-Bound Sieve

We formalize the subset-indexed Selberg `Λ²` upper-bound sieve on any finite set of primes
`S : Finset ℕ` at level `R ≥ 1`:
1. Subset local factors `selbergLocal L = ∏ p ∈ L, 1 / (p - 1)` and `selbergBoundingSum S R`.
2. Selberg weights `selbergGamma S R T` with `|selbergGamma S R T| ≤ 1` and exact subset
   diagonalization `selbergGamma_diagonalisation`.
3. Expanded `Λ²` coefficients `selbergMuPlus S R U` supported on `∏ p ∈ U, p ≤ R²`, satisfying
   `|selbergMuPlus S R U| ≤ 4 ^ U.card` and `∑ U, selbergMuPlus S R U / ∏ p ∈ U, p = S⁻¹`.
4. Nonnegative pointwise sifting weight `selbergWeight S R n ≥ 0`, dominating the coprimality
   indicator `∀ p ∈ S, ¬ p ∣ n` and enabling both 1D and 2D product upper-bound sieves.
5. Elementary harmonic lower bound `Real.log R ≤ selbergBoundingSum` via `ordProj`/`ordCompl`
   induction on prime-factor supports.
-/

namespace Erdos972

noncomputable section

/-
### Part 1: Subset Local Factors and Selberg Bounding Sum
-/

/-- Subset local factor `g(L) = ∏_{p ∈ L} 1 / (p - 1)`. -/
def selbergLocal (L : Finset ℕ) : ℝ :=
  ∏ p ∈ L, (1 / ((p : ℝ) - 1))

@[simp]
lemma selbergLocal_empty : selbergLocal ∅ = 1 := by
  simp [selbergLocal]

lemma selbergLocal_pos {L : Finset ℕ} (hL : ∀ p ∈ L, Nat.Prime p) :
    0 < selbergLocal L := by
  unfold selbergLocal
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hL p hp).two_le
  have hsub : 0 < (p : ℝ) - 1 := by linarith
  exact one_div_pos.mpr hsub

lemma selbergLocal_nonneg {L : Finset ℕ} (hL : ∀ p ∈ L, Nat.Prime p) :
    0 ≤ selbergLocal L :=
  le_of_lt (selbergLocal_pos hL)

lemma selbergLocal_ne_zero {L : Finset ℕ} (hL : ∀ p ∈ L, Nat.Prime p) :
    selbergLocal L ≠ 0 :=
  ne_of_gt (selbergLocal_pos hL)

lemma selbergLocal_union {A B : Finset ℕ} (h : Disjoint A B) :
    selbergLocal (A ∪ B) = selbergLocal A * selbergLocal B := by
  classical
  unfold selbergLocal
  exact Finset.prod_union h

lemma prod_add_eq_sum_powerset {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℝ) :
    (∏ p ∈ T, (1 + f p)) = ∑ L ∈ T.powerset, ∏ p ∈ L, f p := by
  have h := prod_one_sub_eq_sum_powerset T (fun p ↦ -f p)
  have hterm : ∀ L ∈ T.powerset,
      (-1 : ℝ) ^ L.card * (∏ p ∈ L, -f p) = ∏ p ∈ L, f p := by
    intro L _
    rw [Finset.prod_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm] at h
  simpa [sub_neg_eq_add] using h

lemma sum_powerset_inv_selbergLocal (T : Finset ℕ) :
    (∑ L ∈ T.powerset, (selbergLocal L)⁻¹) = ∏ p ∈ T, (p : ℝ) := by
  classical
  have hterm : ∀ L ∈ T.powerset, (selbergLocal L)⁻¹ = ∏ p ∈ L, ((p : ℝ) - 1) := by
    intro L _
    unfold selbergLocal
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [one_div, inv_inv]
  rw [Finset.sum_congr rfl hterm, ← prod_add_eq_sum_powerset]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  ring

lemma sum_powerset_selbergLocal {T : Finset ℕ} (hT : ∀ p ∈ T, Nat.Prime p) :
    (∑ L ∈ T.powerset, selbergLocal L) = (∏ p ∈ T, (p : ℝ)) * selbergLocal T := by
  classical
  unfold selbergLocal
  rw [← prod_add_eq_sum_powerset, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hT p hp).two_le
  have hsub : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Subsets `L ⊆ S` whose prime product is at most `R`. -/
def selbergSet (S : Finset ℕ) (R : ℝ) : Finset (Finset ℕ) :=
  S.powerset.filter (fun L : Finset ℕ ↦ ((∏ p ∈ L, p : ℕ) : ℝ) ≤ R)

lemma empty_mem_selbergSet (S : Finset ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∅ ∈ selbergSet S R := by
  simp [selbergSet, hR]

/-- The Selberg bounding sum `S(R) = ∑_{L ⊆ S, ∏_L p ≤ R} g(L)`. -/
def selbergBoundingSum (S : Finset ℕ) (R : ℝ) : ℝ :=
  ∑ L ∈ selbergSet S R, selbergLocal L

lemma one_le_selbergBoundingSum {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {R : ℝ} (hR : 1 ≤ R) :
    1 ≤ selbergBoundingSum S R := by
  classical
  have hempty : ∅ ∈ selbergSet S R := empty_mem_selbergSet S hR
  calc
    (1 : ℝ) = selbergLocal ∅ := selbergLocal_empty.symm
    _ ≤ ∑ L ∈ selbergSet S R, selbergLocal L := by
      refine Finset.single_le_sum (fun L hL ↦ ?_) hempty
      have hLS : L ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hL).1
      exact selbergLocal_nonneg fun p hp ↦ hS p (hLS hp)

lemma selbergBoundingSum_pos {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {R : ℝ} (hR : 1 ≤ R) :
    0 < selbergBoundingSum S R :=
  lt_of_lt_of_le zero_lt_one (one_le_selbergBoundingSum hS hR)

lemma selbergBoundingSum_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {R : ℝ} (hR : 1 ≤ R) :
    selbergBoundingSum S R ≠ 0 :=
  ne_of_gt (selbergBoundingSum_pos hS hR)

/-
### Part 2: Selberg Weights `selbergGamma`, Support, `|γ| ≤ 1`, and Diagonalization
-/

/-- Optimal Selberg linear weight `γ(T)` for `T ⊆ S`. -/
def selbergGamma (S : Finset ℕ) (R : ℝ) (T : Finset ℕ) : ℝ :=
  if T ⊆ S then
    (∏ p ∈ T, (p : ℝ)) * (-1 : ℝ) ^ T.card * (selbergBoundingSum S R)⁻¹ *
      ∑ K ∈ selbergSet S R, if T ⊆ K then selbergLocal K else 0
  else 0

lemma selbergGamma_empty {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {R : ℝ} (hR : 1 ≤ R) :
    selbergGamma S R ∅ = 1 := by
  unfold selbergGamma
  have hsub : (∅ : Finset ℕ) ⊆ S := Finset.empty_subset S
  rw [if_pos hsub, Finset.prod_empty, Finset.card_empty, pow_zero, one_mul, one_mul]
  have hcongr : (∑ K ∈ selbergSet S R, if ∅ ⊆ K then selbergLocal K else 0) =
      selbergBoundingSum S R := by
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp
  rw [hcongr]
  exact inv_mul_cancel₀ (selbergBoundingSum_ne_zero hS hR)

lemma prod_nat_mono_of_subset {A B : Finset ℕ} (hAB : A ⊆ B)
    (hB : ∀ p ∈ B, 1 ≤ p) :
    ∏ p ∈ A, p ≤ ∏ p ∈ B, p := by
  classical
  have hsplit : ∏ p ∈ B, p = (∏ p ∈ A, p) * ∏ p ∈ B \ A, p := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hAB]
  rw [hsplit]
  refine Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp ↦ ?_)
  exact hB p (Finset.sdiff_subset hp)

lemma selbergGamma_eq_zero_of_gt {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (R : ℝ) {T : Finset ℕ} (hT : R < ((∏ p ∈ T, p : ℕ) : ℝ)) :
    selbergGamma S R T = 0 := by
  unfold selbergGamma
  split_ifs with hTS
  · suffices h0 : (∑ K ∈ selbergSet S R, if T ⊆ K then selbergLocal K else 0) = 0 by
      rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    rw [ite_eq_right_iff]
    intro hTK
    have hKmem := Finset.mem_filter.mp hK
    have hKS : K ⊆ S := Finset.mem_powerset.mp hKmem.1
    have hle : ∏ p ∈ T, p ≤ ∏ p ∈ K, p :=
      prod_nat_mono_of_subset hTK fun p hp ↦ (hS p (hKS hp)).one_le
    have hleR : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ ((∏ p ∈ K, p : ℕ) : ℝ) := by exact_mod_cast hle
    linarith [hKmem.2]
  · rfl

private lemma sum_subset_selbergSet_eq (S : Finset ℕ) (R : ℝ) {T : Finset ℕ} :
    (∑ K ∈ selbergSet S R, if T ⊆ K then selbergLocal K else 0) =
      selbergLocal T *
        ∑ M ∈ (S \ T).powerset, if T ∪ M ∈ selbergSet S R then selbergLocal M else 0 := by
  classical
  rw [Finset.mul_sum]
  simp_rw [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun K _ ↦ K \ T) ?_ ?_ ?_ ?_
  · intro K hK
    rcases Finset.mem_filter.mp hK with ⟨hKR, hTK⟩
    have hKS : K ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hKR).1
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.sdiff_subset_sdiff hKS Finset.Subset.rfl, ?_⟩
    rwa [Finset.union_sdiff_of_subset hTK]
  · intro K₁ hK₁ K₂ hK₂ heq
    have hTK₁ := (Finset.mem_filter.mp hK₁).2
    have hTK₂ := (Finset.mem_filter.mp hK₂).2
    rw [← Finset.union_sdiff_of_subset hTK₁, heq, Finset.union_sdiff_of_subset hTK₂]
  · intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hMP, hTMR⟩
    have hMS : M ⊆ S \ T := Finset.mem_powerset.mp hMP
    have hdisj : Disjoint T M := disjoint_sdiff_self_right.mono_right hMS
    refine ⟨T ∪ M, Finset.mem_filter.mpr ⟨hTMR, Finset.subset_union_left⟩, ?_⟩
    exact Finset.union_sdiff_cancel_left hdisj
  · intro K hK
    have hTK := (Finset.mem_filter.mp hK).2
    have hdisj : Disjoint T (K \ T) := disjoint_sdiff_self_right
    have h := selbergLocal_union hdisj
    rwa [Finset.union_sdiff_of_subset hTK] at h

theorem abs_selbergGamma_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {R : ℝ} (hR : 1 ≤ R) (T : Finset ℕ) :
    |selbergGamma S R T| ≤ 1 := by
  classical
  unfold selbergGamma
  split_ifs with hTS
  · have hTprime : ∀ p ∈ T, Nat.Prime p := fun p hp ↦ hS p (hTS hp)
    have hprod_pos : 0 < ∏ p ∈ T, (p : ℝ) :=
      Finset.prod_pos fun p hp ↦ by exact_mod_cast (hTprime p hp).pos
    have hSpos : 0 < selbergBoundingSum S R := selbergBoundingSum_pos hS hR
    have hsum_nonneg : 0 ≤ ∑ K ∈ selbergSet S R, if T ⊆ K then selbergLocal K else 0 := by
      refine Finset.sum_nonneg fun K hK ↦ ?_
      split_ifs
      · have hKS : K ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
        exact selbergLocal_nonneg fun p hp ↦ hS p (hKS hp)
      · exact le_rfl
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hprod_pos, abs_pow, abs_neg, abs_one, one_pow,
      mul_one, abs_inv, abs_of_pos hSpos, abs_of_nonneg hsum_nonneg]
    suffices hle : (∏ p ∈ T, (p : ℝ)) *
        (∑ K ∈ selbergSet S R, if T ⊆ K then selbergLocal K else 0) ≤ selbergBoundingSum S R by
      calc
        (∏ p ∈ T, (p : ℝ)) * (selbergBoundingSum S R)⁻¹ *
            (∑ K ∈ selbergSet S R, if T ⊆ K then selbergLocal K else 0)
          = ((∏ p ∈ T, (p : ℝ)) *
              (∑ K ∈ selbergSet S R, if T ⊆ K then selbergLocal K else 0)) /
            selbergBoundingSum S R := by ring
        _ ≤ selbergBoundingSum S R / selbergBoundingSum S R := by gcongr
        _ = 1 := div_self (ne_of_gt hSpos)
    rw [sum_subset_selbergSet_eq S R, ← mul_assoc, ← sum_powerset_selbergLocal hTprime,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [← Finset.sum_product']
    let W := (T.powerset ×ˢ (S \ T).powerset).filter
      (fun p : Finset ℕ × Finset ℕ ↦ T ∪ p.2 ∈ selbergSet S R)
    have hterm : (∑ p ∈ T.powerset ×ˢ (S \ T).powerset,
        if T ∪ p.2 ∈ selbergSet S R then selbergLocal p.1 * selbergLocal p.2 else 0) =
        ∑ p ∈ W, selbergLocal (p.1 ∪ p.2) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨L, M⟩ hLM ↦ ?_
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hLM).1 with ⟨hLP, hMP⟩
      have hdisj : Disjoint L M :=
        (disjoint_sdiff_self_right.mono_left (Finset.mem_powerset.mp hLP)).mono_right
          (Finset.mem_powerset.mp hMP)
      exact (selbergLocal_union hdisj).symm
    rw [hterm]
    have hinj : Set.InjOn (fun p : Finset ℕ × Finset ℕ ↦ p.1 ∪ p.2) (W : Set _) := by
      intro ⟨L₁, M₁⟩ h₁ ⟨L₂, M₂⟩ h₂ heq
      dsimp only at heq
      rcases Finset.mem_product.mp (Finset.mem_filter.mp h₁).1 with ⟨hL₁, hM₁⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp h₂).1 with ⟨hL₂, hM₂⟩
      have hLT₁ : L₁ ⊆ T := Finset.mem_powerset.mp hL₁
      have hLT₂ : L₂ ⊆ T := Finset.mem_powerset.mp hL₂
      have hdisj₁ : Disjoint T M₁ :=
        disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hM₁)
      have hdisj₂ : Disjoint T M₂ :=
        disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hM₂)
      have hL_eq : L₁ = L₂ := by
        ext x
        constructor <;> intro hx
        · have hxU : x ∈ L₂ ∪ M₂ := heq ▸ Finset.mem_union_left M₁ hx
          rcases Finset.mem_union.mp hxU with hxL₂ | hxM₂
          · exact hxL₂
          · exact False.elim (Finset.disjoint_left.mp hdisj₂ (hLT₁ hx) hxM₂)
        · have hxU : x ∈ L₁ ∪ M₁ := heq.symm ▸ Finset.mem_union_left M₂ hx
          rcases Finset.mem_union.mp hxU with hxL₁ | hxM₁
          · exact hxL₁
          · exact False.elim (Finset.disjoint_left.mp hdisj₁ (hLT₂ hx) hxM₁)
      have hM_eq : M₁ = M₂ := by
        ext x
        constructor <;> intro hx
        · have hxU : x ∈ L₂ ∪ M₂ := heq ▸ Finset.mem_union_right L₁ hx
          rcases Finset.mem_union.mp hxU with hxL₂ | hxM₂
          · exact False.elim (Finset.disjoint_left.mp hdisj₁ (hLT₂ hxL₂) hx)
          · exact hxM₂
        · have hxU : x ∈ L₁ ∪ M₁ := heq.symm ▸ Finset.mem_union_right L₂ hx
          rcases Finset.mem_union.mp hxU with hxL₁ | hxM₁
          · exact False.elim (Finset.disjoint_left.mp hdisj₂ (hLT₁ hxL₁) hx)
          · exact hxM₁
      exact Prod.ext hL_eq hM_eq
    rw [← Finset.sum_image hinj]
    unfold selbergBoundingSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro U hU
      rcases Finset.mem_image.mp hU with ⟨⟨L, M⟩, hLM, rfl⟩
      rcases Finset.mem_filter.mp hLM with ⟨hprod_mem, hTMR⟩
      rcases Finset.mem_product.mp hprod_mem with ⟨hLP, hMP⟩
      have hLT : L ⊆ T := Finset.mem_powerset.mp hLP
      have hMS : M ⊆ S \ T := Finset.mem_powerset.mp hMP
      have hsub : L ∪ M ⊆ T ∪ M := Finset.union_subset_union_left hLT
      have hTMS : T ∪ M ⊆ S := Finset.union_subset hTS (hMS.trans Finset.sdiff_subset)
      have hle : ∏ q ∈ L ∪ M, q ≤ ∏ q ∈ T ∪ M, q :=
        prod_nat_mono_of_subset hsub fun q hq ↦ (hS q (hTMS hq)).one_le
      have hleR : ((∏ q ∈ L ∪ M, q : ℕ) : ℝ) ≤ R :=
        le_trans (by exact_mod_cast hle) (Finset.mem_filter.mp hTMR).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans hTMS), hleR⟩
    · intro U hU _
      have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      exact selbergLocal_nonneg fun p hp ↦ hS p (hUS hp)
  · simp

private lemma sum_alternating_interval {S L K : Finset ℕ} (hKS : K ⊆ S) :
    (∑ T ∈ S.powerset, if L ⊆ T ∧ T ⊆ K then (-1 : ℝ) ^ T.card else 0) =
      if L = K then (-1 : ℝ) ^ L.card else 0 := by
  classical
  by_cases hLK : L ⊆ K
  · rw [← Finset.sum_filter]
    have hbij : (∑ T ∈ S.powerset.filter (fun T ↦ L ⊆ T ∧ T ⊆ K), (-1 : ℝ) ^ T.card) =
        ∑ E ∈ (K \ L).powerset, (-1 : ℝ) ^ L.card * (-1 : ℝ) ^ E.card := by
      refine Finset.sum_bij (fun T _ ↦ T \ L) ?_ ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨_, _, hTK⟩
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hTK Finset.Subset.rfl)
      · intro T₁ hT₁ T₂ hT₂ heq
        have hLT₁ := (Finset.mem_filter.mp hT₁).2.1
        have hLT₂ := (Finset.mem_filter.mp hT₂).2.1
        rw [← Finset.union_sdiff_of_subset hLT₁, heq, Finset.union_sdiff_of_subset hLT₂]
      · intro E hE
        have hEK : E ⊆ K \ L := Finset.mem_powerset.mp hE
        have hdisj : Disjoint L E := disjoint_sdiff_self_right.mono_right hEK
        have hLEK : L ∪ E ⊆ K := Finset.union_subset hLK (hEK.trans Finset.sdiff_subset)
        refine ⟨L ∪ E, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hLEK.trans hKS), Finset.subset_union_left, hLEK⟩, ?_⟩
        exact Finset.union_sdiff_cancel_left hdisj
      · intro T hT
        have hLT := (Finset.mem_filter.mp hT).2.1
        have hcard : T.card = L.card + (T \ L).card := by
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
            Finset.union_sdiff_of_subset hLT]
        rw [hcard, pow_add]
    rw [hbij, ← Finset.mul_sum]
    have hzero_sum : (∑ E ∈ (K \ L).powerset, (-1 : ℝ) ^ E.card) =
        ∏ _p ∈ (K \ L), ((1 : ℝ) - 1) := by
      have h := prod_one_sub_eq_sum_powerset (K \ L) (fun _ ↦ (1 : ℝ))
      simpa using h.symm
    rw [hzero_sum]
    by_cases heq : L = K
    · subst heq
      simp
    · have hnonempty : (K \ L).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hKL
        exact heq (Finset.Subset.antisymm hLK hKL)
      rcases hnonempty with ⟨x, hx⟩
      rw [if_neg heq, ← Finset.mul_prod_erase _ _ hx]
      ring
  · have hne : L ≠ K := fun h ↦ hLK (h ▸ Finset.Subset.rfl)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun T _ ↦ ?_
    rw [ite_eq_right_iff]
    rintro ⟨hLT, hTK⟩
    exact False.elim (hLK (hLT.trans hTK))

theorem selbergGamma_diagonalisation {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (R : ℝ) {L : Finset ℕ} (hLS : L ⊆ S) :
    (∑ T ∈ S.powerset, if L ⊆ T then selbergGamma S R T / (∏ p ∈ T, (p : ℝ)) else 0) =
      if L ∈ selbergSet S R then
        (-1 : ℝ) ^ L.card * selbergLocal L * (selbergBoundingSum S R)⁻¹
      else 0 := by
  classical
  have hterm : ∀ T ∈ S.powerset,
      (if L ⊆ T then selbergGamma S R T / (∏ p ∈ T, (p : ℝ)) else 0) =
        ∑ K ∈ selbergSet S R,
          if L ⊆ T ∧ T ⊆ K then
            (-1 : ℝ) ^ T.card * selbergLocal K * (selbergBoundingSum S R)⁻¹
          else 0 := by
    intro T hTP
    have hTS : T ⊆ S := Finset.mem_powerset.mp hTP
    have hprod_ne : (∏ p ∈ T, (p : ℝ)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun p hp ↦ by exact_mod_cast (hS p (hTS hp)).pos)
    by_cases hLT : L ⊆ T
    · rw [if_pos hLT]
      unfold selbergGamma
      rw [if_pos hTS]
      have hdiv : (∏ p ∈ T, (p : ℝ)) * (-1 : ℝ) ^ T.card * (selbergBoundingSum S R)⁻¹ *
          (∑ K ∈ selbergSet S R, if T ⊆ K then selbergLocal K else 0) / (∏ p ∈ T, (p : ℝ)) =
          (-1 : ℝ) ^ T.card * (selbergBoundingSum S R)⁻¹ *
            (∑ K ∈ selbergSet S R, if T ⊆ K then selbergLocal K else 0) := by
        field_simp
      rw [hdiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      by_cases hTK : T ⊆ K
      · simp [hLT, hTK]
        ring
      · simp [hTK]
    · simp [hLT]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hswap : ∀ K ∈ selbergSet S R,
      (∑ T ∈ S.powerset,
        if L ⊆ T ∧ T ⊆ K then
          (-1 : ℝ) ^ T.card * selbergLocal K * (selbergBoundingSum S R)⁻¹
        else 0) =
        if K = L then (-1 : ℝ) ^ L.card * selbergLocal L * (selbergBoundingSum S R)⁻¹ else 0 := by
    intro K hKR
    have hKS : K ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hKR).1
    have hpull : (∑ T ∈ S.powerset,
        if L ⊆ T ∧ T ⊆ K then
          (-1 : ℝ) ^ T.card * selbergLocal K * (selbergBoundingSum S R)⁻¹
        else 0) =
        (∑ T ∈ S.powerset, if L ⊆ T ∧ T ⊆ K then (-1 : ℝ) ^ T.card else 0) *
          (selbergLocal K * (selbergBoundingSum S R)⁻¹) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      split_ifs <;> ring
    rw [hpull, sum_alternating_interval hKS]
    by_cases hKL : L = K
    · subst hKL
      simp [mul_assoc]
    · have hne : K ≠ L := fun h ↦ hKL h.symm
      simp [hKL, hne]
  rw [Finset.sum_congr rfl hswap]
  by_cases hLR : L ∈ selbergSet S R
  · rw [if_pos hLR, Finset.sum_ite_eq' (selbergSet S R) L]
    simp [hLR]
  · rw [if_neg hLR]
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    rw [if_neg]
    rintro rfl
    exact hLR hK

/-
### Part 3: Expanded `Λ²` Coefficients `selbergMuPlus` and Main Sum `S⁻¹`
-/

/-- Expanded Selberg `Λ²` divisor-subset coefficients `μ⁺(U)`. -/
def selbergMuPlus (S : Finset ℕ) (R : ℝ) (U : Finset ℕ) : ℝ :=
  if U ⊆ S then
    ∑ T₁ ∈ U.powerset, ∑ T₂ ∈ U.powerset,
      if T₁ ∪ T₂ = U then selbergGamma S R T₁ * selbergGamma S R T₂ else 0
  else 0

theorem selbergMuPlus_eq_zero_of_gt {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {R : ℝ} (hR : 1 ≤ R) {U : Finset ℕ} (hU : R ^ 2 < ((∏ p ∈ U, p : ℕ) : ℝ)) :
    selbergMuPlus S R U = 0 := by
  classical
  unfold selbergMuPlus
  split_ifs with hUS
  · refine Finset.sum_eq_zero fun T₁ _ ↦ Finset.sum_eq_zero fun T₂ _ ↦ ?_
    split_ifs with hunion
    · subst hunion
      by_cases h₁ : R < ((∏ p ∈ T₁, p : ℕ) : ℝ)
      · rw [selbergGamma_eq_zero_of_gt hS R h₁, zero_mul]
      · by_cases h₂ : R < ((∏ p ∈ T₂, p : ℕ) : ℝ)
        · rw [selbergGamma_eq_zero_of_gt hS R h₂, mul_zero]
        · push Not at h₁ h₂
          have hp_pos : ∀ p ∈ T₁ ∩ T₂, 1 ≤ p :=
            fun p hp ↦ (hS p (hUS (Finset.mem_union_left _ (Finset.mem_inter.mp hp).1))).one_le
          have hunion_le : ∏ p ∈ T₁ ∪ T₂, p ≤ (∏ p ∈ T₁, p) * (∏ p ∈ T₂, p) := by
            have hid := Finset.prod_union_inter (s₁ := T₁) (s₂ := T₂) (f := fun p ↦ p)
            rw [← hid]
            exact Nat.le_mul_of_pos_right _ (Finset.prod_pos hp_pos)
          have hreal_le : ((∏ p ∈ T₁ ∪ T₂, p : ℕ) : ℝ) ≤
              ((∏ p ∈ T₁, p : ℕ) : ℝ) * ((∏ p ∈ T₂, p : ℕ) : ℝ) := by
            exact_mod_cast hunion_le
          have hR0 : 0 ≤ R := by linarith
          have hprod_R2 : ((∏ p ∈ T₁, p : ℕ) : ℝ) * ((∏ p ∈ T₂, p : ℕ) : ℝ) ≤ R ^ 2 := by
            nlinarith [Finset.prod_nonneg (s := T₁) (fun p _ ↦ Nat.cast_nonneg (α := ℝ) p)]
          linarith
    · rfl
  · rfl

theorem abs_selbergMuPlus_le {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {R : ℝ} (hR : 1 ≤ R) (U : Finset ℕ) :
    |selbergMuPlus S R U| ≤ (4 : ℝ) ^ U.card := by
  classical
  unfold selbergMuPlus
  split_ifs with hUS
  · calc
      |∑ T₁ ∈ U.powerset, ∑ T₂ ∈ U.powerset,
          if T₁ ∪ T₂ = U then selbergGamma S R T₁ * selbergGamma S R T₂ else 0|
        ≤ ∑ T₁ ∈ U.powerset, ∑ T₂ ∈ U.powerset, (1 : ℝ) := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun T₁ _ ↦ ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun T₂ _ ↦ ?_)
          split_ifs
          · rw [abs_mul]
            exact mul_le_one₀ (abs_selbergGamma_le_one hS hR T₁) (abs_nonneg _)
              (abs_selbergGamma_le_one hS hR T₂)
          · norm_num
      _ = (U.powerset.card : ℝ) * (U.powerset.card : ℝ) := by simp
      _ = (4 : ℝ) ^ U.card := by
          rw [Finset.card_powerset]
          push_cast
          rw [← mul_pow]
          norm_num
  · rw [abs_zero]
    positivity

theorem sum_abs_selbergMuPlus_div_prod_le {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {R : ℝ} (hR : 1 ≤ R) :
    (∑ U ∈ S.powerset, |selbergMuPlus S R U| / (∏ p ∈ U, (p : ℝ))) ≤
      ∏ p ∈ S, (1 + 4 / (p : ℝ)) := by
  classical
  rw [prod_add_eq_sum_powerset]
  refine Finset.sum_le_sum fun U hUP ↦ ?_
  have hUS : U ⊆ S := Finset.mem_powerset.mp hUP
  have hprod_pos : 0 < ∏ p ∈ U, (p : ℝ) :=
    Finset.prod_pos fun p hp ↦ by exact_mod_cast (hS p (hUS hp)).pos
  have hpow : (∏ p ∈ U, 4 / (p : ℝ)) = (4 : ℝ) ^ U.card / (∏ p ∈ U, (p : ℝ)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
  rw [hpow]
  exact div_le_div_of_nonneg_right (abs_selbergMuPlus_le hS hR U) (le_of_lt hprod_pos)

theorem sum_selbergMuPlus_div_prod {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {R : ℝ} (hR : 1 ≤ R) :
    (∑ U ∈ S.powerset, selbergMuPlus S R U / (∏ p ∈ U, (p : ℝ))) =
      (selbergBoundingSum S R)⁻¹ := by
  classical
  have hstep1 : (∑ U ∈ S.powerset, selbergMuPlus S R U / (∏ p ∈ U, (p : ℝ))) =
      ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
        selbergGamma S R T₁ * selbergGamma S R T₂ / (∏ p ∈ T₁ ∪ T₂, (p : ℝ)) := by
    have hU : ∀ U ∈ S.powerset,
        selbergMuPlus S R U / (∏ p ∈ U, (p : ℝ)) =
          ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
            if T₁ ∪ T₂ = U then
              selbergGamma S R T₁ * selbergGamma S R T₂ / (∏ p ∈ U, (p : ℝ))
            else 0 := by
      intro U hUP
      have hUS : U ⊆ S := Finset.mem_powerset.mp hUP
      unfold selbergMuPlus
      rw [if_pos hUS, Finset.sum_div]
      simp_rw [Finset.sum_div, ite_div, zero_div]
      rw [← Finset.sum_subset (Finset.powerset_mono.mpr hUS)]
      · refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
        rw [← Finset.sum_subset (Finset.powerset_mono.mpr hUS)]
        intro T₂ _ hT₂U
        rw [if_neg]
        intro hunion
        exact hT₂U (Finset.mem_powerset.mpr (hunion ▸ Finset.subset_union_right))
      · intro T₁ _ hT₁U
        refine Finset.sum_eq_zero fun T₂ _ ↦ ?_
        rw [if_neg]
        intro hunion
        exact hT₁U (Finset.mem_powerset.mpr (hunion ▸ Finset.subset_union_left))
    rw [Finset.sum_congr rfl hU, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T₁ hT₁ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T₂ hT₂ ↦ ?_
    have hunion_mem : T₁ ∪ T₂ ∈ S.powerset :=
      Finset.mem_powerset.mpr (Finset.union_subset
        (Finset.mem_powerset.mp hT₁) (Finset.mem_powerset.mp hT₂))
    rw [Finset.sum_ite_eq (S.powerset) (T₁ ∪ T₂)
      (fun U ↦ selbergGamma S R T₁ * selbergGamma S R T₂ / (∏ p ∈ U, (p : ℝ)))]
    simp [hunion_mem]
  rw [hstep1]
  have hstep2 : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset,
      selbergGamma S R T₁ * selbergGamma S R T₂ / (∏ p ∈ T₁ ∪ T₂, (p : ℝ)) =
        ∑ L ∈ S.powerset,
          if L ⊆ T₁ ∧ L ⊆ T₂ then
            (selbergLocal L)⁻¹ *
              (selbergGamma S R T₁ / (∏ p ∈ T₁, (p : ℝ))) *
              (selbergGamma S R T₂ / (∏ p ∈ T₂, (p : ℝ)))
          else 0 := by
    intro T₁ hT₁ T₂ hT₂
    have hT₁S : T₁ ⊆ S := Finset.mem_powerset.mp hT₁
    have hT₂S : T₂ ⊆ S := Finset.mem_powerset.mp hT₂
    have hp₁ : (∏ p ∈ T₁, (p : ℝ)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun p hp ↦ by exact_mod_cast (hS p (hT₁S hp)).pos)
    have hp₂ : (∏ p ∈ T₂, (p : ℝ)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun p hp ↦ by exact_mod_cast (hS p (hT₂S hp)).pos)
    have hpU : (∏ p ∈ T₁ ∪ T₂, (p : ℝ)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun p hp ↦ by
        exact_mod_cast (hS p ((Finset.union_subset hT₁S hT₂S) hp)).pos)
    have hunion_inter : (∏ p ∈ T₁ ∪ T₂, (p : ℝ)) * (∏ p ∈ T₁ ∩ T₂, (p : ℝ)) =
        (∏ p ∈ T₁, (p : ℝ)) * (∏ p ∈ T₂, (p : ℝ)) := Finset.prod_union_inter
    have hdiv_eq : selbergGamma S R T₁ * selbergGamma S R T₂ / (∏ p ∈ T₁ ∪ T₂, (p : ℝ)) =
        (∏ p ∈ T₁ ∩ T₂, (p : ℝ)) *
          ((selbergGamma S R T₁ / (∏ p ∈ T₁, (p : ℝ))) *
            (selbergGamma S R T₂ / (∏ p ∈ T₂, (p : ℝ)))) := by
      field_simp
      linear_combination selbergGamma S R T₁ * selbergGamma S R T₂ * hunion_inter.symm
    rw [hdiv_eq, ← sum_powerset_inv_selbergLocal (T₁ ∩ T₂), Finset.sum_mul]
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.inter_subset_left.trans hT₁S))]
    · refine Finset.sum_congr rfl fun L hL ↦ ?_
      have hsub := Finset.subset_inter_iff.mp (Finset.mem_powerset.mp hL)
      rw [if_pos hsub]
      ring
    · intro L _ hLnot
      rw [if_neg]
      intro hsub
      exact hLnot (Finset.mem_powerset.mpr (Finset.subset_inter hsub.1 hsub.2))
  have hsum_step2 :
      (∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
        selbergGamma S R T₁ * selbergGamma S R T₂ / (∏ p ∈ T₁ ∪ T₂, (p : ℝ))) =
      ∑ L ∈ S.powerset, (selbergLocal L)⁻¹ *
        (∑ T ∈ S.powerset, if L ⊆ T then selbergGamma S R T / (∏ p ∈ T, (p : ℝ)) else 0) ^ 2 := by
    trans (∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset, ∑ L ∈ S.powerset,
        if L ⊆ T₁ ∧ L ⊆ T₂ then
          (selbergLocal L)⁻¹ *
            (selbergGamma S R T₁ / (∏ p ∈ T₁, (p : ℝ))) *
            (selbergGamma S R T₂ / (∏ p ∈ T₂, (p : ℝ)))
        else 0)
    · refine Finset.sum_congr rfl fun T₁ hT₁ ↦ Finset.sum_congr rfl fun T₂ hT₂ ↦ ?_
      exact hstep2 T₁ hT₁ T₂ hT₂
    · trans (∑ T₁ ∈ S.powerset, ∑ L ∈ S.powerset, ∑ T₂ ∈ S.powerset,
          if L ⊆ T₁ ∧ L ⊆ T₂ then
            (selbergLocal L)⁻¹ *
              (selbergGamma S R T₁ / (∏ p ∈ T₁, (p : ℝ))) *
              (selbergGamma S R T₂ / (∏ p ∈ T₂, (p : ℝ)))
          else 0)
      · refine Finset.sum_congr rfl fun T₁ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
        by_cases h1 : L ⊆ T₁ <;> by_cases h2 : L ⊆ T₂ <;> simp [h1, h2, mul_assoc]
  rw [hsum_step2]
  have hdiag : ∀ L ∈ S.powerset,
      (selbergLocal L)⁻¹ *
        (∑ T ∈ S.powerset, if L ⊆ T then selbergGamma S R T / (∏ p ∈ T, (p : ℝ)) else 0) ^ 2 =
      if L ∈ selbergSet S R then selbergLocal L * (selbergBoundingSum S R)⁻¹ ^ 2 else 0 := by
    intro L hLP
    have hLS : L ⊆ S := Finset.mem_powerset.mp hLP
    rw [selbergGamma_diagonalisation hS R hLS]
    split_ifs with hLR
    · have hLprime : ∀ p ∈ L, Nat.Prime p := fun p hp ↦ hS p (hLS hp)
      have hne : selbergLocal L ≠ 0 := selbergLocal_ne_zero hLprime
      have hsign : ((-1 : ℝ) ^ L.card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc
        (selbergLocal L)⁻¹ * ((-1 : ℝ) ^ L.card * selbergLocal L * (selbergBoundingSum S R)⁻¹) ^ 2
          = ((-1 : ℝ) ^ L.card) ^ 2 * ((selbergLocal L)⁻¹ * selbergLocal L) *
              selbergLocal L * (selbergBoundingSum S R)⁻¹ ^ 2 := by ring
        _ = selbergLocal L * (selbergBoundingSum S R)⁻¹ ^ 2 := by
          rw [hsign, inv_mul_cancel₀ hne, one_mul, one_mul]
    · simp
  rw [Finset.sum_congr rfl hdiag, ← Finset.sum_filter]
  have hfilter : S.powerset.filter (fun L ↦ L ∈ selbergSet S R) = selbergSet S R := by
    ext L
    simp only [Finset.mem_filter, selbergSet]
    tauto
  rw [hfilter, ← Finset.sum_mul]
  change selbergBoundingSum S R * (selbergBoundingSum S R)⁻¹ ^ 2 = (selbergBoundingSum S R)⁻¹
  have hSno := selbergBoundingSum_ne_zero hS hR
  rw [sq, ← mul_assoc, mul_inv_cancel₀ hSno, one_mul]

/-
### Part 4: Pointwise Nonnegative 1D & 2D Selberg Sifting Weights
-/

/-- Pointwise Selberg upper-bound weight `W⁺(n) = (∑_{T ⊆ S, ∏_T p ∣ n} γ(T))² ≥ 0`. -/
def selbergWeight (S : Finset ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  (∑ T ∈ S.powerset, if (∏ p ∈ T, p) ∣ n then selbergGamma S R T else 0) ^ 2

lemma selbergWeight_nonneg (S : Finset ℕ) (R : ℝ) (n : ℕ) :
    0 ≤ selbergWeight S R n :=
  sq_nonneg _

lemma selbergWeight_eq_one_of_forall_not_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {R : ℝ} (hR : 1 ≤ R) {n : ℕ} (hn : ∀ p ∈ S, ¬ p ∣ n) :
    selbergWeight S R n = 1 := by
  classical
  unfold selbergWeight
  rw [Finset.sum_eq_single ∅]
  · simp [selbergGamma_empty hS hR]
  · intro T hTP hTne
    rcases Finset.nonempty_iff_ne_empty.mpr hTne with ⟨p, hpT⟩
    have hpS : p ∈ S := (Finset.mem_powerset.mp hTP) hpT
    rw [if_neg]
    intro hdvd
    exact hn p hpS (dvd_trans (Finset.dvd_prod_of_mem _ hpT) hdvd)
  · simp

theorem indicator_le_selbergWeight {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    (if ∀ p ∈ S, ¬ p ∣ n then (1 : ℝ) else 0) ≤ selbergWeight S R n := by
  split_ifs with hn
  · rw [selbergWeight_eq_one_of_forall_not_dvd hS hR hn]
  · exact selbergWeight_nonneg S R n

theorem mul_indicator_le_mul_selbergWeight {S₁ S₂ : Finset ℕ}
    (hS₁ : ∀ p ∈ S₁, Nat.Prime p) (hS₂ : ∀ p ∈ S₂, Nat.Prime p)
    {R₁ R₂ : ℝ} (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) {f₁ f₂ : ℝ} (_hf₁ : 0 ≤ f₁) (hf₂ : 0 ≤ f₂)
    (n m : ℕ)
    (hb₁ : f₁ ≤ if ∀ p ∈ S₁, ¬ p ∣ n then (1 : ℝ) else 0)
    (hb₂ : f₂ ≤ if ∀ p ∈ S₂, ¬ p ∣ m then (1 : ℝ) else 0) :
    f₁ * f₂ ≤ selbergWeight S₁ R₁ n * selbergWeight S₂ R₂ m :=
  mul_le_mul (hb₁.trans (indicator_le_selbergWeight hS₁ hR₁ n))
    (hb₂.trans (indicator_le_selbergWeight hS₂ hR₂ m)) hf₂ (selbergWeight_nonneg S₁ R₁ n)

theorem selbergWeight_eq_sum_muPlus {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (R : ℝ) (n : ℕ) :
    selbergWeight S R n =
      ∑ U ∈ S.powerset, if (∏ p ∈ U, p) ∣ n then selbergMuPlus S R U else 0 := by
  classical
  unfold selbergWeight
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hdvd_union : ∀ T₁ ∈ S.powerset, ∀ T₂ ∈ S.powerset,
      (((∏ p ∈ T₁, p) ∣ n) ∧ ((∏ p ∈ T₂, p) ∣ n)) ↔ (∏ p ∈ T₁ ∪ T₂, p) ∣ n := by
    intro T₁ hT₁ T₂ hT₂
    have h₁ : ∀ p ∈ T₁, Nat.Prime p := fun p hp ↦ hS p ((Finset.mem_powerset.mp hT₁) hp)
    have h₂ : ∀ p ∈ T₂, Nat.Prime p := fun p hp ↦ hS p ((Finset.mem_powerset.mp hT₂) hp)
    have h₁₂ : ∀ p ∈ T₁ ∪ T₂, Nat.Prime p := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact h₁ p hp
      · exact h₂ p hp
    rw [prod_primes_dvd_iff h₁, prod_primes_dvd_iff h₂, prod_primes_dvd_iff h₁₂]
    constructor
    · intro ⟨ha, hb⟩ p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ha p hp
      · exact hb p hp
    · intro hab
      exact ⟨fun p hp ↦ hab p (Finset.mem_union_left _ hp),
        fun p hp ↦ hab p (Finset.mem_union_right _ hp)⟩
  symm
  have hU : ∀ U ∈ S.powerset,
      (if (∏ p ∈ U, p) ∣ n then selbergMuPlus S R U else 0) =
        ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
          if T₁ ∪ T₂ = U then
            (if (∏ p ∈ T₁, p) ∣ n then selbergGamma S R T₁ else 0) *
              (if (∏ p ∈ T₂, p) ∣ n then selbergGamma S R T₂ else 0)
          else 0 := by
    intro U hUP
    have hUS : U ⊆ S := Finset.mem_powerset.mp hUP
    unfold selbergMuPlus
    rw [if_pos hUS]
    have hsub1 : (∑ T₁ ∈ U.powerset, ∑ T₂ ∈ U.powerset,
        if T₁ ∪ T₂ = U then selbergGamma S R T₁ * selbergGamma S R T₂ else 0) =
        ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
          if T₁ ∪ T₂ = U then selbergGamma S R T₁ * selbergGamma S R T₂ else 0 := by
      rw [← Finset.sum_subset (Finset.powerset_mono.mpr hUS)]
      · refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
        rw [← Finset.sum_subset (Finset.powerset_mono.mpr hUS)]
        intro T₂ _ hT₂U
        rw [if_neg]
        intro hunion
        exact hT₂U (Finset.mem_powerset.mpr (hunion ▸ Finset.subset_union_right))
      · intro T₁ _ hT₁U
        refine Finset.sum_eq_zero fun T₂ _ ↦ ?_
        rw [if_neg]
        intro hunion
        exact hT₁U (Finset.mem_powerset.mpr (hunion ▸ Finset.subset_union_left))
    rw [hsub1]
    by_cases hdU : (∏ p ∈ U, p) ∣ n
    · rw [if_pos hdU]
      refine Finset.sum_congr rfl fun T₁ hT₁ ↦ Finset.sum_congr rfl fun T₂ hT₂ ↦ ?_
      by_cases hunion : T₁ ∪ T₂ = U
      · subst hunion
        rcases (hdvd_union T₁ hT₁ T₂ hT₂).mpr hdU with ⟨hd₁, hd₂⟩
        simp [hd₁, hd₂]
      · simp [hunion]
    · rw [if_neg hdU]
      symm
      refine Finset.sum_eq_zero fun T₁ hT₁ ↦ Finset.sum_eq_zero fun T₂ hT₂ ↦ ?_
      by_cases hunion : T₁ ∪ T₂ = U
      · subst hunion
        by_cases hd₁ : (∏ p ∈ T₁, p) ∣ n
        · have hd₂ : ¬ (∏ p ∈ T₂, p) ∣ n :=
            fun hd₂ ↦ hdU ((hdvd_union T₁ hT₁ T₂ hT₂).mp ⟨hd₁, hd₂⟩)
          simp [hd₁, hd₂]
        · simp [hd₁]
      · simp [hunion]
  rw [Finset.sum_congr rfl hU, Finset.sum_comm]
  refine Finset.sum_congr rfl fun T₁ hT₁ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T₂ hT₂ ↦ ?_
  have hunion_mem : T₁ ∪ T₂ ∈ S.powerset :=
    Finset.mem_powerset.mpr (Finset.union_subset
      (Finset.mem_powerset.mp hT₁) (Finset.mem_powerset.mp hT₂))
  rw [Finset.sum_ite_eq S.powerset (T₁ ∪ T₂)]
  simp [hunion_mem]

/-
### Part 5: Elementary Harmonic Lower Bound `Real.log R ≤ selbergBoundingSum`
-/

lemma log_le_harmonic_floor {R : ℝ} (hR : 1 ≤ R) :
    Real.log R ≤ ∑ m ∈ Finset.Icc 1 ⌊R⌋₊, 1 / (m : ℝ) := by
  have hstep : ∀ m ∈ Finset.Ico 1 (⌊R⌋₊ + 1),
      Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ 1 / (m : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hsucc_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hsucc_pos hm_pos)
    rw [Real.log_div (ne_of_gt hsucc_pos) (ne_of_gt hm_pos)] at hlog
    have hsub : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
      push_cast
      field_simp
      ring
    linarith
  have hsum := Finset.sum_le_sum hstep
  have hfloor_pos : 1 ≤ ⌊R⌋₊ + 1 := Nat.succ_le_succ (Nat.zero_le _)
  rw [Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) hfloor_pos] at hsum
  have hIco : Finset.Ico 1 (⌊R⌋₊ + 1) = Finset.Icc 1 ⌊R⌋₊ := by
    ext m
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [hIco] at hsum
  simp only [Nat.cast_one, Real.log_one, sub_zero] at hsum
  have hR_pos : 0 < R := by linarith
  have hR_lt : R ≤ ((⌊R⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one R)
  exact le_trans (Real.log_le_log hR_pos hR_lt) hsum

private lemma geom_sum_inv_prime_eq {p : ℕ} (hp : Nat.Prime p) (N : ℕ) :
    ((p : ℝ) - 1) * (∑ k ∈ Finset.Icc 1 N, (1 / (p : ℝ)) ^ k) =
      1 - (1 / (p : ℝ)) ^ N := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, pow_succ]
    field_simp
    ring

private lemma geom_sum_inv_prime_le {p : ℕ} (hp : Nat.Prime p) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, (1 / (p : ℝ)) ^ k) ≤ 1 / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hsub_pos : 0 < (p : ℝ) - 1 := by linarith
  have hpow_nonneg : 0 ≤ (1 / (p : ℝ)) ^ N := by positivity
  have hid := geom_sum_inv_prime_eq hp N
  have hle : ((p : ℝ) - 1) * (∑ k ∈ Finset.Icc 1 N, (1 / (p : ℝ)) ^ k) ≤ 1 := by linarith
  exact (le_div_iff₀' hsub_pos).mpr hle

lemma sum_inv_primeFactors_eq_le_selbergLocal (T : Finset ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p) (N : ℕ) :
    (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ ↦ m.primeFactors = T), 1 / (m : ℝ)) ≤
      selbergLocal T := by
  classical
  induction T using Finset.induction with
  | empty =>
    rw [selbergLocal_empty]
    have hsub : (Finset.Icc 1 N).filter (fun m : ℕ ↦ m.primeFactors = ∅) ⊆ {1} := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmIcc, hmPF⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmIcc).1
      rw [Finset.mem_singleton]
      by_contra hne
      have hm2 : 2 ≤ m := by omega
      rcases Nat.exists_prime_and_dvd (by omega : m ≠ 1) with ⟨p, hp, hpm⟩
      have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
      rw [hmPF] at hp_mem
      exact Finset.notMem_empty p hp_mem
    calc
      (∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ ↦ m.primeFactors = ∅), 1 / (m : ℝ))
        ≤ ∑ m ∈ ({1} : Finset ℕ), 1 / (m : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ by positivity
      _ = 1 := by simp
  | @insert p T' hp_not_mem ih =>
    have hp : Nat.Prime p := hT p (Finset.mem_insert_self p T')
    have hT' : ∀ q ∈ T', Nat.Prime q := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    let A := (Finset.Icc 1 N).filter (fun m : ℕ ↦ m.primeFactors = insert p T')
    let B := Finset.Icc 1 N ×ˢ ((Finset.Icc 1 N).filter (fun m' : ℕ ↦ m'.primeFactors = T'))
    let φ : ℕ → ℕ × ℕ := fun m ↦ (m.factorization p, ordCompl[p] m)
    have hval : ∀ m ∈ A,
        1 / (m : ℝ) = (1 / (p : ℝ)) ^ (φ m).1 * (1 / ((φ m).2 : ℝ)) := by
      intro m _
      have hdecomp : p ^ (m.factorization p) * ordCompl[p] m = m :=
        Nat.ordProj_mul_ordCompl_eq_self m p
      have hcast : ((p : ℝ) ^ (m.factorization p)) * ((ordCompl[p] m : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast hdecomp
      dsimp only [φ]
      rw [← hcast, one_div_pow]
      ring
    have hinj : Set.InjOn φ (A : Set ℕ) := by
      intro m₁ _ m₂ _ heq
      have h1 : m₁.factorization p = m₂.factorization p := congrArg Prod.fst heq
      have h2 : ordCompl[p] m₁ = ordCompl[p] m₂ := congrArg Prod.snd heq
      calc
        m₁ = p ^ (m₁.factorization p) * ordCompl[p] m₁ :=
          (Nat.ordProj_mul_ordCompl_eq_self m₁ p).symm
        _ = p ^ (m₂.factorization p) * ordCompl[p] m₂ := by rw [h2, h1]
        _ = m₂ := Nat.ordProj_mul_ordCompl_eq_self m₂ p
    have hmaps : A.image φ ⊆ B := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hmA, rfl⟩
      rcases Finset.mem_filter.mp hmA with ⟨hmIcc, hmPF⟩
      rcases Finset.mem_Icc.mp hmIcc with ⟨hm1, hmN⟩
      have hm0 : m ≠ 0 := by omega
      have hpm_mem : p ∈ m.primeFactors := by
        rw [hmPF]
        exact Finset.mem_insert_self p T'
      have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hpm_mem
      have hk1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hpm
      have hkN : m.factorization p ≤ N := le_trans (le_of_lt (Nat.factorization_lt p hm0)) hmN
      have hc1 : 1 ≤ ordCompl[p] m := Nat.ordCompl_pos p hm0
      have hcN : ordCompl[p] m ≤ N := le_trans (Nat.ordCompl_le m p) hmN
      have hcPF : (ordCompl[p] m).primeFactors = T' := by
        rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase,
          Nat.support_factorization, hmPF, Finset.erase_insert hp_not_mem]
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk1, hkN⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hcN⟩, hcPF⟩⟩
    calc
      (∑ m ∈ A, 1 / (m : ℝ))
        = ∑ m ∈ A, (1 / (p : ℝ)) ^ (φ m).1 * (1 / ((φ m).2 : ℝ)) :=
          Finset.sum_congr rfl hval
      _ = ∑ x ∈ A.image φ, (1 / (p : ℝ)) ^ x.1 * (1 / (x.2 : ℝ)) :=
          (Finset.sum_image (f := fun x : ℕ × ℕ ↦ (1 / (p : ℝ)) ^ x.1 * (1 / (x.2 : ℝ))) hinj).symm
      _ ≤ ∑ x ∈ B, (1 / (p : ℝ)) ^ x.1 * (1 / (x.2 : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hmaps fun x _ _ ↦ by positivity
      _ = (∑ k ∈ Finset.Icc 1 N, (1 / (p : ℝ)) ^ k) *
            (∑ m' ∈ (Finset.Icc 1 N).filter (fun m' : ℕ ↦ m'.primeFactors = T'), 1 / (m' : ℝ)) := by
          dsimp only [B]
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only
          exact (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / ((p : ℝ) - 1)) * selbergLocal T' := by
          refine mul_le_mul (geom_sum_inv_prime_le hp N) (ih hT') ?_ ?_
          · exact Finset.sum_nonneg fun m' _ ↦ by positivity
          · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
            have hsub : 0 < (p : ℝ) - 1 := by linarith
            exact le_of_lt (one_div_pos.mpr hsub)
      _ = selbergLocal (insert p T') := by
          unfold selbergLocal
          rw [Finset.prod_insert hp_not_mem]

theorem log_le_selbergBoundingSum {R : ℝ} (hR : 1 ≤ R) :
    Real.log R ≤ selbergBoundingSum ((Finset.Icc 2 ⌊R⌋₊).filter Nat.Prime) R := by
  classical
  let N := ⌊R⌋₊
  let S := (Finset.Icc 2 N).filter Nat.Prime
  have hmaps : ∀ m ∈ Finset.Icc 1 N, m.primeFactors ∈ selbergSet S R := by
    intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmN⟩
    have hsubS : m.primeFactors ⊆ S := by
      intro p hp
      have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hp_le : p ≤ N := le_trans (Nat.le_of_mem_primeFactors hp) hmN
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le⟩, hp_prime⟩
    have hprod_le_m : ∏ p ∈ m.primeFactors, p ≤ m :=
      Nat.le_of_dvd hm1 (Nat.prod_primeFactors_dvd m)
    have hN_le_R : (N : ℝ) ≤ R := Nat.floor_le (by linarith)
    have hprod_le_R : ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) ≤ R :=
      le_trans (by exact_mod_cast le_trans hprod_le_m hmN) hN_le_R
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubS, hprod_le_R⟩
  calc
    Real.log R ≤ ∑ m ∈ Finset.Icc 1 N, 1 / (m : ℝ) := log_le_harmonic_floor hR
    _ = ∑ T ∈ selbergSet S R,
          ∑ m ∈ (Finset.Icc 1 N).filter (fun m : ℕ ↦ m.primeFactors = T), 1 / (m : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ T ∈ selbergSet S R, selbergLocal T := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        have hTS : T ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        exact sum_inv_primeFactors_eq_le_selbergLocal T
          (fun p hp ↦ (Finset.mem_filter.mp (hTS hp)).2) N
    _ = selbergBoundingSum S R := rfl

end

end Erdos972
