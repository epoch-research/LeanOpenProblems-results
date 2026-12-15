import FormalConjecturesUtil

/-!
# Erdős Problem 107: Lower Bound Construction

This file formalizes the Erdős-Szekeres lower bound construction in `ℝ²`, showing that for all
`m : ℕ`, there is a set `esFinset m` of `2 ^ m` points in general position (`NonTrilinear`)
containing no convex `(m + 2)`-gon (`¬ HasConvexNGon (m + 2) (esFinset m)`).
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107

/-- Large scaling factor `L(m) = 8^(m^2 + 2m + 3)` separating cardinality layers. -/
noncomputable def L (m : ℕ) : ℝ := (8 : ℝ) ^ (m ^ 2 + 2 * m + 3)

/-- The `x`-coordinate of the Erdős-Szekeres point indexed by `I : Finset (Fin m)`. -/
noncomputable def esX (m : ℕ) (I : Finset (Fin m)) : ℝ :=
  L m * (I.card : ℝ) + ∑ i ∈ I, (8 : ℝ) ^ ((i.val + 1) ^ 2)

/-- The `y`-coordinate of the Erdős-Szekeres point indexed by `I : Finset (Fin m)`. -/
noncomputable def esY (m : ℕ) (I : Finset (Fin m)) : ℝ :=
  L m * (2 * (m : ℝ) - (I.card : ℝ)) * (I.card : ℝ) -
    ∑ i ∈ I, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1))

/-- The Erdős-Szekeres point in `ℝ²` indexed by `I : Finset (Fin m)`. -/
noncomputable def esPoint (m : ℕ) (I : Finset (Fin m)) : ℝ² :=
  !₂[esX m I, esY m I]

/-- The Finset of `2^m` Erdős-Szekeres points in `ℝ²`. -/
noncomputable def esFinset (m : ℕ) : Finset ℝ² :=
  Finset.univ.image (esPoint m)

@[simp]
lemma esPoint_zero (m : ℕ) (I : Finset (Fin m)) : esPoint m I 0 = esX m I := rfl

@[simp]
lemma esPoint_one (m : ℕ) (I : Finset (Fin m)) : esPoint m I 1 = esY m I := rfl

/- ### Part 1: Geometric Series / Power Domination Bounds and Injectivity -/

lemma pow_eight_le_pow_eight {a b : ℕ} (h : a ≤ b) : (8 : ℝ) ^ a ≤ (8 : ℝ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

lemma sq_add_one_le_succ_sq (r : ℕ) : r ^ 2 + 1 ≤ (r + 1) ^ 2 := by
  have : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by ring
  omega

lemma sq_add_self_add_one_le_succ (r : ℕ) : r ^ 2 + r + 1 ≤ (r + 1) ^ 2 + (r + 1) := by
  have : (r + 1) ^ 2 + (r + 1) = r ^ 2 + 3 * r + 2 := by ring
  omega

lemma sum_Icc_pow_sq_lt (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 r, (8 : ℝ) ^ (k ^ 2) < 2 * (8 : ℝ) ^ (r ^ 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpos : (0 : ℝ) < (8 : ℝ) ^ (r ^ 2) := by positivity
    have hpow : (8 : ℝ) ^ (r ^ 2) * 8 ≤ (8 : ℝ) ^ ((r + 1) ^ 2) := by
      rw [← pow_succ]
      exact pow_eight_le_pow_eight (sq_add_one_le_succ_sq r)
    linarith

lemma sum_Icc_pow_sq_add_lt (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 r, (8 : ℝ) ^ (k ^ 2 + k) < 2 * (8 : ℝ) ^ (r ^ 2 + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpos : (0 : ℝ) < (8 : ℝ) ^ (r ^ 2 + r) := by positivity
    have hpow : (8 : ℝ) ^ (r ^ 2 + r) * 8 ≤ (8 : ℝ) ^ ((r + 1) ^ 2 + (r + 1)) := by
      rw [← pow_succ]
      exact pow_eight_le_pow_eight (sq_add_self_add_one_le_succ r)
    linarith

lemma sum_pow_sq_le_Icc {m r : ℕ} (S : Finset (Fin m)) (hS : ∀ i ∈ S, i.val + 1 ≤ r) :
    ∑ i ∈ S, (8 : ℝ) ^ ((i.val + 1) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 r, (8 : ℝ) ^ (k ^ 2) := by
  have h_inj : Set.InjOn (fun i : Fin m => i.val + 1) S := by
    intro a _ b _ hab
    dsimp at hab
    exact Fin.ext (by omega)
  have h_eq : ∑ i ∈ S, (8 : ℝ) ^ ((i.val + 1) ^ 2) =
      ∑ k ∈ S.image (fun i : Fin m => i.val + 1), (8 : ℝ) ^ (k ^ 2) := by
    rw [Finset.sum_image h_inj]
  rw [h_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hS i hi⟩
  · intro k _ _
    positivity

lemma sum_pow_sq_add_le_Icc {m r : ℕ} (S : Finset (Fin m)) (hS : ∀ i ∈ S, i.val + 1 ≤ r) :
    ∑ i ∈ S, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) ≤
      ∑ k ∈ Finset.Icc 1 r, (8 : ℝ) ^ (k ^ 2 + k) := by
  have h_inj : Set.InjOn (fun i : Fin m => i.val + 1) S := by
    intro a _ b _ hab
    dsimp at hab
    exact Fin.ext (by omega)
  have h_eq : ∑ i ∈ S, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) =
      ∑ k ∈ S.image (fun i : Fin m => i.val + 1), (8 : ℝ) ^ (k ^ 2 + k) := by
    rw [Finset.sum_image h_inj]
  rw [h_eq]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hS i hi⟩
  · intro k _ _
    positivity

lemma sum_pow_sq_lt {m r : ℕ} (S : Finset (Fin m)) (hS : ∀ i ∈ S, i.val + 1 ≤ r) :
    ∑ i ∈ S, (8 : ℝ) ^ ((i.val + 1) ^ 2) < 2 * (8 : ℝ) ^ (r ^ 2) :=
  (sum_pow_sq_le_Icc S hS).trans_lt (sum_Icc_pow_sq_lt r)

lemma sum_pow_sq_lt_quarter_succ {m r : ℕ} (S : Finset (Fin m)) (hS : ∀ i ∈ S, i.val + 1 ≤ r) :
    ∑ i ∈ S, (8 : ℝ) ^ ((i.val + 1) ^ 2) < (1 / 4 : ℝ) * (8 : ℝ) ^ ((r + 1) ^ 2) := by
  have h1 := sum_pow_sq_lt S hS
  have hpos : (0 : ℝ) < (8 : ℝ) ^ (r ^ 2) := by positivity
  have h2 : (8 : ℝ) ^ (r ^ 2) * 8 ≤ (8 : ℝ) ^ ((r + 1) ^ 2) := by
    rw [← pow_succ]
    exact pow_eight_le_pow_eight (sq_add_one_le_succ_sq r)
  linarith

lemma sum_pow_sq_lt_succ {m r : ℕ} (S : Finset (Fin m)) (hS : ∀ i ∈ S, i.val + 1 ≤ r) :
    ∑ i ∈ S, (8 : ℝ) ^ ((i.val + 1) ^ 2) < (8 : ℝ) ^ ((r + 1) ^ 2) := by
  have h1 := sum_pow_sq_lt_quarter_succ S hS
  have hpos : (0 : ℝ) < (8 : ℝ) ^ ((r + 1) ^ 2) := by positivity
  linarith

lemma sum_pow_sq_add_lt {m r : ℕ} (S : Finset (Fin m)) (hS : ∀ i ∈ S, i.val + 1 ≤ r) :
    ∑ i ∈ S, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) < 2 * (8 : ℝ) ^ (r ^ 2 + r) :=
  (sum_pow_sq_add_le_Icc S hS).trans_lt (sum_Icc_pow_sq_add_lt r)

lemma sum_pow_sq_add_lt_quarter_succ {m r : ℕ} (S : Finset (Fin m)) (hS : ∀ i ∈ S, i.val + 1 ≤ r) :
    ∑ i ∈ S, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) <
      (1 / 4 : ℝ) * (8 : ℝ) ^ ((r + 1) ^ 2 + (r + 1)) := by
  have h1 := sum_pow_sq_add_lt S hS
  have hpos : (0 : ℝ) < (8 : ℝ) ^ (r ^ 2 + r) := by positivity
  have h2 : (8 : ℝ) ^ (r ^ 2 + r) * 8 ≤ (8 : ℝ) ^ ((r + 1) ^ 2 + (r + 1)) := by
    rw [← pow_succ]
    exact pow_eight_le_pow_eight (sq_add_self_add_one_le_succ r)
  linarith

lemma sum_sub_sum_sdiff {α : Type*} [DecidableEq α] (I J : Finset α) (f : α → ℝ) :
    ∑ i ∈ J, f i - ∑ i ∈ I, f i = ∑ i ∈ J \ I, f i - ∑ i ∈ I \ J, f i := by
  have hI := Finset.sum_sdiff (f := f) (s₁ := I ∩ J) (s₂ := I) Finset.inter_subset_left
  have hJ := Finset.sum_sdiff (f := f) (s₁ := I ∩ J) (s₂ := J) Finset.inter_subset_right
  rw [Finset.sdiff_inter_self_left] at hI
  rw [Finset.sdiff_inter_self_right] at hJ
  linarith

lemma symmDiff_nonempty_of_ne {m : ℕ} {I J : Finset (Fin m)} (hIJ : I ≠ J) :
    (symmDiff I J).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.symmDiff_eq_empty]
  exact hIJ

/-- The maximum element of the symmetric difference `I ∆ J` for `I ≠ J`. -/
def maxDiff {m : ℕ} (I J : Finset (Fin m)) (hIJ : I ≠ J) : Fin m :=
  (symmDiff I J).max' (symmDiff_nonempty_of_ne hIJ)

lemma maxDiff_mem_symmDiff {m : ℕ} (I J : Finset (Fin m)) (hIJ : I ≠ J) :
    maxDiff I J hIJ ∈ symmDiff I J :=
  Finset.max'_mem _ _

lemma le_maxDiff_of_mem_symmDiff {m : ℕ} {I J : Finset (Fin m)} (hIJ : I ≠ J) {i : Fin m}
    (hi : i ∈ symmDiff I J) : i ≤ maxDiff I J hIJ :=
  Finset.le_max' _ _ hi

lemma maxDiff_comm {m : ℕ} (I J : Finset (Fin m)) (hIJ : I ≠ J) :
    maxDiff I J hIJ = maxDiff J I hIJ.symm := by
  simp only [maxDiff, symmDiff_comm]

lemma mem_symmDiff_of_mem_sdiff_left {m : ℕ} {I J : Finset (Fin m)} {i : Fin m} (hi : i ∈ I \ J) :
    i ∈ symmDiff I J := by
  rw [Finset.symmDiff_def, Finset.mem_union]
  exact Or.inl hi

lemma mem_symmDiff_of_mem_sdiff_right {m : ℕ} {I J : Finset (Fin m)} {i : Fin m} (hi : i ∈ J \ I) :
    i ∈ symmDiff I J := by
  rw [Finset.symmDiff_def, Finset.mem_union]
  exact Or.inr hi

lemma maxDiff_mem_sdiff_or {m : ℕ} (I J : Finset (Fin m)) (hIJ : I ≠ J) :
    maxDiff I J hIJ ∈ I \ J ∨ maxDiff I J hIJ ∈ J \ I := by
  have h := maxDiff_mem_symmDiff I J hIJ
  rwa [Finset.symmDiff_def, Finset.mem_union] at h

lemma esX_sub_bounds_of_card_eq {m : ℕ} {I J : Finset (Fin m)} (hIJ : I ≠ J)
    (hcard : I.card = J.card) (hr : maxDiff I J hIJ ∈ J \ I) :
    (3 / 4 : ℝ) * (8 : ℝ) ^ (((maxDiff I J hIJ).val + 1) ^ 2) < esX m J - esX m I ∧
      esX m J - esX m I < (5 / 4 : ℝ) * (8 : ℝ) ^ (((maxDiff I J hIJ).val + 1) ^ 2) := by
  set r := maxDiff I J hIJ
  have hdiff : esX m J - esX m I =
      ∑ i ∈ J \ I, (8 : ℝ) ^ ((i.val + 1) ^ 2) - ∑ i ∈ I \ J, (8 : ℝ) ^ ((i.val + 1) ^ 2) := by
    unfold esX
    rw [hcard]
    linarith [sum_sub_sum_sdiff I J (fun i => (8 : ℝ) ^ ((i.val + 1) ^ 2))]
  have hsplit : ∑ i ∈ J \ I, (8 : ℝ) ^ ((i.val + 1) ^ 2) =
      (8 : ℝ) ^ ((r.val + 1) ^ 2) + ∑ i ∈ (J \ I).erase r, (8 : ℝ) ^ ((i.val + 1) ^ 2) := by
    rw [add_comm, Finset.sum_erase_add _ _ hr]
  have h1_nonneg : 0 ≤ ∑ i ∈ (J \ I).erase r, (8 : ℝ) ^ ((i.val + 1) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h2_nonneg : 0 ≤ ∑ i ∈ I \ J, (8 : ℝ) ^ ((i.val + 1) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h1_lt : ∑ i ∈ (J \ I).erase r, (8 : ℝ) ^ ((i.val + 1) ^ 2) <
      (1 / 4 : ℝ) * (8 : ℝ) ^ ((r.val + 1) ^ 2) := by
    apply sum_pow_sq_lt_quarter_succ
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hi'⟩
    have hle : i ≤ r := le_maxDiff_of_mem_symmDiff hIJ (mem_symmDiff_of_mem_sdiff_right hi')
    have hlt : i < r := lt_of_le_of_ne hle hne
    omega
  have h2_lt : ∑ i ∈ I \ J, (8 : ℝ) ^ ((i.val + 1) ^ 2) <
      (1 / 4 : ℝ) * (8 : ℝ) ^ ((r.val + 1) ^ 2) := by
    apply sum_pow_sq_lt_quarter_succ
    intro i hi
    have hle : i ≤ r := le_maxDiff_of_mem_symmDiff hIJ (mem_symmDiff_of_mem_sdiff_left hi)
    have hne : i ≠ r := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hr).1
    have hlt : i < r := lt_of_le_of_ne hle hne
    omega
  constructor <;> linarith

lemma esY_sub_bounds_of_card_eq {m : ℕ} {I J : Finset (Fin m)} (hIJ : I ≠ J)
    (hcard : I.card = J.card) (hr : maxDiff I J hIJ ∈ J \ I) :
    (3 / 4 : ℝ) * (8 : ℝ) ^ (((maxDiff I J hIJ).val + 1) ^ 2 + ((maxDiff I J hIJ).val + 1)) <
        esY m I - esY m J ∧
      esY m I - esY m J <
        (5 / 4 : ℝ) * (8 : ℝ) ^ (((maxDiff I J hIJ).val + 1) ^ 2 + ((maxDiff I J hIJ).val + 1)) := by
  set r := maxDiff I J hIJ
  have hdiff : esY m I - esY m J =
      ∑ i ∈ J \ I, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) -
        ∑ i ∈ I \ J, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) := by
    unfold esY
    rw [hcard]
    linarith [sum_sub_sum_sdiff I J (fun i => (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)))]
  have hsplit : ∑ i ∈ J \ I, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) =
      (8 : ℝ) ^ ((r.val + 1) ^ 2 + (r.val + 1)) +
        ∑ i ∈ (J \ I).erase r, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) := by
    rw [add_comm, Finset.sum_erase_add _ _ hr]
  have h1_nonneg : 0 ≤ ∑ i ∈ (J \ I).erase r, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h2_nonneg : 0 ≤ ∑ i ∈ I \ J, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h1_lt : ∑ i ∈ (J \ I).erase r, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) <
      (1 / 4 : ℝ) * (8 : ℝ) ^ ((r.val + 1) ^ 2 + (r.val + 1)) := by
    apply sum_pow_sq_add_lt_quarter_succ
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hi'⟩
    have hle : i ≤ r := le_maxDiff_of_mem_symmDiff hIJ (mem_symmDiff_of_mem_sdiff_right hi')
    have hlt : i < r := lt_of_le_of_ne hle hne
    omega
  have h2_lt : ∑ i ∈ I \ J, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) <
      (1 / 4 : ℝ) * (8 : ℝ) ^ ((r.val + 1) ^ 2 + (r.val + 1)) := by
    apply sum_pow_sq_add_lt_quarter_succ
    intro i hi
    have hle : i ≤ r := le_maxDiff_of_mem_symmDiff hIJ (mem_symmDiff_of_mem_sdiff_left hi)
    have hne : i ≠ r := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hr).1
    have hlt : i < r := lt_of_le_of_ne hle hne
    omega
  constructor <;> linarith

lemma esX_lt_of_card_eq_of_maxDiff_mem {m : ℕ} {I J : Finset (Fin m)} (hIJ : I ≠ J)
    (hcard : I.card = J.card) (hr : maxDiff I J hIJ ∈ J \ I) :
    esX m I < esX m J := by
  have h := (esX_sub_bounds_of_card_eq hIJ hcard hr).1
  have hpos : (0 : ℝ) < (8 : ℝ) ^ (((maxDiff I J hIJ).val + 1) ^ 2) := by positivity
  linarith

lemma esY_gt_of_card_eq_of_maxDiff_mem {m : ℕ} {I J : Finset (Fin m)} (hIJ : I ≠ J)
    (hcard : I.card = J.card) (hr : maxDiff I J hIJ ∈ J \ I) :
    esY m J < esY m I := by
  have h := (esY_sub_bounds_of_card_eq hIJ hcard hr).1
  have hpos :
      (0 : ℝ) < (8 : ℝ) ^ (((maxDiff I J hIJ).val + 1) ^ 2 + ((maxDiff I J hIJ).val + 1)) := by
    positivity
  linarith

noncomputable def eps (m : ℕ) : ℝ := (8 : ℝ) ^ (m ^ 2 + m + 1)

lemma sum_pow_sq_lt_eps {m : ℕ} (I : Finset (Fin m)) :
    ∑ i ∈ I, (8 : ℝ) ^ ((i.val + 1) ^ 2) < eps m := by
  have h1 : ∑ i ∈ I, (8 : ℝ) ^ ((i.val + 1) ^ 2) < 2 * (8 : ℝ) ^ (m ^ 2) :=
    sum_pow_sq_lt I (fun i _ => by omega)
  have hpos : (0 : ℝ) < (8 : ℝ) ^ (m ^ 2) := by positivity
  have h2 : (8 : ℝ) ^ (m ^ 2) * 8 ≤ eps m := by
    unfold eps
    rw [← pow_succ]
    exact pow_eight_le_pow_eight (by omega)
  linarith

lemma sum_pow_sq_add_lt_eps {m : ℕ} (I : Finset (Fin m)) :
    ∑ i ∈ I, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) < eps m := by
  have h1 : ∑ i ∈ I, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) < 2 * (8 : ℝ) ^ (m ^ 2 + m) :=
    sum_pow_sq_add_lt I (fun i _ => by omega)
  have hpos : (0 : ℝ) < (8 : ℝ) ^ (m ^ 2 + m) := by positivity
  have h2 : (8 : ℝ) ^ (m ^ 2 + m) * 8 = eps m := by
    unfold eps
    rw [← pow_succ]
  linarith

lemma nat_add_one_le_eight_pow (m : ℕ) : (m : ℝ) + 1 ≤ (8 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

lemma eps_mul_le_L (m : ℕ) : 64 * ((m : ℝ) + 1) * eps m ≤ L m := by
  have h1 : L m = 64 * (8 : ℝ) ^ m * eps m := by
    unfold L eps
    have hexp : m ^ 2 + 2 * m + 3 = 2 + m + (m ^ 2 + m + 1) := by omega
    rw [hexp, pow_add, pow_add]
    norm_num
  rw [h1]
  have heps : 0 < eps m := by unfold eps; positivity
  nlinarith [nat_add_one_le_eight_pow m]

lemma card_le_m {m : ℕ} (I : Finset (Fin m)) : I.card ≤ m := by
  simpa using Finset.card_le_univ I

lemma esX_Y_bounds_of_card_lt {m : ℕ} {I J : Finset (Fin m)} (hcard : I.card < J.card) :
    0 < esX m J - esX m I ∧
      (2 * (m : ℝ) - (I.card : ℝ) - (J.card : ℝ) - 1 / 2) * (esX m J - esX m I) <
        esY m J - esY m I ∧
      esY m J - esY m I <
        (2 * (m : ℝ) - (I.card : ℝ) - (J.card : ℝ) + 1 / 2) * (esX m J - esX m I) := by
  set d : ℝ := (J.card : ℝ) - (I.card : ℝ)
  set s : ℝ := 2 * (m : ℝ) - (I.card : ℝ) - (J.card : ℝ)
  have hJ_le : (J.card : ℝ) ≤ m := by exact_mod_cast card_le_m J
  have hIJ_cast : (I.card : ℝ) + 1 ≤ (J.card : ℝ) := by exact_mod_cast hcard
  have hI_nonneg : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hd : 1 ≤ d := by unfold d; linarith
  have hs_lo : 1 ≤ s := by unfold s; linarith
  have hs_hi : s ≤ 2 * (m : ℝ) := by unfold s; linarith
  have heps_pos : 0 < eps m := by unfold eps; positivity
  have hL_bound := eps_mul_le_L m
  have hL_pos : 0 < L m := by unfold L; positivity
  have hXI_lo : 0 ≤ ∑ i ∈ I, (8 : ℝ) ^ ((i.val + 1) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hXJ_lo : 0 ≤ ∑ i ∈ J, (8 : ℝ) ^ ((i.val + 1) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hXI_hi := sum_pow_sq_lt_eps I
  have hXJ_hi := sum_pow_sq_lt_eps J
  have hYI_lo : 0 ≤ ∑ i ∈ I, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hYJ_lo : 0 ≤ ∑ i ∈ J, (8 : ℝ) ^ ((i.val + 1) ^ 2 + (i.val + 1)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hYI_hi := sum_pow_sq_add_lt_eps I
  have hYJ_hi := sum_pow_sq_add_lt_eps J
  have hX_lo : L m * d - eps m < esX m J - esX m I := by
    unfold esX d
    linarith
  have hX_hi : esX m J - esX m I < L m * d + eps m := by
    unfold esX d
    linarith
  have hY_main : L m * (2 * (m : ℝ) - (J.card : ℝ)) * (J.card : ℝ) -
      L m * (2 * (m : ℝ) - (I.card : ℝ)) * (I.card : ℝ) = L m * d * s := by
    unfold d s
    ring
  have hY_lo : L m * d * s - eps m < esY m J - esY m I := by
    unfold esY
    linarith
  have hY_hi : esY m J - esY m I < L m * d * s + eps m := by
    unfold esY
    linarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · have h1 : (s - 1 / 2) * (esX m J - esX m I) < (s - 1 / 2) * (L m * d + eps m) := by
      nlinarith
    nlinarith
  · have h1 : (s + 1 / 2) * (L m * d - eps m) < (s + 1 / 2) * (esX m J - esX m I) := by
      nlinarith
    nlinarith

lemma esX_lt_of_card_lt {m : ℕ} {I J : Finset (Fin m)} (hcard : I.card < J.card) :
    esX m I < esX m J := by
  linarith [(esX_Y_bounds_of_card_lt (m := m) hcard).1]

lemma esY_lt_of_card_lt {m : ℕ} {I J : Finset (Fin m)} (hcard : I.card < J.card) :
    esY m I < esY m J := by
  obtain ⟨hX, hY, _⟩ := esX_Y_bounds_of_card_lt (m := m) hcard
  have hJ_le : (J.card : ℝ) ≤ m := by exact_mod_cast card_le_m J
  have hIJ_cast : (I.card : ℝ) + 1 ≤ (J.card : ℝ) := by exact_mod_cast hcard
  have hs : 1 / 2 ≤ 2 * (m : ℝ) - (I.card : ℝ) - (J.card : ℝ) - 1 / 2 := by linarith
  nlinarith

lemma card_le_of_esX_le {m : ℕ} {I J : Finset (Fin m)} (h : esX m I ≤ esX m J) :
    I.card ≤ J.card := by
  by_contra hlt
  have hX := esX_lt_of_card_lt (m := m) (Nat.lt_of_not_ge hlt)
  linarith

lemma maxDiff_mem_sdiff_of_card_eq_of_esX_lt {m : ℕ} {I J : Finset (Fin m)} (hIJ : I ≠ J)
    (hcard : I.card = J.card) (hX : esX m I < esX m J) :
    maxDiff I J hIJ ∈ J \ I := by
  rcases maxDiff_mem_sdiff_or I J hIJ with hr | hr
  · rw [maxDiff_comm] at hr
    have hX' := esX_lt_of_card_eq_of_maxDiff_mem hIJ.symm hcard.symm hr
    linarith
  · exact hr

lemma esX_injective (m : ℕ) : Function.Injective (esX m) := by
  intro I J hEq
  by_contra hIJ
  change I ≠ J at hIJ
  rcases lt_trichotomy I.card J.card with hlt | hcard | hgt
  · linarith [esX_lt_of_card_lt (m := m) hlt]
  · rcases maxDiff_mem_sdiff_or I J hIJ with hr | hr
    · rw [maxDiff_comm] at hr
      linarith [esX_lt_of_card_eq_of_maxDiff_mem (m := m) hIJ.symm hcard.symm hr]
    · linarith [esX_lt_of_card_eq_of_maxDiff_mem (m := m) hIJ hcard hr]
  · linarith [esX_lt_of_card_lt (m := m) hgt]

lemma esPoint_injective (m : ℕ) : Function.Injective (esPoint m) := by
  intro I J hEq
  apply esX_injective m
  have h0 := congr_fun (congr_arg WithLp.ofLp hEq) 0
  simpa using h0

lemma card_esFinset (m : ℕ) : (esFinset m).card = 2 ^ m := by
  unfold esFinset
  rw [Finset.card_image_of_injective _ (esPoint_injective m)]
  simp

/- ### Part 2: 2D Collinearity & ConvexHull Helpers (Vertical Interpolation Lemma) -/

/-- The 2D cross product `(b_x - a_x)(c_y - b_y) - (b_y - a_y)(c_x - b_x)`. -/
def cross2D (a b c : ℝ²) : ℝ :=
  (b 0 - a 0) * (c 1 - b 1) - (b 1 - a 1) * (c 0 - b 0)

/-- Three points `(a, b, c)` form a 3-cup if the slope increases from `ab` to `bc`. -/
def IsCup3 (a b c : ℝ²) : Prop :=
  (b 1 - a 1) * (c 0 - b 0) < (b 0 - a 0) * (c 1 - b 1)

/-- Three points `(a, b, c)` form a 3-cap if the slope decreases from `ab` to `bc`. -/
def IsCap3 (a b c : ℝ²) : Prop :=
  (b 0 - a 0) * (c 1 - b 1) < (b 1 - a 1) * (c 0 - b 0)

lemma not_collinear_of_cross_ne_zero {a b c : ℝ²}
    (h : (b 0 - a 0) * (c 1 - b 1) - (b 1 - a 1) * (c 0 - b 0) ≠ 0) :
    ¬ Collinear ℝ ({a, b, c} : Set ℝ²) := by
  rw [collinear_iff_of_mem (Set.mem_insert a {b, c})]
  rintro ⟨v, hv⟩
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rc, hrc⟩ := hv c (by simp)
  have hb0 : b 0 = rb * v 0 + a 0 := by
    have := congr_fun (congr_arg WithLp.ofLp hrb) 0
    simpa using this
  have hb1 : b 1 = rb * v 1 + a 1 := by
    have := congr_fun (congr_arg WithLp.ofLp hrb) 1
    simpa using this
  have hc0 : c 0 = rc * v 0 + a 0 := by
    have := congr_fun (congr_arg WithLp.ofLp hrc) 0
    simpa using this
  have hc1 : c 1 = rc * v 1 + a 1 := by
    have := congr_fun (congr_arg WithLp.ofLp hrc) 1
    simpa using this
  apply h
  rw [hb0, hb1, hc0, hc1]
  ring

/-- **Vertical Interpolation Lemma**: if `v` is the middle vertex of both a 3-cup `(u, v, w)`
and a 3-cap `(a, v, b)` ordered by `x`-coordinate, then `v ∈ convexHull ℝ {u, w, a, b}`. -/
lemma vertical_interpolation {u v w a b : ℝ²}
    (huv : u 0 < v 0) (hvw : v 0 < w 0)
    (hav : a 0 < v 0) (hvb : v 0 < b 0)
    (hcup : (v 1 - u 1) * (w 0 - v 0) < (v 0 - u 0) * (w 1 - v 1))
    (hcap : (v 0 - a 0) * (b 1 - v 1) < (v 1 - a 1) * (b 0 - v 0)) :
    v ∈ convexHull ℝ ({u, w, a, b} : Set ℝ²) := by
  rw [mem_convexHull_iff]
  intro t ht hconv
  have hu : u ∈ t := ht (by simp)
  have hw : w ∈ t := ht (by simp)
  have ha : a ∈ t := ht (by simp)
  have hb : b ∈ t := ht (by simp)
  have hwu : 0 < w 0 - u 0 := by linarith
  have hba : 0 < b 0 - a 0 := by linarith
  set α1 := (w 0 - v 0) / (w 0 - u 0)
  set β1 := (v 0 - u 0) / (w 0 - u 0)
  set p := α1 • u + β1 • w
  have hsum1 : α1 + β1 = 1 := by
    unfold α1 β1
    rw [← add_div, sub_add_sub_cancel, div_self hwu.ne']
  have hp_mem : p ∈ t := hconv hu hw (by positivity) (by positivity) hsum1
  have hp0 : p 0 = v 0 := by
    change α1 * u 0 + β1 * w 0 = v 0
    unfold α1 β1
    have : (w 0 - v 0) * u 0 + (v 0 - u 0) * w 0 = v 0 * (w 0 - u 0) := by ring
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this, mul_div_assoc,
      div_self hwu.ne', mul_one]
  have hp1 : v 1 < p 1 := by
    change v 1 < α1 * u 1 + β1 * w 1
    unfold α1 β1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, lt_div_iff₀ hwu]
    linarith
  set α2 := (b 0 - v 0) / (b 0 - a 0)
  set β2 := (v 0 - a 0) / (b 0 - a 0)
  set q := α2 • a + β2 • b
  have hsum2 : α2 + β2 = 1 := by
    unfold α2 β2
    rw [← add_div, sub_add_sub_cancel, div_self hba.ne']
  have hq_mem : q ∈ t := hconv ha hb (by positivity) (by positivity) hsum2
  have hq0 : q 0 = v 0 := by
    change α2 * a 0 + β2 * b 0 = v 0
    unfold α2 β2
    have : (b 0 - v 0) * a 0 + (v 0 - a 0) * b 0 = v 0 * (b 0 - a 0) := by ring
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this, mul_div_assoc,
      div_self hba.ne', mul_one]
  have hq1 : q 1 < v 1 := by
    change α2 * a 1 + β2 * b 1 < v 1
    unfold α2 β2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ hba]
    linarith
  have hpq : 0 < p 1 - q 1 := by linarith
  set γ1 := (v 1 - q 1) / (p 1 - q 1)
  set γ2 := (p 1 - v 1) / (p 1 - q 1)
  have hsum3 : γ1 + γ2 = 1 := by
    unfold γ1 γ2
    rw [← add_div, sub_add_sub_cancel', div_self hpq.ne']
  have hv_eq : γ1 • p + γ2 • q = v := by
    ext i
    fin_cases i
    · change γ1 * p 0 + γ2 * q 0 = v 0
      rw [hp0, hq0]
      unfold γ1 γ2
      have : (v 1 - q 1) * v 0 + (p 1 - v 1) * v 0 = v 0 * (p 1 - q 1) := by ring
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this, mul_div_assoc,
        div_self hpq.ne', mul_one]
    · change γ1 * p 1 + γ2 * q 1 = v 1
      unfold γ1 γ2
      have : (v 1 - q 1) * p 1 + (p 1 - v 1) * q 1 = v 1 * (p 1 - q 1) := by ring
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, this, mul_div_assoc,
        div_self hpq.ne', mul_one]
  rw [← hv_eq]
  exact hconv hp_mem hq_mem (by positivity) (by positivity) hsum3

/-- In a convex-independent set `S`, no point `v ∈ S` can be the middle vertex of both a 3-cup
and a 3-cap in `S`. -/
lemma not_cup_and_cap_of_convexIndep {S : Set ℝ²} (hS : ConvexIndep S)
    {u v w a b : ℝ²} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (huv : u 0 < v 0) (hvw : v 0 < w 0) (hav : a 0 < v 0) (hvb : v 0 < b 0)
    (hcup : IsCup3 u v w) (hcap : IsCap3 a v b) : False := by
  have hv_mem := vertical_interpolation huv hvw hav hvb hcup hcap
  have hsub : ({u, w, a, b} : Set ℝ²) ⊆ S \ {v} := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hu, fun h => by subst h; linarith⟩
    · exact ⟨hw, fun h => by subst h; linarith⟩
    · exact ⟨ha, fun h => by subst h; linarith⟩
    · exact ⟨hb, fun h => by subst h; linarith⟩
  exact hS v hv (convexHull_mono hsub hv_mem)

/-- In a convex-independent `Finset ℝ²`, no point `v ∈ S` can be the middle vertex of both a 3-cup
and a 3-cap in `S`. -/
lemma not_cup_and_cap_of_convexIndep_finset {S : Finset ℝ²} (hS : ConvexIndep (S : Set ℝ²))
    {u v w a b : ℝ²} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (huv : u 0 < v 0) (hvw : v 0 < w 0) (hav : a 0 < v 0) (hvb : v 0 < b 0)
    (hcup : IsCup3 u v w) (hcap : IsCap3 a v b) : False :=
  not_cup_and_cap_of_convexIndep hS hu hv hw ha hb huv hvw hav hvb hcup hcap

/- ### Part 3: Slope Bounds and `NonTrilinear` -/

lemma maxDiff_ne_of_card_eq {m : ℕ} {I J K : Finset (Fin m)}
    (hIJ : I ≠ J) (hJK : J ≠ K) (hcard1 : I.card = J.card) (hcard2 : J.card = K.card)
    (hX1 : esX m I < esX m J) (hX2 : esX m J < esX m K) :
    maxDiff I J hIJ ≠ maxDiff J K hJK := by
  have hr1 := maxDiff_mem_sdiff_of_card_eq_of_esX_lt hIJ hcard1 hX1
  have hr2 := maxDiff_mem_sdiff_of_card_eq_of_esX_lt hJK hcard2 hX2
  intro hEq
  have h1 : maxDiff I J hIJ ∈ J := (Finset.mem_sdiff.mp hr1).1
  have h2 : maxDiff J K hJK ∉ J := (Finset.mem_sdiff.mp hr2).2
  exact h2 (hEq ▸ h1)

lemma maxDiff_trans_of_gt {m : ℕ} {I J K : Finset (Fin m)}
    (hIJ : I ≠ J) (hJK : J ≠ K) (hIK : I ≠ K)
    (hgt : maxDiff J K hJK < maxDiff I J hIJ) :
    maxDiff I K hIK = maxDiff I J hIJ := by
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    have hsub : symmDiff I K ⊆ symmDiff I J ∪ symmDiff J K := symmDiff_triangle I J K
    rcases Finset.mem_union.mp (hsub hx) with hx1 | hx2
    · exact le_maxDiff_of_mem_symmDiff hIJ hx1
    · exact (le_maxDiff_of_mem_symmDiff hJK hx2).trans hgt.le
  · apply le_maxDiff_of_mem_symmDiff hIK
    have hr1 : maxDiff I J hIJ ∈ symmDiff I J := maxDiff_mem_symmDiff I J hIJ
    have hr2 : maxDiff I J hIJ ∉ symmDiff K J := by
      rw [symmDiff_comm]
      intro hmem
      exact not_le_of_gt hgt (le_maxDiff_of_mem_symmDiff hJK hmem)
    have hsub : symmDiff I J ⊆ symmDiff I K ∪ symmDiff K J := symmDiff_triangle I K J
    rcases Finset.mem_union.mp (hsub hr1) with hmem | hmem
    · exact hmem
    · exact (hr2 hmem).elim

lemma maxDiff_trans_of_lt {m : ℕ} {I J K : Finset (Fin m)}
    (hIJ : I ≠ J) (hJK : J ≠ K) (hIK : I ≠ K)
    (hlt : maxDiff I J hIJ < maxDiff J K hJK) :
    maxDiff I K hIK = maxDiff J K hJK := by
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    have hsub : symmDiff I K ⊆ symmDiff I J ∪ symmDiff J K := symmDiff_triangle I J K
    rcases Finset.mem_union.mp (hsub hx) with hx1 | hx2
    · exact (le_maxDiff_of_mem_symmDiff hIJ hx1).trans hlt.le
    · exact le_maxDiff_of_mem_symmDiff hJK hx2
  · apply le_maxDiff_of_mem_symmDiff hIK
    have hr2 : maxDiff J K hJK ∈ symmDiff J K := maxDiff_mem_symmDiff J K hJK
    have hr1 : maxDiff J K hJK ∉ symmDiff J I := by
      rw [symmDiff_comm]
      intro hmem
      exact not_le_of_gt hlt (le_maxDiff_of_mem_symmDiff hIJ hmem)
    have hsub : symmDiff J K ⊆ symmDiff J I ∪ symmDiff I K := symmDiff_triangle J I K
    rcases Finset.mem_union.mp (hsub hr2) with hmem | hmem
    · exact (hr1 hmem).elim
    · exact hmem

lemma isCup3_of_card_eq_of_maxDiff_gt {m : ℕ} {I J K : Finset (Fin m)}
    (hIJ : I ≠ J) (hJK : J ≠ K) (hcard1 : I.card = J.card) (hcard2 : J.card = K.card)
    (hX1 : esX m I < esX m J) (hX2 : esX m J < esX m K)
    (hgt : maxDiff J K hJK < maxDiff I J hIJ) :
    IsCup3 (esPoint m I) (esPoint m J) (esPoint m K) := by
  unfold IsCup3
  simp only [esPoint_zero, esPoint_one]
  have hr1 := maxDiff_mem_sdiff_of_card_eq_of_esX_lt hIJ hcard1 hX1
  have hr2 := maxDiff_mem_sdiff_of_card_eq_of_esX_lt hJK hcard2 hX2
  obtain ⟨hx1_lo, hx1_hi⟩ := esX_sub_bounds_of_card_eq hIJ hcard1 hr1
  obtain ⟨hy1_lo, hy1_hi⟩ := esY_sub_bounds_of_card_eq hIJ hcard1 hr1
  obtain ⟨hx2_lo, hx2_hi⟩ := esX_sub_bounds_of_card_eq hJK hcard2 hr2
  obtain ⟨hy2_lo, hy2_hi⟩ := esY_sub_bounds_of_card_eq hJK hcard2 hr2
  set a := (maxDiff I J hIJ).val + 1
  set b := (maxDiff J K hJK).val + 1
  have hab : b + 1 ≤ a := by
    change (maxDiff J K hJK).val + 1 + 1 ≤ (maxDiff I J hIJ).val + 1
    have : (maxDiff J K hJK).val < (maxDiff I J hIJ).val := hgt
    omega
  have hpa2 : (0 : ℝ) < (8 : ℝ) ^ (a ^ 2) := by positivity
  have hpa : (0 : ℝ) < (8 : ℝ) ^ (a ^ 2 + a) := by positivity
  have hpb2 : (0 : ℝ) < (8 : ℝ) ^ (b ^ 2) := by positivity
  have hpb : (0 : ℝ) < (8 : ℝ) ^ (b ^ 2 + b) := by positivity
  have hprod1 : (9 / 16 : ℝ) * ((8 : ℝ) ^ (a ^ 2 + a) * (8 : ℝ) ^ (b ^ 2)) <
      (esY m I - esY m J) * (esX m K - esX m J) := by
    nlinarith
  have hprod2 : (esX m J - esX m I) * (esY m J - esY m K) <
      (25 / 16 : ℝ) * ((8 : ℝ) ^ (a ^ 2) * (8 : ℝ) ^ (b ^ 2 + b)) := by
    nlinarith
  have hexp : (8 : ℝ) ^ (a ^ 2) * (8 : ℝ) ^ (b ^ 2 + b) * 8 ≤
      (8 : ℝ) ^ (a ^ 2 + a) * (8 : ℝ) ^ (b ^ 2) := by
    rw [← pow_add, ← pow_succ, ← pow_add]
    exact pow_eight_le_pow_eight (by omega)
  have hpos_prod : (0 : ℝ) < (8 : ℝ) ^ (a ^ 2) * (8 : ℝ) ^ (b ^ 2 + b) := by positivity
  nlinarith

lemma isCap3_of_card_eq_of_maxDiff_lt {m : ℕ} {I J K : Finset (Fin m)}
    (hIJ : I ≠ J) (hJK : J ≠ K) (hcard1 : I.card = J.card) (hcard2 : J.card = K.card)
    (hX1 : esX m I < esX m J) (hX2 : esX m J < esX m K)
    (hlt : maxDiff I J hIJ < maxDiff J K hJK) :
    IsCap3 (esPoint m I) (esPoint m J) (esPoint m K) := by
  unfold IsCap3
  simp only [esPoint_zero, esPoint_one]
  have hr1 := maxDiff_mem_sdiff_of_card_eq_of_esX_lt hIJ hcard1 hX1
  have hr2 := maxDiff_mem_sdiff_of_card_eq_of_esX_lt hJK hcard2 hX2
  obtain ⟨hx1_lo, hx1_hi⟩ := esX_sub_bounds_of_card_eq hIJ hcard1 hr1
  obtain ⟨hy1_lo, hy1_hi⟩ := esY_sub_bounds_of_card_eq hIJ hcard1 hr1
  obtain ⟨hx2_lo, hx2_hi⟩ := esX_sub_bounds_of_card_eq hJK hcard2 hr2
  obtain ⟨hy2_lo, hy2_hi⟩ := esY_sub_bounds_of_card_eq hJK hcard2 hr2
  set a := (maxDiff I J hIJ).val + 1
  set b := (maxDiff J K hJK).val + 1
  have hab : a + 1 ≤ b := by
    change (maxDiff I J hIJ).val + 1 + 1 ≤ (maxDiff J K hJK).val + 1
    have : (maxDiff I J hIJ).val < (maxDiff J K hJK).val := hlt
    omega
  have hpa2 : (0 : ℝ) < (8 : ℝ) ^ (a ^ 2) := by positivity
  have hpa : (0 : ℝ) < (8 : ℝ) ^ (a ^ 2 + a) := by positivity
  have hpb2 : (0 : ℝ) < (8 : ℝ) ^ (b ^ 2) := by positivity
  have hpb : (0 : ℝ) < (8 : ℝ) ^ (b ^ 2 + b) := by positivity
  have hprod1 : (9 / 16 : ℝ) * ((8 : ℝ) ^ (a ^ 2) * (8 : ℝ) ^ (b ^ 2 + b)) <
      (esX m J - esX m I) * (esY m J - esY m K) := by
    nlinarith
  have hprod2 : (esY m I - esY m J) * (esX m K - esX m J) <
      (25 / 16 : ℝ) * ((8 : ℝ) ^ (a ^ 2 + a) * (8 : ℝ) ^ (b ^ 2)) := by
    nlinarith
  have hexp : (8 : ℝ) ^ (a ^ 2 + a) * (8 : ℝ) ^ (b ^ 2) * 8 ≤
      (8 : ℝ) ^ (a ^ 2) * (8 : ℝ) ^ (b ^ 2 + b) := by
    rw [← pow_add, ← pow_succ, ← pow_add]
    exact pow_eight_le_pow_eight (by omega)
  have hpos_prod : (0 : ℝ) < (8 : ℝ) ^ (a ^ 2 + a) * (8 : ℝ) ^ (b ^ 2) := by positivity
  nlinarith

lemma isCup3_of_card_eq_lt {m : ℕ} {I J K : Finset (Fin m)}
    (hcard1 : I.card = J.card) (hcard2 : J.card < K.card)
    (hX1 : esX m I < esX m J) (hX2 : esX m J < esX m K) :
    IsCup3 (esPoint m I) (esPoint m J) (esPoint m K) := by
  unfold IsCup3
  simp only [esPoint_zero, esPoint_one]
  have hIJ : I ≠ J := fun h => by subst h; linarith
  have hr1 := maxDiff_mem_sdiff_of_card_eq_of_esX_lt hIJ hcard1 hX1
  have hy1 : esY m J < esY m I := esY_gt_of_card_eq_of_maxDiff_mem hIJ hcard1 hr1
  have hy2 : esY m J < esY m K := esY_lt_of_card_lt hcard2
  nlinarith

lemma isCap3_of_card_lt_eq {m : ℕ} {I J K : Finset (Fin m)}
    (hcard1 : I.card < J.card) (hcard2 : J.card = K.card)
    (hX1 : esX m I < esX m J) (hX2 : esX m J < esX m K) :
    IsCap3 (esPoint m I) (esPoint m J) (esPoint m K) := by
  unfold IsCap3
  simp only [esPoint_zero, esPoint_one]
  have hJK : J ≠ K := fun h => by subst h; linarith
  have hr2 := maxDiff_mem_sdiff_of_card_eq_of_esX_lt hJK hcard2 hX2
  have hy1 : esY m I < esY m J := esY_lt_of_card_lt hcard1
  have hy2 : esY m K < esY m J := esY_gt_of_card_eq_of_maxDiff_mem hJK hcard2 hr2
  nlinarith

lemma isCap3_of_card_lt_lt {m : ℕ} {I J K : Finset (Fin m)}
    (hcard1 : I.card < J.card) (hcard2 : J.card < K.card) :
    IsCap3 (esPoint m I) (esPoint m J) (esPoint m K) := by
  unfold IsCap3
  simp only [esPoint_zero, esPoint_one]
  obtain ⟨hx1, hy1_lo, _⟩ := esX_Y_bounds_of_card_lt (m := m) hcard1
  obtain ⟨hx2, _, hy2_hi⟩ := esX_Y_bounds_of_card_lt (m := m) hcard2
  have hIJ_cast : (I.card : ℝ) + 1 ≤ (J.card : ℝ) := by exact_mod_cast hcard1
  have hJK_cast : (J.card : ℝ) + 1 ≤ (K.card : ℝ) := by exact_mod_cast hcard2
  have hs : 2 * (m : ℝ) - (J.card : ℝ) - (K.card : ℝ) + 1 / 2 <
      2 * (m : ℝ) - (I.card : ℝ) - (J.card : ℝ) - 1 / 2 := by linarith
  have h1 := mul_lt_mul_of_pos_left hy2_hi hx1
  have h2 := mul_lt_mul_of_pos_right hy1_lo hx2
  have h3 : 0 < (esX m J - esX m I) * (esX m K - esX m J) := mul_pos hx1 hx2
  nlinarith

lemma cup_or_cap_of_esX_lt {m : ℕ} {I J K : Finset (Fin m)}
    (hX1 : esX m I < esX m J) (hX2 : esX m J < esX m K) :
    IsCup3 (esPoint m I) (esPoint m J) (esPoint m K) ∨
      IsCap3 (esPoint m I) (esPoint m J) (esPoint m K) := by
  have hle1 : I.card ≤ J.card := card_le_of_esX_le hX1.le
  have hle2 : J.card ≤ K.card := card_le_of_esX_le hX2.le
  rcases eq_or_lt_of_le hle1 with hcard1 | hcard1
  · rcases eq_or_lt_of_le hle2 with hcard2 | hcard2
    · have hIJ : I ≠ J := fun h => by subst h; linarith
      have hJK : J ≠ K := fun h => by subst h; linarith
      have hne := maxDiff_ne_of_card_eq hIJ hJK hcard1 hcard2 hX1 hX2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr (isCap3_of_card_eq_of_maxDiff_lt hIJ hJK hcard1 hcard2 hX1 hX2 hlt)
      · exact Or.inl (isCup3_of_card_eq_of_maxDiff_gt hIJ hJK hcard1 hcard2 hX1 hX2 hgt)
    · exact Or.inl (isCup3_of_card_eq_lt hcard1 hcard2 hX1 hX2)
  · rcases eq_or_lt_of_le hle2 with hcard2 | hcard2
    · exact Or.inr (isCap3_of_card_lt_eq hcard1 hcard2 hX1 hX2)
    · exact Or.inr (isCap3_of_card_lt_lt hcard1 hcard2)

lemma not_collinear_of_esX_lt {m : ℕ} {I J K : Finset (Fin m)}
    (hX1 : esX m I < esX m J) (hX2 : esX m J < esX m K) :
    ¬ Collinear ℝ ({esPoint m I, esPoint m J, esPoint m K} : Set ℝ²) := by
  apply not_collinear_of_cross_ne_zero
  rcases cup_or_cap_of_esX_lt hX1 hX2 with hcup | hcap
  · unfold IsCup3 at hcup
    linarith
  · unfold IsCap3 at hcap
    linarith

/-- The Erdős-Szekeres point set `esFinset m` has no three collinear points. -/
theorem nonTrilinear_esFinset (m : ℕ) : NonTrilinear (esFinset m : Set ℝ²) := by
  intro x hx y hy z hz hxy hyz hxz hcol
  simp only [esFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy hz
  rcases hx with ⟨I, rfl⟩
  rcases hy with ⟨J, rfl⟩
  rcases hz with ⟨K, rfl⟩
  have hIJ : esX m I ≠ esX m J := fun h => hxy (by rw [esX_injective m h])
  have hJK : esX m J ≠ esX m K := fun h => hyz (by rw [esX_injective m h])
  have hIK : esX m I ≠ esX m K := fun h => hxz (by rw [esX_injective m h])
  rcases lt_or_gt_of_ne hIJ with hIJ_lt | hIJ_gt <;>
    rcases lt_or_gt_of_ne hJK with hJK_lt | hJK_gt <;>
    rcases lt_or_gt_of_ne hIK with hIK_lt | hIK_gt
  · exact not_collinear_of_esX_lt hIJ_lt hJK_lt hcol
  · linarith
  · exact not_collinear_of_esX_lt hIK_lt hJK_gt
      (hcol.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto))
  · exact not_collinear_of_esX_lt hIK_gt hIJ_lt
      (hcol.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto))
  · exact not_collinear_of_esX_lt hIJ_gt hIK_lt
      (hcol.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto))
  · exact not_collinear_of_esX_lt hJK_lt hIK_gt
      (hcol.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto))
  · linarith
  · exact not_collinear_of_esX_lt hJK_gt hIJ_gt
      (hcol.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto))

/- ### Part 4: Cup/Cap Chain Bounds and `¬ HasConvexNGon (m + 2) (esFinset m)` -/

lemma not_cup3_and_cap3 {a b c : ℝ²} (h1 : IsCup3 a b c) (h2 : IsCap3 a b c) : False := by
  unfold IsCup3 at h1
  unfold IsCap3 at h2
  linarith

lemma card_le_of_cup_chain {m c : ℕ} (U : Finset (Finset (Fin m))) (hU : U.Nonempty)
    (hcard : ∀ J ∈ U, J.card = c)
    (hcup : ∀ A ∈ U, ∀ B ∈ U, ∀ C ∈ U,
      esX m A < esX m B → esX m B < esX m C → IsCup3 (esPoint m A) (esPoint m B) (esPoint m C)) :
    U.card ≤ c + 1 := by
  obtain ⟨A_max, hA_mem, hA_max⟩ := Finset.exists_max_image U (esX m) hU
  let f : Finset (Fin m) → ℕ := fun J =>
    if h : J ≠ A_max then (maxDiff J A_max h).val else 0
  have hmaps : Set.MapsTo f (U.erase A_max) (A_max.image Fin.val) := by
    intro J hJ
    rcases Finset.mem_erase.mp hJ with ⟨hJA, hJU⟩
    simp only [f, dif_pos hJA, Finset.mem_coe, Finset.mem_image]
    refine ⟨maxDiff J A_max hJA, ?_, rfl⟩
    have hX : esX m J < esX m A_max :=
      lt_of_le_of_ne (hA_max J hJU) (fun h => hJA (esX_injective m h))
    have hc : J.card = A_max.card := (hcard J hJU).trans (hcard A_max hA_mem).symm
    exact (Finset.mem_sdiff.mp (maxDiff_mem_sdiff_of_card_eq_of_esX_lt hJA hc hX)).1
  have h_step : ∀ {I J : Finset (Fin m)} (hIA : I ≠ A_max) (hJA : J ≠ A_max),
      I ∈ U → J ∈ U → esX m I < esX m J →
      maxDiff J A_max hJA < maxDiff I A_max hIA := by
    intro I J hIA hJA hIU hJU hIJ_X
    have hJA_X : esX m J < esX m A_max :=
      lt_of_le_of_ne (hA_max J hJU) (fun h => hJA (esX_injective m h))
    have hIJ : I ≠ J := fun h => by subst h; linarith
    have hc1 : I.card = J.card := (hcard I hIU).trans (hcard J hJU).symm
    have hc2 : J.card = A_max.card := (hcard J hJU).trans (hcard A_max hA_mem).symm
    have hne := maxDiff_ne_of_card_eq hIJ hJA hc1 hc2 hIJ_X hJA_X
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exfalso
      exact not_cup3_and_cap3 (hcup I hIU J hJU A_max hA_mem hIJ_X hJA_X)
        (isCap3_of_card_eq_of_maxDiff_lt hIJ hJA hc1 hc2 hIJ_X hJA_X hlt)
    · rw [maxDiff_trans_of_gt hIJ hJA hIA hgt]
      exact hgt
  have hinj : Set.InjOn f (U.erase A_max) := by
    intro I hI J hJ hEq
    rcases Finset.mem_erase.mp hI with ⟨hIA, hIU⟩
    rcases Finset.mem_erase.mp hJ with ⟨hJA, hJU⟩
    simp only [f, dif_pos hIA, dif_pos hJA] at hEq
    have hEq_fin : maxDiff I A_max hIA = maxDiff J A_max hJA := Fin.ext hEq
    by_contra hIJ
    have hX_ne : esX m I ≠ esX m J := fun h => hIJ (esX_injective m h)
    rcases lt_or_gt_of_ne hX_ne with hlt | hgt
    · exact (h_step hIA hJA hIU hJU hlt).ne' hEq_fin
    · exact (h_step hJA hIA hJU hIU hgt).ne hEq_fin
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_image_of_injective _ Fin.val_injective, hcard A_max hA_mem] at hle
  have hcard_erase := Finset.card_erase_add_one hA_mem
  omega

lemma card_le_of_cap_same_card {m c : ℕ} (W : Finset (Finset (Fin m))) (hW : W.Nonempty)
    (hcard : ∀ J ∈ W, J.card = c)
    (hcap : ∀ A ∈ W, ∀ B ∈ W, ∀ C ∈ W,
      esX m A < esX m B → esX m B < esX m C → IsCap3 (esPoint m A) (esPoint m B) (esPoint m C)) :
    W.card ≤ m - c + 1 := by
  obtain ⟨B_min, hB_mem, hB_min⟩ := Finset.exists_min_image W (esX m) hW
  let g : Finset (Fin m) → ℕ := fun J =>
    if h : B_min ≠ J then (maxDiff B_min J h).val else 0
  have hmaps : Set.MapsTo g (W.erase B_min) ((Finset.univ \ B_min).image Fin.val) := by
    intro J hJ
    rcases Finset.mem_erase.mp hJ with ⟨hJB, hJW⟩
    have hBJ : B_min ≠ J := hJB.symm
    simp only [g, dif_pos hBJ, Finset.mem_coe, Finset.mem_image]
    refine ⟨maxDiff B_min J hBJ, ?_, rfl⟩
    have hX : esX m B_min < esX m J :=
      lt_of_le_of_ne (hB_min J hJW) (fun h => hBJ (esX_injective m h))
    have hc : B_min.card = J.card := (hcard B_min hB_mem).trans (hcard J hJW).symm
    have hmem := maxDiff_mem_sdiff_of_card_eq_of_esX_lt hBJ hc hX
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hmem).2⟩
  have h_step : ∀ {J K : Finset (Fin m)} (hBJ : B_min ≠ J) (hBK : B_min ≠ K),
      J ∈ W → K ∈ W → esX m J < esX m K →
      maxDiff B_min J hBJ < maxDiff B_min K hBK := by
    intro J K hBJ hBK hJW hKW hJK_X
    have hBJ_X : esX m B_min < esX m J :=
      lt_of_le_of_ne (hB_min J hJW) (fun h => hBJ (esX_injective m h))
    have hJK : J ≠ K := fun h => by subst h; linarith
    have hc1 : B_min.card = J.card := (hcard B_min hB_mem).trans (hcard J hJW).symm
    have hc2 : J.card = K.card := (hcard J hJW).trans (hcard K hKW).symm
    have hne := maxDiff_ne_of_card_eq hBJ hJK hc1 hc2 hBJ_X hJK_X
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [maxDiff_trans_of_lt hBJ hJK hBK hlt]
      exact hlt
    · exfalso
      exact not_cup3_and_cap3 (isCup3_of_card_eq_of_maxDiff_gt hBJ hJK hc1 hc2 hBJ_X hJK_X hgt)
        (hcap B_min hB_mem J hJW K hKW hBJ_X hJK_X)
  have hinj : Set.InjOn g (W.erase B_min) := by
    intro J hJ K hK hEq
    rcases Finset.mem_erase.mp hJ with ⟨hJB, hJW⟩
    rcases Finset.mem_erase.mp hK with ⟨hKB, hKW⟩
    have hBJ : B_min ≠ J := hJB.symm
    have hBK : B_min ≠ K := hKB.symm
    simp only [g, dif_pos hBJ, dif_pos hBK] at hEq
    have hEq_fin : maxDiff B_min J hBJ = maxDiff B_min K hBK := Fin.ext hEq
    by_contra hJK
    have hX_ne : esX m J ≠ esX m K := fun h => hJK (esX_injective m h)
    rcases lt_or_gt_of_ne hX_ne with hlt | hgt
    · exact (h_step hBJ hBK hJW hKW hlt).ne hEq_fin
    · exact (h_step hBK hBJ hKW hJW hgt).ne' hEq_fin
  have hle := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard B_min hB_mem] at hle
  have hcard_erase := Finset.card_erase_add_one hB_mem
  omega

lemma card_le_of_cap_chain {m : ℕ} (V : Finset (Finset (Fin m)))
    {I_min I_max : Finset (Fin m)} (hmax_mem : I_max ∈ V)
    (hmin : ∀ J ∈ V, esX m I_min ≤ esX m J)
    (hmax : ∀ J ∈ V, esX m J ≤ esX m I_max)
    (hcap : ∀ A ∈ V, ∀ B ∈ V, ∀ C ∈ V,
      esX m A < esX m B → esX m B < esX m C → IsCap3 (esPoint m A) (esPoint m B) (esPoint m C)) :
    V.card ≤ m - I_min.card + 1 := by
  set c_min := I_min.card
  set c_max := I_max.card
  have hc_le : c_min ≤ c_max := card_le_of_esX_le (hmin I_max hmax_mem)
  have hc_max_le : c_max ≤ m := card_le_m I_max
  let V_lt := V.filter (fun J => J.card < c_max)
  let V_high := V.filter (fun J => J.card = c_max)
  have hV_union : V = V_lt ∪ V_high := by
    ext J
    simp only [V_lt, V_high, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hJ => ?_, fun hJ => by rcases hJ with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    have hle : J.card ≤ c_max := card_le_of_esX_le (hmax J hJ)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inr ⟨hJ, heq⟩
    · exact Or.inl ⟨hJ, hlt⟩
  have hV_disj : Disjoint V_lt V_high := by
    rw [Finset.disjoint_filter]
    intro J _ h1 h2
    omega
  have hV_card : V.card = V_lt.card + V_high.card := by
    rw [hV_union, Finset.card_union_of_disjoint hV_disj]
  have hV_lt_maps : Set.MapsTo (Finset.card : Finset (Fin m) → ℕ) V_lt (Finset.Ico c_min c_max) := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hJV, hJlt⟩
    exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨card_le_of_esX_le (hmin J hJV), hJlt⟩)
  have hV_lt_inj : Set.InjOn (Finset.card : Finset (Fin m) → ℕ) V_lt := by
    intro I hI J hJ hEq
    rcases Finset.mem_filter.mp hI with ⟨hIV, hIlt⟩
    rcases Finset.mem_filter.mp hJ with ⟨hJV, hJlt⟩
    by_contra hIJ
    have hX_ne : esX m I ≠ esX m J := fun h => hIJ (esX_injective m h)
    rcases lt_or_gt_of_ne hX_ne with hlt | hgt
    · have hJ_X : esX m J < esX m I_max := esX_lt_of_card_lt hJlt
      exact not_cup3_and_cap3 (isCup3_of_card_eq_lt hEq hJlt hlt hJ_X)
        (hcap I hIV J hJV I_max hmax_mem hlt hJ_X)
    · have hI_X : esX m I < esX m I_max := esX_lt_of_card_lt hIlt
      exact not_cup3_and_cap3 (isCup3_of_card_eq_lt hEq.symm hIlt hgt hI_X)
        (hcap J hJV I hIV I_max hmax_mem hgt hI_X)
  have hV_lt_le : V_lt.card ≤ c_max - c_min := by
    have h := Finset.card_le_card_of_injOn (Finset.card : Finset (Fin m) → ℕ) hV_lt_maps hV_lt_inj
    simpa using h
  have hV_high_nonempty : V_high.Nonempty := ⟨I_max, Finset.mem_filter.mpr ⟨hmax_mem, rfl⟩⟩
  have hV_high_le : V_high.card ≤ m - c_max + 1 := by
    apply card_le_of_cap_same_card V_high hV_high_nonempty
    · intro J hJ
      exact (Finset.mem_filter.mp hJ).2
    · intro A hA B hB C hC h1 h2
      exact hcap A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
        C (Finset.mem_filter.mp hC).1 h1 h2
  omega

open Classical in
lemma card_le_of_convexIndep_image {m : ℕ} (T : Finset (Finset (Fin m)))
    (hconv : ConvexIndep (T.image (esPoint m) : Set ℝ²)) :
    T.card ≤ m + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  obtain ⟨I_min, hmin_mem, hmin⟩ := Finset.exists_min_image T (esX m) hT
  obtain ⟨I_max, hmax_mem, hmax⟩ := Finset.exists_max_image T (esX m) hT
  set c_min := I_min.card
  have hc_min_le : c_min ≤ m := card_le_m I_min
  let U := T.filter (fun J => J = I_min ∨
    (esX m I_min < esX m J ∧ esX m J < esX m I_max ∧
      IsCup3 (esPoint m I_min) (esPoint m J) (esPoint m I_max)))
  let V := T.filter (fun J => J = I_min ∨ J = I_max ∨
    (esX m I_min < esX m J ∧ esX m J < esX m I_max ∧
      IsCap3 (esPoint m I_min) (esPoint m J) (esPoint m I_max)))
  have h_sub_union : T ⊆ U ∪ V := by
    intro J hJ
    simp only [U, V, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : J = I_min
    · exact Or.inl ⟨hJ, Or.inl h1⟩
    by_cases h2 : J = I_max
    · exact Or.inr ⟨hJ, Or.inr (Or.inl h2)⟩
    have hX1 : esX m I_min < esX m J :=
      lt_of_le_of_ne (hmin J hJ) (fun h => h1 (esX_injective m h.symm))
    have hX2 : esX m J < esX m I_max :=
      lt_of_le_of_ne (hmax J hJ) (fun h => h2 (esX_injective m h))
    rcases cup_or_cap_of_esX_lt hX1 hX2 with hcup | hcap
    · exact Or.inl ⟨hJ, Or.inr ⟨hX1, hX2, hcup⟩⟩
    · exact Or.inr ⟨hJ, Or.inr (Or.inr ⟨hX1, hX2, hcap⟩)⟩
  have hmin_UV : I_min ∈ U ∩ V := by
    simp only [U, V, Finset.mem_inter, Finset.mem_filter]
    exact ⟨⟨hmin_mem, Or.inl trivial⟩, ⟨hmin_mem, Or.inl trivial⟩⟩
  have h_mem_S : ∀ J ∈ T, esPoint m J ∈ (T.image (esPoint m) : Set ℝ²) := by
    intro J hJ
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hJ)
  have hU_card_eq : ∀ J ∈ U, J.card = c_min := by
    intro J hJ
    rcases Finset.mem_filter.mp hJ with ⟨hJT, rfl | ⟨hX1, hX2, hcup⟩⟩
    · rfl
    · have hle1 : c_min ≤ J.card := card_le_of_esX_le hX1.le
      have hle2 : J.card ≤ I_max.card := card_le_of_esX_le hX2.le
      rcases eq_or_lt_of_le hle1 with heq | hlt
      · exact heq.symm
      · rcases eq_or_lt_of_le hle2 with heq2 | hlt2
        · exact (not_cup3_and_cap3 hcup (isCap3_of_card_lt_eq hlt heq2 hX1 hX2)).elim
        · exact (not_cup3_and_cap3 hcup (isCap3_of_card_lt_lt hlt hlt2)).elim
  have hU_cup : ∀ A ∈ U, ∀ B ∈ U, ∀ C ∈ U,
      esX m A < esX m B → esX m B < esX m C → IsCup3 (esPoint m A) (esPoint m B) (esPoint m C) := by
    intro A hA B hB C hC hX1 hX2
    rcases Finset.mem_filter.mp hA with ⟨hAT, _⟩
    rcases Finset.mem_filter.mp hB with ⟨hBT, rfl | ⟨hBX1, hBX2, hBcup⟩⟩
    · linarith [hmin A hAT]
    rcases Finset.mem_filter.mp hC with ⟨hCT, _⟩
    rcases cup_or_cap_of_esX_lt hX1 hX2 with hcup | hcap
    · exact hcup
    · exfalso
      exact not_cup_and_cap_of_convexIndep hconv
        (h_mem_S I_min hmin_mem) (h_mem_S B hBT) (h_mem_S I_max hmax_mem)
        (h_mem_S A hAT) (h_mem_S C hCT)
        hBX1 hBX2 hX1 hX2 hBcup hcap
  have hU_le : U.card ≤ c_min + 1 := by
    have hU_nonempty : U.Nonempty := ⟨I_min, (Finset.mem_inter.mp hmin_UV).1⟩
    exact card_le_of_cup_chain U hU_nonempty hU_card_eq hU_cup
  have hV_cap : ∀ A ∈ V, ∀ B ∈ V, ∀ C ∈ V,
      esX m A < esX m B → esX m B < esX m C → IsCap3 (esPoint m A) (esPoint m B) (esPoint m C) := by
    intro A hA B hB C hC hX1 hX2
    rcases Finset.mem_filter.mp hA with ⟨hAT, _⟩
    rcases Finset.mem_filter.mp hC with ⟨hCT, _⟩
    rcases Finset.mem_filter.mp hB with ⟨hBT, rfl | rfl | ⟨hBX1, hBX2, hBcap⟩⟩
    · linarith [hmin A hAT]
    · linarith [hmax C hCT]
    rcases cup_or_cap_of_esX_lt hX1 hX2 with hcup | hcap
    · exfalso
      exact not_cup_and_cap_of_convexIndep hconv
        (h_mem_S A hAT) (h_mem_S B hBT) (h_mem_S C hCT)
        (h_mem_S I_min hmin_mem) (h_mem_S I_max hmax_mem)
        hX1 hX2 hBX1 hBX2 hcup hBcap
    · exact hcap
  have hV_le : V.card ≤ m - c_min + 1 := by
    apply card_le_of_cap_chain V
      (Finset.mem_filter.mpr ⟨hmax_mem, Or.inr (Or.inl rfl)⟩)
      (fun J hJ => hmin J (Finset.mem_filter.mp hJ).1)
      (fun J hJ => hmax J (Finset.mem_filter.mp hJ).1)
      hV_cap
  have h_union_card : T.card ≤ (U ∪ V).card := Finset.card_le_card h_sub_union
  have h_inter_card : 1 ≤ (U ∩ V).card := Finset.card_pos.mpr ⟨I_min, hmin_UV⟩
  have h_add := Finset.card_union_add_card_inter U V
  omega

/-- The Erdős-Szekeres point set `esFinset m` contains no convex `(m + 2)`-gon. -/
theorem not_hasConvexNGon_esFinset (m : ℕ) :
    ¬ HasConvexNGon (m + 2) (esFinset m : Set ℝ²) := by
  rintro ⟨S, hScard, hSsub, hSconv⟩
  let T : Finset (Finset (Fin m)) := Finset.univ.filter (fun I => esPoint m I ∈ S)
  have hT_image : T.image (esPoint m) = S := by
    ext p
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨I, hp, rfl⟩
      exact hp
    · have hp_es : p ∈ (esFinset m : Set ℝ²) := hSsub hp
      simp only [esFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hp_es
      rcases hp_es with ⟨I, rfl⟩
      exact ⟨I, hp, rfl⟩
  have hT_card : T.card = m + 2 := by
    rw [← hScard, ← hT_image, Finset.card_image_of_injective _ (esPoint_injective m)]
  have hT_le : T.card ≤ m + 1 := by
    apply card_le_of_convexIndep_image T
    rwa [hT_image]
  omega

/-- **Erdős Problem 107 Lower Bound**: for all `n ≥ 3` and all `N ≤ 2 ^ (n - 2)`, there exists
a finite set `pts` of `N` points in `ℝ²`, no three collinear, containing no convex `n`-gon. -/
theorem erdos_107_lower_bound (n N : ℕ) (hn : 3 ≤ n) (hN : N ≤ 2 ^ (n - 2)) :
    ∃ pts : Finset ℝ²,
      pts.card = N ∧ NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n (pts : Set ℝ²) := by
  set m := n - 2
  have hN_le : N ≤ (esFinset m).card := by
    rw [card_esFinset m]
    exact hN
  obtain ⟨pts, hpts_sub, hpts_card⟩ := Finset.exists_subset_card_eq hN_le
  refine ⟨pts, hpts_card, ?_, ?_⟩
  · exact Set.Triplewise.mono (Finset.coe_subset.mpr hpts_sub) (nonTrilinear_esFinset m)
  · rintro ⟨S, hScard, hSsub, hSconv⟩
    have hn_eq : n = m + 2 := by omega
    rw [hn_eq] at hScard
    apply not_hasConvexNGon_esFinset m
    exact ⟨S, hScard, hSsub.trans (Finset.coe_subset.mpr hpts_sub), hSconv⟩





end Erdos107
