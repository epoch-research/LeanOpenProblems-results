import Submission.TreeBase

/-! Product bounds for the digits in a window. -/
namespace Erdos66.Book
open Finset Real

variable {B : Book} {q : Params} {a b : ℕ}

theorem Window.active_sub (h : B.Window q a b) : B.active a ⊆ B.band a b :=
  Ico_subset_Ico_right h.upper

theorem Window.other_sub (h : B.Window q a b) : B.active b ⊆ B.band a b :=
  Ico_subset_Ico_left h.lower

theorem Window.common_sub (h : B.Window q a b) : B.common a b ⊆ B.band a b :=
  Ico_subset_Ico h.lower h.upper

theorem Window.len (h : B.Window q a b) {I : Finset ℕ} (hi : I ⊆ B.band a b) :
    I.card ≤ q.L :=
  (card_le_card hi).trans h.length

theorem Window.bran_le (h : B.Window q a b) {I : Finset ℕ} (hi : I ⊆ B.band a b) :
    B.bran I ≤ q.G := by
  refine le_trans ?_ h.bound
  exact prod_le_prod_of_subset_of_one_le' hi fun i hm _ ↦ Nat.mul_pos (by decide) (h.cap1 i hm)

theorem Window.g_prod (h : B.Window q a b) {I : Finset ℕ} (hi : I ⊆ B.band a b) :
    ∏ i ∈ I, (B.des i).g ≤ (q.G : ℝ) := by
  refine le_trans ?_ (Nat.cast_le.mpr (h.bran_le hi))
  rw [bran, Nat.cast_prod]
  refine prod_le_prod (fun i hm ↦ zero_le_one.trans (h.good i (hi hm)).one) ?_
  intro i hm
  exact (h.cap2 i (hi hm)).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by decide)))

private lemma Window.S_pos (h : B.Window q a b) {i : ℕ} (hi : i ∈ B.band a b) :
    0 < (B.des i).S.card := by
  refine Nat.pos_of_ne_zero fun hz ↦ ?_
  have h1 := (h.good i hi).one
  norm_num [Design.g, hz] at h1

theorem Window.labels_nonempty (h : B.Window q a b) {i : ℕ} (hi : i ∈ B.band a b) :
    (B.des i).labels.Nonempty :=
  (card_pos.mp (h.S_pos hi)).image _

theorem Window.theta_pos (h : B.Window q a b) : 0 < B.θ a := by
  refine prod_pos fun i hi ↦ div_pos ?_ (Nat.cast_pos.mpr (B.prime i).pos)
  exact Nat.cast_pos.mpr (h.S_pos (h.active_sub hi))

/-- Each active digit contributes its design factor `g ≥ 1` to `θ² P / C`. -/
theorem Window.theta_sq (h : B.Window q a b) : (B.C a : ℝ) ≤ B.θ a ^ 2 * B.P a := by
  have hP : B.P a = B.C a * B.moduli (B.active a) :=
    (prod_range_mul_prod_Ico B.D (h.lower.trans h.overlap)).symm
  have hg : 1 ≤ B.θ a ^ 2 * (B.moduli (B.active a) : ℝ) := by
    rw [θ, ← prod_pow, moduli, Nat.cast_prod, ← prod_mul_distrib]
    refine one_le_prod fun i hi ↦ ?_
    have hd : (B.D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (B.prime i).ne_zero
    rw [div_pow, sq (B.D i : ℝ), ← div_div, div_mul_cancel₀ _ hd]
    exact (h.good i (h.active_sub hi)).one
  rw [hP, Nat.cast_mul, mul_left_comm]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) hg

private lemma log_moduli (B : Book) (I : Finset ℕ) :
    log (B.moduli I) = ∑ i ∈ I, log (B.D i) := by
  rw [moduli, Nat.cast_prod]
  exact log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (B.prime i).ne_zero

private lemma sum_log_Ico (B : Book) {m n : ℕ} (hmn : m ≤ n) :
    ∑ i ∈ Ico m n, log (B.D i) = log (B.base n) - log (B.base m) := by
  simp only [base, log_moduli]
  exact sum_Ico_eq_sub (fun i ↦ log (B.D i)) hmn

/-- The two ends outside the common digits have small combined modulus. -/
theorem Window.unshared (h : B.Window q a b) (h' : B.Window q b b) (hc : q.Close a b) :
    (B.moduli (B.band a b \ B.common a b) : ℝ) ≤ exp (q.β * b / 20) := by
  have ends : B.band a b \ B.common a b =
      Ico (B.lo a) (B.lo b) ∪ Ico (B.hi a) (B.hi b) := by
    have := h.lower
    have := h.upper
    have := h.overlap
    ext i
    simp only [band, common, mem_sdiff, mem_Ico, mem_union]
    omega
  have hd : Disjoint (Ico (B.lo a) (B.lo b)) (Ico (B.hi a) (B.hi b)) :=
    disjoint_left.mpr fun _ hi hj ↦
      (mem_Ico.mp hi).2.not_ge (h.overlap.trans (mem_Ico.mp hj).1)
  rw [← log_le_iff_le_exp (Nat.cast_pos.mpr (B.moduli_pos _)), ends, log_moduli, sum_union hd,
    sum_log_Ico B h.lower, sum_log_Ico B h.upper]
  have hC : log (B.C b) - log (B.C a) ≤ 2/100 * q.β * b := by
    linarith only [h.lowLo, h'.lowHi]
  have hP : log (B.P b) - log (B.P a) ≤ (3/2 + 2/100) * q.α * b := by
    linarith only [h.topHi, h'.topLo, hc.2]
  refine (add_le_add hC hP).trans ?_
  unfold Params.α
  linarith only [mul_nonneg q.hb.le (Nat.cast_nonneg (α := ℝ) b)]

end Erdos66.Book
