import Submission.KernelBounds
import Submission.UltraPSD

/-!
# Finite combinatorial and weighted-sign estimates

These lemmas avoid both graph coloring and spectral theory.  The independent
set is chosen maximally, and the spherical estimate is a finite-sum identity.
-/

namespace SumPrime
namespace AbstractHelpers

open scoped BigOperators

variable {ι σ : Type*} [Fintype ι] [Fintype σ]

lemma sign_sq (e : ℝ) (he : e = 1 ∨ e = -1) : e ^ 2 = 1 := by
  rcases he with rfl | rfl <;> norm_num

lemma weighted_sign_sum (c : σ → ℝ) (e : σ → ι → ℝ) :
    (∑ i, ∑ j, ∑ p, c p * e p i * e p j) =
      ∑ p, c p * (∑ i, e p i) ^ 2 := by
  calc
    _ = ∑ i, ∑ p, ∑ j, c p * e p i * e p j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ p, ∑ i, ∑ j, c p * e p i * e p j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
      ring

lemma weighted_sign_square_sum (c : σ → ℝ) (e : σ → ι → ℝ) :
    (∑ i, ∑ j, (∑ p, c p * e p i * e p j) ^ 2) =
      ∑ p, ∑ q, c p * c q * (∑ i, e p i * e q i) ^ 2 := by
  have hterm (i j : ι) :
      (∑ p, c p * e p i * e p j) ^ 2 =
        ∑ p, ∑ q, c p * c q * (e p i * e q i) * (e p j * e q j) := by
    rw [pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    ring
  simp_rw [hterm]
  calc
    _ = ∑ i, ∑ p, ∑ q, ∑ j,
        c p * c q * (e p i * e q i) * (e p j * e q j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ = ∑ p, ∑ q, ∑ i, ∑ j,
        c p * c q * (e p i * e q i) * (e p j * e q j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
      ring

/-- The elementary weighted-sign spherical bound.  The off-diagonal hypothesis
is written without division so it is particularly convenient for estimates. -/
theorem weighted_sign_card_bound (hs : 1 ≤ Fintype.card σ)
    (c : σ → ℝ) (e : σ → ι → ℝ)
    (hc : ∀ p, 0 ≤ c p) (he : ∀ p i, e p i = 1 ∨ e p i = -1)
    (hT : 0 < ∑ p, c p)
    (hoff : ∀ i j, i ≠ j →
      2 * (Fintype.card σ : ℝ) * (∑ p, c p * e p i * e p j) ≤ ∑ p, c p) :
    (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card σ : ℝ) := by
  classical
  let m : ℝ := Fintype.card ι
  let s : ℝ := Fintype.card σ
  let T : ℝ := ∑ p, c p
  let K : ι → ι → ℝ := fun i j => ∑ p, c p * e p i * e p j
  have hs' : 1 ≤ s := by
    change (1 : ℝ) ≤ (Fintype.card σ : ℝ)
    exact_mod_cast hs
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hT' : 0 < T := hT
  have hdiag : ∀ i, K i i = T := by
    intro i
    apply Finset.sum_congr rfl
    intro p hp
    have h := sign_sq (e p i) (he p i)
    calc
      c p * e p i * e p i = c p * (e p i) ^ 2 := by ring
      _ = c p := by rw [h, mul_one]
  have hlow : ∀ i j, -T ≤ K i j := by
    intro i j
    change -(∑ p, c p) ≤ ∑ p, c p * e p i * e p j
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro p hp
    rcases he p i with hi | hi <;> rcases he p j with hj | hj <;>
      rw [hi, hj] <;> nlinarith [hc p]
  have hsum : 0 ≤ ∑ i, ∑ j, K i j := by
    rw [show (∑ i, ∑ j, K i j) = ∑ p, c p * (∑ i, e p i) ^ 2 from
      weighted_sign_sum c e]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hc p) (sq_nonneg _)
  have hsq : m ^ 2 * (∑ p, (c p) ^ 2) ≤ ∑ i, ∑ j, (K i j) ^ 2 := by
    rw [show (∑ i, ∑ j, (K i j) ^ 2) =
      ∑ p, ∑ q, c p * c q * (∑ i, e p i * e q i) ^ 2 from
      weighted_sign_square_sum c e]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hself : (∑ i, e p i * e p i) = m := by
      simp only [← pow_two, sign_sq _ (he p _), Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, m]
    calc
      m ^ 2 * c p ^ 2 = c p * c p * (∑ i, e p i * e p i) ^ 2 := by
        rw [hself]
        ring
      _ ≤ ∑ q, c p * c q * (∑ i, e p i * e q i) ^ 2 :=
        Finset.single_le_sum
          (fun q _ => mul_nonneg (mul_nonneg (hc p) (hc q))
            (sq_nonneg (∑ i, e p i * e q i)))
          (Finset.mem_univ p)
  have hcs : T ^ 2 ≤ s * ∑ p, c p ^ 2 := by
    simpa [T, s, mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset σ) c (fun _ => (1 : ℝ)))
  have hsq' : m ^ 2 * T ^ 2 ≤ s * (∑ i, ∑ j, K i j ^ 2) := by
    have h₁ := mul_le_mul_of_nonneg_left hcs (sq_nonneg m)
    have h₂ := mul_le_mul_of_nonneg_left hsq (show 0 ≤ s by linarith)
    nlinarith
  have hpoly : ∀ i j,
      (K i j + T) * (2 * s * K i j - T) ≤
        if i = j then 4 * s * T ^ 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, hdiag]
      nlinarith [sq_nonneg T]
    · rw [if_neg hij]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hlow i j])
        (by have h := hoff i j hij; change 2 * s * K i j ≤ T at h; linarith)
  have hu := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) => hpoly i j
  have hexpand :
      (∑ i, ∑ j, (K i j + T) * (2 * s * K i j - T)) =
        2 * s * (∑ i, ∑ j, K i j ^ 2) +
          ((2 * s - 1) * T) * (∑ i, ∑ j, K i j) - m ^ 2 * T ^ 2 := by
    calc
      _ = ∑ i, ∑ j, (2 * s * K i j ^ 2 +
          ((2 * s - 1) * T) * K i j - T ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [m]
        ring
  rw [hexpand] at hu
  have hu' : 2 * s * (∑ i, ∑ j, K i j ^ 2) +
      ((2 * s - 1) * T) * (∑ i, ∑ j, K i j) - m ^ 2 * T ^ 2 ≤
        4 * s * m * T ^ 2 := by
    simpa [m, mul_assoc, mul_left_comm, mul_comm] using hu
  have hcross : 0 ≤ ((2 * s - 1) * T) * (∑ i, ∑ j, K i j) :=
    mul_nonneg (mul_nonneg (by linarith) hT'.le) hsum
  have hmain : m ^ 2 * T ^ 2 ≤ 4 * s * m * T ^ 2 := by linarith
  have hTsq : 0 < T ^ 2 := sq_pos_of_pos hT'
  have hm' : m ^ 2 ≤ 4 * s * m := (mul_le_mul_iff_left₀ hTsq).mp hmain
  change m ≤ 4 * s
  nlinarith

/-- A maximal independent subset covers a finite set by closed neighborhoods.
The relation is allowed to contain loops; independence only concerns distinct
vertices. -/
theorem independent_cover [DecidableEq ι] (V : Finset ι)
    (R : ι → ι → Prop) [DecidableRel R]
    (hR : ∀ i j, R i j → R j i) (D : ℕ)
    (hdegree : ∀ i, (Finset.univ.filter (R i)).card ≤ D) :
    ∃ U : Finset ι, U ⊆ V ∧
      (∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ R i j) ∧
      V.card ≤ (D + 1) * U.card := by
  classical
  let P : Finset (Finset ι) := V.powerset.filter
    (fun U => ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ R i j)
  have hP : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨U, hU, hmax⟩ := Finset.exists_max_image P Finset.card hP
  have hUV : U ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
  have hUi : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ R i j :=
    (Finset.mem_filter.mp hU).2
  have hcover : V ⊆ U.biUnion (fun i => insert i (Finset.univ.filter (R i))) := by
    intro j hj
    by_cases hjU : j ∈ U
    · exact Finset.mem_biUnion.mpr ⟨j, hjU, Finset.mem_insert_self _ _⟩
    · have hex : ∃ i ∈ U, R i j := by
        by_contra! hnone
        have hins : insert j U ∈ P := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj hUV), ?_⟩
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with haj | ha
          · subst a
            rcases Finset.mem_insert.mp hb with hbj | hb
            · exact (hab hbj.symm).elim
            · exact fun hr => hnone b hb (hR j b hr)
          · rcases Finset.mem_insert.mp hb with hbj | hb
            · subst b
              exact hnone a ha
            · exact hUi a ha b hb hab
        have hc := hmax (insert j U) hins
        rw [Finset.card_insert_of_notMem hjU] at hc
        omega
      obtain ⟨i, hi, hij⟩ := hex
      exact Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩)⟩
  refine ⟨U, hUV, hUi, ?_⟩
  calc
    V.card ≤ (U.biUnion (fun i => insert i (Finset.univ.filter (R i)))).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ i ∈ U, (insert i (Finset.univ.filter (R i))).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ U, (D + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hdegree i) 1)
    _ = (D + 1) * U.card := by simp [Nat.mul_comm]

end AbstractHelpers
end SumPrime
