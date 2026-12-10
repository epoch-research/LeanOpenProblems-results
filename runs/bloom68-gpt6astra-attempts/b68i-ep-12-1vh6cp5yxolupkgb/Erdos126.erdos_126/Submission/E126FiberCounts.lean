import Submission.E126FiberBasic

/-! Counting active fibers: opposite-sign pairs count depth exactly, while all
pairs are bounded by the number of related levels. -/
namespace E126Architecture
open Finset Interfaces
attribute [local instance] Classical.propDecidable

namespace ThresholdData
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
variable {F : I → I → ℝ} (T : ThresholdData (P := P) F)

lemma sum_active_pair (p : P) (h : ℕ) (i j : I) :
    (∑ s ∈ T.activeFibers p h, if i ∈ s ∧ j ∈ s then (1 : ℝ) else 0) =
      if T.rel p h i j ∧ T.fiber p h i ∈ T.activeFibers p h then 1 else 0 := by
  classical
  by_cases ha : T.fiber p h i ∈ T.activeFibers p h
  · rw [sum_eq_single (T.fiber p h i)]
    · simp [ha, (T.rel_equiv p h).refl i]
    · intro s hs hne
      have hi : i ∉ s := fun hi ↦ hne (T.fiber_eq_of_active_mem p h s hs i hi)
      simp [hi]
    · exact fun hn ↦ (hn ha).elim
  · have hz : ∀ s ∈ T.activeFibers p h,
        (if i ∈ s ∧ j ∈ s then (1 : ℝ) else 0) = 0 := by
      intro s hs
      have hi : i ∉ s := by
        intro hi
        exact ha ((T.fiber_eq_of_active_mem p h s hs i hi) ▸ hs)
      simp [hi]
    rw [sum_eq_zero hz]
    simp [ha]

lemma sum_active_pair_le (p : P) (h : ℕ) (i j : I) :
    (∑ s ∈ T.activeFibers p h, if i ∈ s ∧ j ∈ s then (1 : ℝ) else 0) ≤
      if T.rel p h i j then 1 else 0 := by
  rw [T.sum_active_pair]
  by_cases hr : T.rel p h i j
  · simp only [hr, true_and, ite_true]
    split <;> norm_num
  · simp [hr]

lemma sum_active_opposite (p : P) (h : ℕ) (hh : h ∈ Icc 1 (T.height p)) (i j : I) :
    (∑ s ∈ T.activeFibers p h,
      if i ∈ s ∧ j ∈ s ∧ T.sign p i ≠ T.sign p j then (1 : ℝ) else 0) =
      if h ≤ T.depth p i j then 1 else 0 := by
  classical
  have ht := T.threshold p h i j (by have := (mem_Icc.mp hh).1; omega) (mem_Icc.mp hh).2
  by_cases hs : T.sign p i ≠ T.sign p j
  · simp only [ne_eq, hs, not_false_eq_true, and_true]
    rw [T.sum_active_pair]
    by_cases hr : T.rel p h i j
    · have ha := (T.active_fiber_iff p h i).mpr ⟨j, hr, hs⟩
      simp [hr, ha, ht.mpr ⟨hr, hs⟩]
    · have hd : ¬h ≤ T.depth p i j := fun hd ↦ hr (ht.mp hd).1
      simp [hr, hd]
  · have hd : ¬h ≤ T.depth p i j := fun hd ↦ hs (ht.mp hd).2
    simp [hs, hd]

lemma family_pair_le_common (p : P) (i j : I) :
    (∑ c, if i ∈ T.family.carrier p c ∧ j ∈ T.family.carrier p c then (1 : ℝ) else 0) ≤
      (commonLevelCount (T.height p) (T.rel p) i j : ℝ) := by
  rw [T.sum_family_carrier p (fun s ↦ if i ∈ s ∧ j ∈ s then (1 : ℝ) else 0),
    commonLevelCount_eq, ← Finset.sum_boole]
  exact sum_le_sum fun h _ ↦ T.sum_active_pair_le p h i j

lemma family_opposite_depth (p : P) (i j : I) :
    (∑ c, if i ∈ T.family.carrier p c ∧ j ∈ T.family.carrier p c ∧
      T.sign p i ≠ T.sign p j then (1 : ℝ) else 0) = T.depth p i j := by
  rw [T.sum_family_carrier p (fun s ↦
    if i ∈ s ∧ j ∈ s ∧ T.sign p i ≠ T.sign p j then (1 : ℝ) else 0)]
  calc
    _ = ∑ h ∈ Icc 1 (T.height p), if h ≤ T.depth p i j then (1 : ℝ) else 0 := by
      exact sum_congr rfl fun h hh ↦ T.sum_active_opposite p h hh i j
    _ = _ := fiber_level_count _ _ (T.depth_le p i j)

lemma F_eq_opposite_occurrences (i j : I) :
    F i j = ∑ p, ∑ c, T.weight p *
      (if i ∈ T.family.carrier p c ∧ j ∈ T.family.carrier p c ∧
        T.sign p i ≠ T.sign p j then (1 : ℝ) else 0) := by
  simp_rw [← mul_sum, T.family_opposite_depth]
  exact T.pair_log i j

end ThresholdData

/-- The two orientations of a mixed-sign pair give twice the product of the
cardinalities of its sign classes. -/
lemma fiber_opposite_pairs {I : Type*} [Fintype I] [DecidableEq I]
    (s : Finset I) (σ : I → Bool) :
    (∑ i, ∑ j, if i ∈ s ∧ j ∈ s ∧ σ i ≠ σ j then (1 : ℝ) else 0) =
      2 * ((s.filter (fun i ↦ σ i = true)).card : ℝ) *
        ((s.filter (fun i ↦ σ i = false)).card : ℝ) := by
  classical
  let a : I → ℝ := fun i ↦ if i ∈ s ∧ σ i = true then 1 else 0
  let b : I → ℝ := fun i ↦ if i ∈ s ∧ σ i = false then 1 else 0
  have hp (i j : I) :
      (if i ∈ s ∧ j ∈ s ∧ σ i ≠ σ j then (1 : ℝ) else 0) =
        a i * b j + b i * a j := by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      cases hsi : σ i <;> cases hsj : σ j <;> simp [a, b, hi, hj, hsi, hsj]
  have hc (v : Bool) :
      (∑ i, if i ∈ s ∧ σ i = v then (1 : ℝ) else 0) =
        ((s.filter (fun i ↦ σ i = v)).card : ℝ) := by
    rw [sum_boole]
    congr 2
    ext i
    simp
  calc
    _ = (∑ i, a i) * (∑ j, b j) + (∑ i, b i) * (∑ j, a j) := by
      simp_rw [hp, sum_add_distrib, ← mul_sum, ← sum_mul]
    _ = _ := by dsimp [a, b]; rw [hc true, hc false]; ring

namespace Interfaces.SignedLaminarFamily
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
variable (G : SignedLaminarFamily I P)

lemma signed_product (p : P) (c : Fin (G.count p)) (i j : I) :
    G.signed p c i * G.signed p c j =
      (if i ∈ G.carrier p c ∧ j ∈ G.carrier p c then (1 : ℝ) else 0) -
      2 * (if i ∈ G.carrier p c ∧ j ∈ G.carrier p c ∧ G.sign p i ≠ G.sign p j
        then (1 : ℝ) else 0) := by
  classical
  by_cases hi : i ∈ G.carrier p c <;> by_cases hj : j ∈ G.carrier p c <;>
    cases hsi : G.sign p i <;> cases hsj : G.sign p j <;>
      norm_num [signed, signReal, hi, hj, hsi, hsj]

lemma primeGram_eq_counts (p : P) (i j : I) :
    G.primeGram p i j =
      G.weight p * (∑ c, if i ∈ G.carrier p c ∧ j ∈ G.carrier p c then (1 : ℝ) else 0) -
      2 * (G.weight p * (∑ c,
        if i ∈ G.carrier p c ∧ j ∈ G.carrier p c ∧ G.sign p i ≠ G.sign p j
        then (1 : ℝ) else 0)) := by
  unfold primeGram
  simp_rw [mul_assoc, G.signed_product]
  simp only [mul_sub, sum_sub_distrib, ← mul_sum]
  ring

lemma oppositeMass_pair_sum :
    (∑ i, ∑ j, ∑ p, ∑ c, G.weight p *
      (if i ∈ G.carrier p c ∧ j ∈ G.carrier p c ∧ G.sign p i ≠ G.sign p j
        then (1 : ℝ) else 0)) = 2 * G.oppositeMass := by
  classical
  calc
    _ = ∑ p, ∑ c, G.weight p *
        (∑ i, ∑ j, if i ∈ G.carrier p c ∧ j ∈ G.carrier p c ∧ G.sign p i ≠ G.sign p j
          then (1 : ℝ) else 0) := by
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      simp only [mul_sum]
    _ = 2 * G.oppositeMass := by
      simp_rw [fiber_opposite_pairs]
      unfold oppositeMass
      simp only [mul_sum]
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro c _
      ring

end Interfaces.SignedLaminarFamily

namespace ThresholdData
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
variable {F : I → I → ℝ} (T : ThresholdData (P := P) F)

lemma family_pair_mass : (∑ i, ∑ j, F i j) / 2 = T.family.oppositeMass := by
  have h : (∑ i, ∑ j, F i j) = 2 * T.family.oppositeMass := by
    simp_rw [T.F_eq_opposite_occurrences]
    exact T.family.oppositeMass_pair_sum
  linarith

lemma family_Z_eq (i j : I) :
    T.family.Z i j =
      (∑ p, T.weight p * (∑ c, if i ∈ T.family.carrier p c ∧ j ∈ T.family.carrier p c
        then (1 : ℝ) else 0)) - 2 * F i j := by
  unfold SignedLaminarFamily.Z
  simp_rw [SignedLaminarFamily.primeGram_eq_counts]
  change (∑ p, (T.weight p * (∑ c, if i ∈ T.family.carrier p c ∧ j ∈ T.family.carrier p c
    then (1 : ℝ) else 0) - 2 * (T.weight p *
    (∑ c, if i ∈ T.family.carrier p c ∧ j ∈ T.family.carrier p c ∧ T.sign p i ≠ T.sign p j
      then (1 : ℝ) else 0)))) = _
  simp_rw [T.family_opposite_depth]
  rw [sum_sub_distrib, ← mul_sum, ← T.pair_log]

lemma family_offdiag_nonpos (i j : I) (hij : i ≠ j) : T.family.Z i j ≤ 0 := by
  rw [T.family_Z_eq]
  have hb : (∑ p, T.weight p * (∑ c,
      if i ∈ T.family.carrier p c ∧ j ∈ T.family.carrier p c then (1 : ℝ) else 0)) ≤
      ∑ p, T.weight p * (commonLevelCount (T.height p) (T.rel p) i j : ℝ) :=
    sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
      (T.family_pair_le_common p i j) (T.weight_nonneg p)
  linarith [T.common_bound i j hij]

end ThresholdData
end E126Architecture
