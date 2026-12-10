import Submission.ModularOrbit
import Submission.LaminarKernel

/-!
# Arithmetic signed kernels

Finite modular sign-orbits form a laminar family.  This file constructs the
family, including a globally consistent sign, and identifies its signed and
distance kernels with truncated sums of divisibility indicators.
-/

noncomputable section

namespace Erdos126Aux

open scoped BigOperators

namespace ModularOrbit

open scoped Classical

variable {P V : Type*} [Fintype P] [Fintype V]

/-- Retain occupied clusters satisfying a vertex predicate. -/
def nodes (f : V → ℤ) (prime : P → ℕ) (K : ℕ)
    (active : P → ℕ → V → Prop) (p : P) : Finset (ℕ × Finset V) := by
  classical
  exact ((Finset.Icc 1 K) ×ˢ (Finset.univ : Finset (Finset V))).filter fun t =>
    ∃ u, active p t.1 u ∧ t.2 = cluster f (prime p) t.1 u

omit [Fintype P] in
lemma mem_nodes (f : V → ℤ) (prime : P → ℕ) (K : ℕ)
    (active : P → ℕ → V → Prop) (p : P) (t : ℕ × Finset V) :
    t ∈ nodes f prime K active p ↔
      t.1 ∈ Finset.Icc 1 K ∧ ∃ u, active p t.1 u ∧ t.2 = cluster f (prime p) t.1 u := by
  classical
  simp [nodes]

/-- Any subcollection of the occupied sign-orbit clusters is a signed laminar family. -/
def family (f : V → ℤ) (prime : P → ℕ) (K : ℕ) (weight : P → ℝ)
    (hw : ∀ p, 0 ≤ weight p) (active : P → ℕ → V → Prop) :
    SignedFamily P V (ℕ × Finset V) where
  nodes := nodes f prime K active
  cluster := fun _ t => t.2
  weight := fun p _ => weight p
  weight_nonneg := fun p _ _ => hw p
  laminar := by
    intro p t ht r hr h
    obtain ⟨_, u, _, hu⟩ := (mem_nodes f prime K active p t).mp ht
    obtain ⟨_, v, _, hv⟩ := (mem_nodes f prime K active p r).mp hr
    rw [hu, hv] at h ⊢
    exact clusters_laminar f (prime p) t.1 r.1 u v h
  sign := fun p v => sign (prime p) (f v)
  sign_sq := fun p v => sign_sq (prime p) (f v)

omit [Fintype P] in
private lemma contributing_cluster_iff (f : V → ℤ) (prime : P → ℕ)
    (active : P → ℕ → V → Prop)
    (hactive : ∀ p k u v, Related (prime p) k (f u) (f v) →
      (active p k u ↔ active p k v))
    (p : P) (k : ℕ) (u v : V) (C : Finset V) :
    ((∃ t, active p k t ∧ C = cluster f (prime p) k t) ∧ u ∈ C ∧ v ∈ C) ↔
      C = cluster f (prime p) k u ∧ active p k u ∧ Related (prime p) k (f u) (f v) := by
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hu, hv⟩
    have heq := cluster_eq_of_mem f hu
    refine ⟨heq.symm, (hactive p k t u ((mem_cluster ..).mp hu)).mp ht, ?_⟩
    rw [← heq, mem_cluster] at hv
    exact hv
  · rintro ⟨rfl, hu, huv⟩
    exact ⟨⟨u, hu, rfl⟩, self_mem_cluster f _ _ _, (mem_cluster ..).mpr huv⟩

/-- Each pair belongs to at most one occupied cluster at each level. -/
lemma family_kernel (f : V → ℤ) (prime : P → ℕ) (K : ℕ) (weight : P → ℝ)
    (hw : ∀ p, 0 ≤ weight p) (active : P → ℕ → V → Prop)
    (hactive : ∀ p k u v, Related (prime p) k (f u) (f v) →
      (active p k u ↔ active p k v)) (p : P) (u v : V) :
    (family f prime K weight hw active).kernel p u v =
      ∑ k ∈ Finset.Icc 1 K,
        if active p k u ∧ Related (prime p) k (f u) (f v) then weight p else 0 := by
  classical
  simp only [SignedFamily.kernel, family, nodes, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro k _
  change (∑ C : Finset V,
    if ∃ t, active p k t ∧ C = cluster f (prime p) k t
      then (if u ∈ C ∧ v ∈ C then weight p else 0) else 0) = _
  simp only [← ite_and]
  simp_rw [contributing_cluster_iff f prime active hactive p k u v]
  simp only [ite_and]
  simp

/-- The family retaining exactly the nonfixed sign-orbits. -/
def nonfixedFamily (f : V → ℤ) (prime : P → ℕ) (K : ℕ) (weight : P → ℝ)
    (hw : ∀ p, 0 ≤ weight p) : SignedFamily P V (ℕ × Finset V) :=
  family f prime K weight hw (fun p k u => ¬ Fixed (prime p) k (f u))

/-- The fixed orbits, which will be subtracted as a positive semidefinite kernel. -/
def fixedFamily (f : V → ℤ) (prime : P → ℕ) (K : ℕ) (weight : P → ℝ)
    (hw : ∀ p, 0 ≤ weight p) : SignedFamily P V (ℕ × Finset V) :=
  family f prime K weight hw (fun p k u => Fixed (prime p) k (f u))

/-- The sum-residue kernel, including the diagonal. -/
def sumKernel (f : V → ℤ) (p K : ℕ) (w : ℝ) (u v : V) : ℝ := by
  classical
  exact ∑ k ∈ Finset.Icc 1 K, if Same p k (f u) (-f v) then w else 0

/-- The difference-residue kernel; its diagonal is `K * w`. -/
def diffKernel (f : V → ℤ) (p K : ℕ) (w : ℝ) (u v : V) : ℝ := by
  classical
  exact ∑ k ∈ Finset.Icc 1 K, if Same p k (f u) (f v) then w else 0

/-- The fixed-residue kernel. -/
def fixedKernel (f : V → ℤ) (p K : ℕ) (w : ℝ) (u v : V) : ℝ := by
  classical
  exact ∑ k ∈ Finset.Icc 1 K,
    if Fixed p k (f u) ∧ Same p k (f u) (f v) then w else 0

lemma nonfixedFamily_kernel (f : V → ℤ) (prime : P → ℕ) (K : ℕ)
    (weight : P → ℝ) (hw : ∀ p, 0 ≤ weight p) (p : P) (u v : V) :
    (nonfixedFamily f prime K weight hw).kernel p u v =
      ∑ k ∈ Finset.Icc 1 K,
        if ¬ Fixed (prime p) k (f u) ∧ Related (prime p) k (f u) (f v)
          then weight p else 0 := by
  convert! family_kernel f prime K weight hw (fun p k u => ¬ Fixed (prime p) k (f u))
    (fun _ _ _ _ huv => not_congr (fixed_iff_of_related huv)) p u v using 1
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> rfl

lemma fixedFamily_kernel (f : V → ℤ) (prime : P → ℕ) (K : ℕ)
    (weight : P → ℝ) (hw : ∀ p, 0 ≤ weight p) (p : P) (u v : V) :
    (fixedFamily f prime K weight hw).kernel p u v =
      fixedKernel f (prime p) K (weight p) u v := by
  classical
  rw [fixedFamily, family_kernel f prime K weight hw
    (fun p k u => Fixed (prime p) k (f u))
    (fun _ _ _ _ huv => fixed_iff_of_related huv), fixedKernel]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hf : Fixed (prime p) k (f u)
  · simp [hf, Related, ← same_iff_opposite_of_fixed hf]
  · simp [hf]

lemma fixedKernel_positive (f : V → ℤ) (prime : P → ℕ) (K : ℕ)
    (weight : P → ℝ) (hw : ∀ p, 0 ≤ weight p) (p : P) :
    PositiveKernel (fixedKernel f (prime p) K (weight p)) := by
  have heq : fixedKernel f (prime p) K (weight p) =
      (fixedFamily f prime K weight hw).kernel p := by
    funext u v
    exact (fixedFamily_kernel f prime K weight hw p u v).symm
  rw [heq]
  exact (fixedFamily f prime K weight hw).kernel_positive p

private lemma unsigned_level (p k : ℕ) (a b : ℤ) (w : ℝ) :
    (if ¬ Fixed p k a ∧ Related p k a b then w else 0) =
      (if Same p k a b then w else 0) + (if Same p k a (-b) then w else 0) -
        2 * (if Fixed p k a ∧ Same p k a b then w else 0) := by
  classical
  by_cases hf : Fixed p k a
  · simp only [hf, not_true_eq_false, false_and, if_false, true_and]
    rw [← same_iff_opposite_of_fixed hf]
    split_ifs <;> ring
  · by_cases hs : Same p k a b
    · have hn := not_same_and_opposite hf hs
      simp [hf, hs, hn, Related]
    · by_cases hn : Same p k a (-b) <;> simp [hf, hs, hn, Related]

private lemma signed_level (p k : ℕ) (a b : ℤ) (w : ℝ) :
    sign p a * sign p b * (if ¬ Fixed p k a ∧ Related p k a b then w else 0) =
      (if Same p k a b then w else 0) - (if Same p k a (-b) then w else 0) := by
  classical
  by_cases hf : Fixed p k a
  · simp only [hf, not_true_eq_false, false_and, if_false, mul_zero]
    rw [← same_iff_opposite_of_fixed hf, sub_self]
  · by_cases hs : Same p k a b
    · have hn := not_same_and_opposite hf hs
      simp only [hf, hs, hn, Related, true_or, not_false_eq_true,
        and_self, if_true, if_false, sub_zero]
      rw [sign_eq_of_same hf hs, sign_sq, one_mul]
    · by_cases hn : Same p k a (-b)
      · simp only [hf, hs, hn, Related, or_true, not_false_eq_true,
          and_self, if_true, if_false, zero_sub]
        rw [sign_eq_neg_of_opposite hf hn, neg_mul, sign_sq]
        ring
      · simp [hf, hs, hn, Related]

/-- `H = D + U - 2P`, prime by prime. -/
lemma kernel_eq (f : V → ℤ) (prime : P → ℕ) (K : ℕ)
    (weight : P → ℝ) (hw : ∀ p, 0 ≤ weight p) (p : P) (u v : V) :
    (nonfixedFamily f prime K weight hw).kernel p u v =
      diffKernel f (prime p) K (weight p) u v + sumKernel f (prime p) K (weight p) u v -
        2 * fixedKernel f (prime p) K (weight p) u v := by
  classical
  rw [nonfixedFamily_kernel]
  simp only [diffKernel, sumKernel, fixedKernel, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => unsigned_level (prime p) k (f u) (f v) (weight p))

/-- Sign conjugation removes the fixed part: `ε H ε = D - U`. -/
lemma sign_mul_kernel_eq (f : V → ℤ) (prime : P → ℕ) (K : ℕ)
    (weight : P → ℝ) (hw : ∀ p, 0 ≤ weight p) (p : P) (u v : V) :
    sign (prime p) (f u) * sign (prime p) (f v) *
      (nonfixedFamily f prime K weight hw).kernel p u v =
        diffKernel f (prime p) K (weight p) u v - sumKernel f (prime p) K (weight p) u v := by
  classical
  rw [nonfixedFamily_kernel]
  simp only [diffKernel, sumKernel, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun k _ => signed_level (prime p) k (f u) (f v) (weight p))

lemma signed_eq (f : V → ℤ) (prime : P → ℕ) (K : ℕ)
    (weight : P → ℝ) (hw : ∀ p, 0 ≤ weight p) (u v : V) :
    (nonfixedFamily f prime K weight hw).toRawKernel.signed u v =
      ∑ p, (diffKernel f (prime p) K (weight p) u v - sumKernel f (prime p) K (weight p) u v) := by
  apply Finset.sum_congr rfl
  intro p _
  exact sign_mul_kernel_eq f prime K weight hw p u v

/-- The distance is the sum-residue kernel minus its fixed positive part. -/
lemma distance_eq (f : V → ℤ) (prime : P → ℕ) (K : ℕ)
    (weight : P → ℝ) (hw : ∀ p, 0 ≤ weight p) (u v : V) :
    (nonfixedFamily f prime K weight hw).toRawKernel.distance u v =
      ∑ p, (sumKernel f (prime p) K (weight p) u v - fixedKernel f (prime p) K (weight p) u v) := by
  classical
  rw [RawKernel.distance, signed_eq]
  change ((∑ p, (nonfixedFamily f prime K weight hw).kernel p u v) - _) / 2 = _
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [kernel_eq]
  ring

end ModularOrbit

end Erdos126Aux
