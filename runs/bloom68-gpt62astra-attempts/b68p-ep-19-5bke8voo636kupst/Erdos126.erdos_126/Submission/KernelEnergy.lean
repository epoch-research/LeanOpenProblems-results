import Submission.KernelDefs

namespace Erdos126Aux

noncomputable section

private def pairSum (B : Finset ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ B, ∑ b ∈ B, f a b

private lemma pairSum_sum {ι : Type*} (B : Finset ℕ) (T : Finset ι)
    (f : ι → ℕ → ℕ → ℝ) :
    pairSum B (fun a b => ∑ z ∈ T, f z a b) = ∑ z ∈ T, pairSum B (f z) := by
  calc
    _ = ∑ a ∈ B, ∑ z ∈ T, ∑ b ∈ B, f z a b :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Twice the entry kernel is the Gram kernel of the signed tag indicators. -/
private lemma pairSum_entry_nonneg (B : Finset ℕ) (q j : ℕ) :
    0 ≤ pairSum B (entry q j) := by
  classical
  let t := tag q j
  let T := B.image t ∪ B.image (fun a => flip (t a))
  let v (z : ℕ × ZMod (q ^ j)) (a : ℕ) : ℝ :=
    (if z = t a then 1 else 0) - (if z = flip (t a) then 1 else 0)
  have hinv : Function.Involutive (@flip (q ^ j)) := by
    intro z
    simp [flip]
  have hgram (a : ℕ) (ha : a ∈ B) (b : ℕ) :
      ∑ z ∈ T, v z a * v z b = 2 * entry q j a b := by
    have ht : t a ∈ T := Finset.mem_union_left _ (Finset.mem_image_of_mem t ha)
    have hf : flip (t a) ∈ T :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun a => flip (t a)) ha)
    calc
      _ = v (t a) b - v (flip (t a)) b := by
        change (∑ z ∈ T, ((if z = t a then (1 : ℝ) else 0) -
          (if z = flip (t a) then 1 else 0)) * v z b) = _
        simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', if_pos ht, if_pos hf]
      _ = _ := by
        simp only [v, t, entry, hinv.injective.eq_iff]
        simp only [hinv.eq_iff]
        ring
  have heq : 2 * pairSum B (entry q j) = ∑ z ∈ T, (∑ a ∈ B, v z a) ^ 2 := by
    calc
      _ = pairSum B (fun a b => ∑ z ∈ T, v z a * v z b) := by
        unfold pairSum
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => (hgram a ha b).symm
      _ = ∑ z ∈ T, pairSum B (fun a b => v z a * v z b) :=
        pairSum_sum B T (fun z a b => v z a * v z b)
      _ = _ := by
        simp only [pairSum, pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
  refine nonneg_of_mul_nonneg_right (a := (2 : ℝ)) ?_ (by norm_num)
  rw [heq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma pairSum_entry_of_class {B : Finset ℕ} {p j : ℕ}
    (h : ∀ a ∈ B, ∀ b ∈ B, entry p j a b = 1) :
    pairSum B (entry p j) = (B.card : ℝ) ^ 2 := by
  calc
    _ = ∑ a ∈ B, ∑ b ∈ B, (1 : ℝ) := Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (h a ha)
    _ = _ := by simp [pow_two, nsmul_eq_mul]

private lemma pairSum_mul_const (B : Finset ℕ) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    pairSum B (fun a b => f a b * c) = pairSum B f * c := by
  simp only [pairSum, Finset.sum_mul]

private lemma pairSum_score (B S : Finset ℕ) (H : ℕ) :
    pairSum B (score S H) = ∑ q ∈ S,
      (∑ i ∈ Finset.range (Nat.log q H), pairSum B (entry q (i + 1))) * Real.log q := by
  unfold score
  rw [pairSum_sum]
  simp only [pairSum_mul_const, layer, pairSum_sum]

/-- On the specified layers of `p` the full square of the cluster size contributes;
all other layers and primes have nonnegative energy. -/
private lemma pairSum_score_lower {S B : Finset ℕ} {H p k : ℕ}
    (hp : p ∈ S) (hk : k ≤ Nat.log p H)
    (hclass : ∀ i, skip p ≤ i → i < k → ∀ a ∈ B, ∀ b ∈ B, entry p (i+1) a b = 1) :
    ((k - skip p : ℕ) : ℝ) * (B.card : ℝ) ^ 2 * Real.log p ≤ pairSum B (score S H) := by
  let E (q i : ℕ) := pairSum B (entry q (i + 1))
  have hI : Finset.Ico (skip p) k ⊆ Finset.range (Nat.log p H) :=
    fun _ hi => Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hk)
  have hE : (∑ i ∈ Finset.Ico (skip p) k, E p i) = ((k - skip p : ℕ) : ℝ) * (B.card : ℝ) ^ 2 := by
    calc
      _ = ∑ _i ∈ Finset.Ico (skip p) k, (B.card : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact pairSum_entry_of_class (hclass i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ = (∑ i ∈ Finset.Ico (skip p) k, E p i) * Real.log p := by rw [hE]
    _ ≤ (∑ i ∈ Finset.range (Nat.log p H), E p i) * Real.log p :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hI
        fun i _ _ => pairSum_entry_nonneg B p (i + 1)) (Real.log_natCast_nonneg p)
    _ ≤ ∑ q ∈ S, (∑ i ∈ Finset.range (Nat.log q H), E q i) * Real.log q :=
      Finset.single_le_sum (f := fun q => (∑ i ∈ Finset.range (Nat.log q H), E q i) * Real.log q)
        (fun q _ => mul_nonneg (Finset.sum_nonneg fun i _ => pairSum_entry_nonneg B q (i + 1))
          (Real.log_natCast_nonneg q)) hp
    _ = _ := (pairSum_score B S H).symm

private lemma score_self_le {S : Finset ℕ} {H : ℕ}
    (hprime : ∀ q ∈ S, Nat.Prime q) (hH : 0 < H) (a : ℕ) :
    score S H a a ≤ (S.card : ℝ) * Real.log H := by
  classical
  calc
    _ ≤ ∑ _q ∈ S, Real.log H := by
      apply Finset.sum_le_sum
      intro q hq
      have hdiag : layer q H a a ≤ (Nat.log q H : ℝ) := by
        calc
          _ ≤ ∑ _i ∈ Finset.range (Nat.log q H), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            unfold entry
            split_ifs <;> norm_num
          _ = _ := by simp
      calc
        layer q H a a * Real.log q ≤ (Nat.log q H : ℝ) * Real.log q :=
          mul_le_mul_of_nonneg_right hdiag (Real.log_natCast_nonneg q)
        _ = Real.log ((q : ℝ) ^ Nat.log q H) := (Real.log_pow _ _).symm
        _ ≤ Real.log H := by
          apply Real.log_le_log (pow_pos (Nat.cast_pos.mpr (hprime q hq).pos) _)
          exact_mod_cast Nat.pow_log_le_self q hH.ne'
    _ = _ := by simp [nsmul_eq_mul]

private lemma pairSum_score_upper {S B : Finset ℕ} {H : ℕ}
    (hprime : ∀ q ∈ S, Nat.Prime q) (hH : 0 < H)
    (hoff : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → score S H a b ≤ 0) :
    pairSum B (score S H) ≤ (B.card : ℝ) * ((S.card : ℝ) * Real.log H) := by
  calc
    _ ≤ ∑ a ∈ B, ∑ b ∈ B, (if b = a then (S.card : ℝ) * Real.log H else 0) := by
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
      by_cases hab : b = a
      · subst b
        simpa using score_self_le hprime hH a
      · simpa only [if_neg hab] using hoff a ha b hb (Ne.symm hab)
    _ = ∑ _a ∈ B, (S.card : ℝ) * Real.log H := by
      exact Finset.sum_congr rfl fun a ha => by simp [Finset.sum_ite_eq', ha]
    _ = _ := by simp [nsmul_eq_mul]

lemma cluster_estimate {S B : Finset ℕ} {H p k : ℕ}
    (hprime : ∀ q ∈ S, Nat.Prime q) (hH : 0 < H) (hp : p ∈ S) (hk : k ≤ Nat.log p H)
    (hoff : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → score S H a b ≤ 0)
    (hclass : ∀ i, skip p ≤ i → i < k → ∀ a ∈ B, ∀ b ∈ B, entry p (i+1) a b = 1) :
    (B.card : ℝ) * ((k - skip p : ℕ) : ℝ) * Real.log p ≤ (S.card : ℝ) * Real.log H := by
  by_cases hB : B.card = 0
  · simp only [hB, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hm : 0 < (B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB
  refine le_of_mul_le_mul_left ?_ hm
  calc
    _ = ((k - skip p : ℕ) : ℝ) * (B.card : ℝ) ^ 2 * Real.log p := by ring
    _ ≤ pairSum B (score S H) := pairSum_score_lower hp hk hclass
    _ ≤ _ := pairSum_score_upper hprime hH hoff

end
end Erdos126Aux
