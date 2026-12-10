import Submission.Local

/-! # A cluster bound for the signed congruence kernels -/

open Finset

namespace Erdos126

private theorem gram_sum_upper (T : Finset ℕ) (G : ℕ → ℕ → ℝ) (L : ℝ)
    (hoff : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → G a b ≤ 0)
    (hdiag : ∀ a ∈ T, G a a ≤ L) :
    (∑ a ∈ T, ∑ b ∈ T, G a b) ≤ (T.card : ℝ) * L := by
  calc
    _ ≤ ∑ a ∈ T, ∑ b ∈ T, (if a = b then L else 0) := by
      gcongr with a ha b hb
      split_ifs with hab
      · subst b; exact hdiag a ha
      · exact hoff a ha b hb hab
    _ = _ := by simp [Finset.sum_ite_eq, nsmul_eq_mul]

private theorem gram_swap_sums (S T : Finset ℕ) (R : ℕ → Finset ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ S, ∑ i ∈ R p, ∑ a ∈ T, ∑ b ∈ T, F p i a b) =
    ∑ a ∈ T, ∑ b ∈ T, ∑ p ∈ S, ∑ i ∈ R p, F p i a b := by
  calc
    _ = ∑ p ∈ S, ∑ a ∈ T, ∑ b ∈ T, ∑ i ∈ R p, F p i a b := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- In a cluster of points opposite to `x` modulo `p^k`, each of the levels
above `skip p` contributes the full squared cluster size. All other prime-power
kernels have nonnegative sums, while off-diagonal entries of the combined
kernel are nonpositive. Comparing the two bounds limits the cluster size. -/
theorem cluster_bound (B : Finset ℕ) {M x : ℕ} (S : Finset ℕ)
    (hB : ∀ a ∈ B, 0 < a) (hx : 0 < x) (hM : 0 < M)
    (hprime : ∀ p ∈ S, p.Prime)
    (hoff : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      (∑ p ∈ S, ∑ i ∈ Finset.range (Nat.log p (2*M)), ker p (i+1) a b * Real.log p) ≤ 0)
    (hdiag : ∀ a ∈ B,
      (∑ p ∈ S, ∑ i ∈ Finset.range (Nat.log p (2*M)), ker p (i+1) a a * Real.log p) ≤
        (S.card : ℝ)*Real.log (2*(M : ℝ)))
    (hpow : ∀ p ∈ S, ∀ y ∈ B, ∀ k : ℕ, p^k ∣ rs x y → k ≤ Nat.log p (2*M))
    (p : ℕ) (hp : p ∈ S) (k : ℕ) (_hk : skip p < k) :
    ((B.filter (fun y => p^k ∣ rs x y)).card : ℝ) * (↑(k-skip p) : ℝ) * Real.log p ≤
      (S.card : ℝ)*Real.log (2*(M : ℝ)) := by
  classical
  let T := B.filter fun y => p^k ∣ rs x y
  let R := fun q => Finset.range (Nat.log q (2*M))
  let F : ℕ → ℕ → ℕ → ℕ → ℝ := fun q i a b => ker q (i+1) a b * Real.log q
  let W : ℕ → ℕ → ℝ := fun q i => ∑ a ∈ T, ∑ b ∈ T, F q i a b
  let L := (S.card : ℝ)*Real.log (2*(M : ℝ))
  change (T.card : ℝ) * (↑(k-skip p) : ℝ) * Real.log p ≤ L
  have hLB : 0 ≤ L := by
    dsimp [L]; apply mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  rcases T.eq_empty_or_nonempty with hT | hT
  · simp [hT, hLB]
  have hsub : T ⊆ B := Finset.filter_subset _ _
  have hTpos : ∀ a ∈ T, 0 < a := fun a ha => hB a (hsub ha)
  obtain ⟨u,hu⟩ := hT
  have hdiv {a : ℕ} (ha : a ∈ T) : p^k ∣ rs x a := (Finset.mem_filter.mp ha).2
  have hkr := hpow p hp u (hsub hu) k (hdiv hu)
  have hlog {q : ℕ} (hq : q ∈ S) : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast (hprime q hq).one_lt.le)
  have hW {q : ℕ} (hq : q ∈ S) (i : ℕ) : 0 ≤ W q i := by
    simp only [W, F, ← Finset.sum_mul]
    exact mul_nonneg (ker_psd T hTpos (hprime q hq) (Nat.succ_pos _)) (hlog hq)
  have hW' {i : ℕ} (hi : i ∈ Finset.Ico (skip p) k) :
      W p i = (T.card : ℝ) * (T.card : ℝ) * Real.log p := by
    obtain ⟨hsi,hik⟩ := Finset.mem_Ico.mp hi
    have hd {a : ℕ} (ha : a ∈ T) : p^(i+1) ∣ rs x a :=
      (pow_dvd_pow p hik).trans (hdiv ha)
    calc
      _ = ∑ a ∈ T, ∑ b ∈ T, Real.log p := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        exact congrArg (fun z => z * Real.log p)
          (ker_cluster (hprime p hp) (by omega : skip p < i+1) hx
            (hTpos a ha) (hTpos b hb) (hd ha) (hd hb)) |>.trans (one_mul _)
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  have hi : Finset.Ico (skip p) k ⊆ R p := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hkr)
  have he := calc
    (T.card : ℝ) * ((T.card : ℝ) * (↑(k-skip p) : ℝ) * Real.log p) =
        ∑ i ∈ Finset.Ico (skip p) k, W p i := by
      rw [Finset.sum_congr rfl fun i (hi : i ∈ Finset.Ico (skip p) k) => hW' hi]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]; ring
    _ ≤ ∑ i ∈ R p, W p i :=
      Finset.sum_le_sum_of_subset_of_nonneg hi (fun i _ _ => hW hp i)
    _ ≤ ∑ q ∈ S, ∑ i ∈ R q, W q i :=
      Finset.single_le_sum (fun q hq => Finset.sum_nonneg fun i _ => hW hq i) hp
    _ = ∑ a ∈ T, ∑ b ∈ T, ∑ q ∈ S, ∑ i ∈ R q, F q i a b :=
      gram_swap_sums S T R F
    _ ≤ (T.card : ℝ) * L :=
      gram_sum_upper T _ _ (fun a ha b hb h => hoff a (hsub ha) b (hsub hb) h)
        (fun a ha => hdiag a (hsub ha))
  exact le_of_mul_le_mul_left he (by exact_mod_cast Finset.card_pos.mpr ⟨u,hu⟩)

end Erdos126
