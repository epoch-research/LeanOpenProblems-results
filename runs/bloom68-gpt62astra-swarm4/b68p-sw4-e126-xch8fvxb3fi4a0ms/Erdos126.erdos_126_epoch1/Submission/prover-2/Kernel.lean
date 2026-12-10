import FormalConjecturesUtil

/-! # Signed residue energies for sums of integers -/

namespace Erdos126

/-- Interaction at depth `k` in the p-adic residue tree, measured relative to the valuation
of each of the two points. -/
noncomputable def level (p k a b : ℕ) : ℝ :=
  if a.factorization p = b.factorization p then
    (if a ≡ b [MOD p ^ (a.factorization p + k)] then (1 : ℝ) else 0) -
      (if p ^ (a.factorization p + k) ∣ a + b then 1 else 0)
  else 0

noncomputable def kernel (p L a b : ℕ) : ℝ :=
  ∑ i ∈ Finset.range L, level p (i + 1) a b

section
variable {α β : Type*}

/-- The collision count in a finite list of labels is at least the count of
collisions with their images under an involution. -/
private theorem collision_le_self (A : Finset α) (f : α → β) (j : β → β)
    (hj : Function.Involutive j) [DecidableEq β] :
    0 ≤ ∑ a ∈ A, ∑ b ∈ A,
      ((if f a = f b then (1 : ℝ) else 0) - (if f a = j (f b) then 1 else 0)) := by
  classical
  let R := A.image f ∪ A.image (j ∘ f)
  let d (r x : β) : ℝ := if r = x then 1 else 0
  let w (r : β) (a : α) := d r (f a) - d r (j (f a))
  have hf {a : α} (ha : a ∈ A) : f a ∈ R :=
    Finset.mem_union_left _ <| Finset.mem_image_of_mem _ ha
  have hjf {a : α} (ha : a ∈ A) : j (f a) ∈ R :=
    Finset.mem_union_right _ <| Finset.mem_image_of_mem (j ∘ f) ha
  have hh (x y : β) (hx : x ∈ R) : ∑ r ∈ R, d r x * d r y = d x y := by
    by_cases h : x = y
    · subst y
      simp [d, hx]
    · simp [d, h, Ne.symm h]
  have hinj (x y : β) : j x = j y ↔ x = y := hj.injective.eq_iff
  have hcross (x y : β) : j x = y ↔ x = j y := by rw [← hinj x (j y), hj]
  have hpair {a b : α} (ha : a ∈ A) (hb : b ∈ A) :
      ∑ r ∈ R, w r a * w r b = 2 * (d (f a) (f b) - d (f a) (j (f b))) := by
    simp only [w, sub_mul, mul_sub, Finset.sum_sub_distrib, hh _ _ (hf ha), hh _ _ (hjf ha), d,
      hinj, hcross]
    ring
  have hs : 0 ≤ 2 * ∑ a ∈ A, ∑ b ∈ A, (d (f a) (f b) - d (f a) (j (f b))) := calc
    0 ≤ ∑ r ∈ R, (∑ a ∈ A, w r a) * (∑ a ∈ A, w r a) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ r ∈ R, w r a * w r b := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr! 1 with a
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hpair ha hb
  exact nonneg_of_mul_nonneg_right hs (by norm_num)

end

/-- Unweighted energy at any level is nonnegative for *every* subset. -/
theorem level_nonneg_sum (B : Finset ℕ) (p k : ℕ) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, level p k a b := by
  classical
  let f (a : ℕ) : (e : ℕ) × ZMod (p^(e+k)) := ⟨a.factorization p, a⟩
  let j (x : (e : ℕ) × ZMod (p^(e+k))) : (e : ℕ) × ZMod (p^(e+k)) := ⟨x.1, -x.2⟩
  have hj : Function.Involutive j := by rintro ⟨e, r⟩; simp [j]
  convert collision_le_self B f j hj using 1
  congr! 1 with a
  congr! 1 with b
  let pair (e a : ℕ) : (e : ℕ) × ZMod (p^(e+k)) := ⟨e, a⟩
  have hd (u v : ℕ) :
      (if u = v then (if a ≡ b [MOD p^(u+k)] then (1 : ℝ) else 0) -
        (if p ^ (u+k) ∣ a+b then 1 else 0) else 0) =
      (if pair u a = pair v b then 1 else 0) - (if pair u a = j (pair v b) then 1 else 0) := by
    by_cases h : u = v
    · subst v
      simp only [pair, j, Sigma.mk.inj_iff, heq_eq_eq, true_and, ↓reduceIte]
      simp only [ZMod.natCast_eq_natCast_iff, ← add_eq_zero_iff_eq_neg, ← Nat.cast_add,
        ZMod.natCast_eq_zero_iff]
    · simp [pair, j, h]
  exact hd _ _

private theorem kernel_diag_le (p L a : ℕ) : kernel p L a a ≤ L := by
  calc
    kernel p L a a ≤ ∑ _ ∈ Finset.range L, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [level, Nat.ModEq.refl, ↓reduceIte, sub_le_self_iff]
      split <;> norm_num
    _ = L := by simp

/-- Swapping a sum of double sums of matrices with the double sum of their sum. -/
private theorem sum_swap_double {α β : Type*} (C : Finset β) (B : Finset α) (f : β → α → α → ℝ) :
    ∑ x ∈ C, ∑ a ∈ B, ∑ b ∈ B, f x a b = ∑ a ∈ B, ∑ b ∈ B, ∑ x ∈ C, f x a b := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A cluster at one prime has bounded size if the signed energies of distinct pairs
are nonpositive. Only one prime and an interval of levels need to be constant on the cluster. -/
theorem card_mul_le_of_levels (B S : Finset ℕ) (L : ℕ → ℕ) (D q m δ : ℕ)
    (hq : q ∈ S) (hδ : δ ≤ m) (hm : m ≤ L q)
    (hdiag : ∀ p ∈ S, (L p : ℝ) * Real.log p ≤ Real.log D)
    (hoff : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∑ p ∈ S, kernel p (L p) a b * Real.log p ≤ 0)
    (hsame : ∀ k : ℕ, δ < k → k ≤ m → ∀ a ∈ B, ∀ b ∈ B, level q k a b = 1) :
    (B.card : ℝ) * (((m : ℝ) - δ) * Real.log q) ≤ S.card * Real.log D := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  let e (p i : ℕ) := ∑ a ∈ B, ∑ b ∈ B, level p (i+1) a b
  let W (p : ℕ) := (∑ i ∈ Finset.range (L p), e p i) * Real.log p
  have e_nn (p i : ℕ) : 0 ≤ e p i := level_nonneg_sum B p (i+1)
  have w_nn (p : ℕ) : 0 ≤ W p :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => e_nn _ _) (Real.log_natCast_nonneg _)
  have e_eq (i : ℕ) (hi : i ∈ Finset.Ico δ m) : e q i = (B.card : ℝ)^2 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
    have h := hsame (i+1) (by omega) (by omega)
    calc
      e q i = ∑ _a ∈ B, ∑ _b ∈ B, (1 : ℝ) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h a ha b hb
      _ = _ := by simp [pow_two]
  have hw : ((m : ℝ)-δ) * (B.card : ℝ)^2 * Real.log q ≤ W q := by
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
    calc
      ((m : ℝ)-δ) * (B.card : ℝ)^2 = ∑ i ∈ Finset.Ico δ m, e q i := by
        simp [Finset.sum_congr rfl (fun i hi => e_eq i hi), Nat.card_Ico, Nat.cast_sub hδ]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hm))
        (fun _ _ _ => e_nn _ _)
  have hW : ∑ p ∈ S, W p = ∑ a ∈ B, ∑ b ∈ B, ∑ p ∈ S, kernel p (L p) a b * Real.log p := by
    calc
      ∑ p ∈ S, W p = ∑ p ∈ S, ∑ a ∈ B, ∑ b ∈ B, kernel p (L p) a b * Real.log p := by
        apply Finset.sum_congr rfl
        intro p hp
        dsimp only [W, e]
        rw [sum_swap_double]
        simp [kernel, Finset.sum_mul]
      _ = _ := sum_swap_double _ _ _
  let C := (S.card : ℝ) * Real.log D
  have hu : ∑ a ∈ B, ∑ b ∈ B, ∑ p ∈ S, kernel p (L p) a b * Real.log p ≤ B.card * C := by
    calc
      _ ≤ ∑ a ∈ B, ∑ b ∈ B, if a = b then C else 0 := by
        apply Finset.sum_le_sum
        intro a ha
        apply Finset.sum_le_sum
        intro b hb
        by_cases h : a = b
        · subst b
          simp only [↓reduceIte]
          calc
            _ ≤ ∑ _ ∈ S, Real.log D := Finset.sum_le_sum fun p hp =>
              (mul_le_mul_of_nonneg_right (kernel_diag_le _ _ _) (Real.log_natCast_nonneg _)).trans
                (hdiag p hp)
            _ = _ := by simp [C]
        · simpa [h] using hoff a ha b hb h
      _ = _ := by simp [Finset.sum_ite_eq]
  have hn : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hh := hw.trans ((Finset.single_le_sum (fun p _ => w_nn p) hq).trans (hW ▸ hu))
  apply le_of_mul_le_mul_left (a := (B.card : ℝ)) _ hn
  change (B.card : ℝ) * (B.card * (((m : ℝ) - δ) * Real.log q)) ≤ B.card * C
  calc
    _ = ((m : ℝ) - δ) * (B.card : ℝ)^2 * Real.log q := by ring
    _ ≤ _ := hh

end Erdos126
