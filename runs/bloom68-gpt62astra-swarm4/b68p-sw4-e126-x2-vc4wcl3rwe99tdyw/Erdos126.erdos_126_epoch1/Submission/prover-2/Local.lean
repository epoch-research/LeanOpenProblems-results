import Submission.LocalBounds
import Submission.LocalNormalize

/-! # Signed congruence kernels for the prime factors of pair sums

At each prime power, two integers with the same prime exponent are compared by the
residues of their unit parts.  Delta functions at opposite residues are subtracted;
the corresponding Gram matrix detects sum- and difference-divisibility with opposite
signs.  Removing the prime exponent before taking residues bounds the necessary
number of levels by the logarithm of the largest gcd-normalized sum.
-/

namespace E126

open Finset

private noncomputable def signedMatch {α β : Type*} [DecidableEq β]
    (f g : α → β) : Matrix α α ℝ := Matrix.of fun i j =>
  (if f i = f j then 1 else 0) - (if f i = g j then 1 else 0)

private theorem signedMatch_psd {α β : Type*} [Fintype α] [DecidableEq β]
    (f g : α → β) (heq : ∀ a b, g a = g b ↔ f a = f b)
    (hc : ∀ a b, g a = f b ↔ f a = g b) : (signedMatch f g).PosSemidef := by
  classical
  let T := (univ.image f) ∪ (univ.image g)
  let d (u s : β) : ℝ := if u = s then 1 else 0
  let z (s : β) (i : α) : ℝ := d (f i) s - d (g i) s
  have dd (u v : β) (hu : u ∈ T) :
      ∑ s ∈ T, d u s * d v s = (if u = v then 1 else 0) := by
    rw [Finset.sum_eq_single u]
    · simp [d, eq_comm]
    · intro s _ hs
      simp [d, Ne.symm hs]
    · simp [hu]
  have hf (i : α) : f i ∈ T := by simp [T]
  have hg (i : α) : g i ∈ T := by simp [T]
  have hrep : signedMatch f g = (1 / 2 : ℝ) • ∑ s ∈ T, Matrix.vecMulVec (z s) (z s) := by
    ext i j
    simp only [signedMatch, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
      Matrix.vecMulVec_apply, z, sub_mul, mul_sub, Finset.sum_sub_distrib]
    rw [dd _ _ (hf i), dd _ _ (hf i), dd _ _ (hg i), dd _ _ (hg i)]
    simp only [heq, hc]
    ring
  rw [hrep]
  apply Matrix.PosSemidef.smul _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply Matrix.posSemidef_sum
  intro s _
  simpa using Matrix.posSemidef_vecMulVec_self_star (z s)

private def unitLabel (p q : ℕ) (x : ℕ) : ℕ × ZMod q :=
  (x.factorization p, (ordCompl[p] x : ℕ))
private def negLabel (p q : ℕ) (x : ℕ) : ℕ × ZMod q :=
  (x.factorization p, -(ordCompl[p] x : ZMod q))

private noncomputable def levelMatrix (A : Finset ℕ) (p e : ℕ) : Matrix A A ℝ :=
  signedMatch (fun i : A => unitLabel p (p^e) i) (fun i : A => negLabel p (p^e) i)

private theorem levelMatrix_psd (A : Finset ℕ) (p e : ℕ) : (levelMatrix A p e).PosSemidef := by
  apply signedMatch_psd <;> intro a b
  · simp [unitLabel, negLabel]
  · simp [unitLabel, negLabel, neg_eq_iff_eq_neg]

private theorem cast_eq_iff_dvd_dist (x y q : ℕ) : (x : ZMod q) = y ↔ q ∣ x.dist y := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

private theorem cast_eq_neg_iff_dvd_sum (x y q : ℕ) : (x : ZMod q) = -y ↔ q ∣ x + y := by
  rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private theorem levelMatrix_apply_eq (A : Finset ℕ) (p e : ℕ) (a b : A)
    (he : a.val.factorization p = b.val.factorization p) :
    levelMatrix A p e a b = (if p^e ∣ (ordCompl[p] a.val).dist (ordCompl[p] b.val) then 1 else 0) -
      (if p^e ∣ ordCompl[p] a.val + ordCompl[p] b.val then 1 else 0) := by
  simp only [levelMatrix, signedMatch, Matrix.of_apply, unitLabel, negLabel, Prod.mk.injEq, he,
    true_and, cast_eq_iff_dvd_dist, cast_eq_neg_iff_dvd_sum]

private theorem levelMatrix_apply_ne (A : Finset ℕ) (p e : ℕ) (a b : A)
    (he : a.val.factorization p ≠ b.val.factorization p) : levelMatrix A p e a b = 0 := by
  simp [levelMatrix, signedMatch, unitLabel, negLabel, he]

private noncomputable def localMatrix (A : Finset ℕ) (M p : ℕ) : Matrix A A ℝ :=
  Real.log p • ∑ e ∈ Icc 1 (Nat.log p M), levelMatrix A p e

private theorem localMatrix_psd (A : Finset ℕ) (M p : ℕ) : (localMatrix A M p).PosSemidef :=
  (Matrix.posSemidef_sum _ (fun e _ => levelMatrix_psd A p e)).smul (Real.log_natCast_nonneg _)

private theorem localMatrix_diag (A : Finset ℕ) (M p : ℕ) (hp : p.Prime) (hM : 0 < M) (a : A) :
    localMatrix A M p a a ≤ Real.log M := by
  have h (e : ℕ) : levelMatrix A p e a a ≤ 1 := by
    rw [levelMatrix_apply_eq A p e a a rfl]
    split_ifs <;> norm_num
  have hb : (p : ℝ) ^ (Nat.log p M) ≤ M := by exact_mod_cast Nat.pow_log_le_self p hM.ne'
  have hpow := Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _) hb
  rw [Real.log_pow] at hpow
  simp only [localMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  calc _ ≤ Real.log p * ∑ _ ∈ Icc 1 (Nat.log p M), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => h e) (Real.log_natCast_nonneg _)
    _ = (Nat.log p M : ℝ) * Real.log p := by simp [Nat.card_Icc, mul_comm]
    _ ≤ _ := hpow

private theorem levels_count {p L t : ℕ} (hp : p.Prime) (ht : t ≠ 0) (hc : t.factorization p ≤ L) :
    ∑ e ∈ Icc 1 L, (if p^e ∣ t then (1 : ℝ) else 0) = t.factorization p := by
  simp_rw [hp.pow_dvd_iff_le_factorization ht]
  have hset : (Icc 1 L).filter (· ≤ t.factorization p) = Icc 1 (t.factorization p) := by
    ext; simp only [mem_filter, mem_Icc]; omega
  simp [sum_boole, hset, Nat.card_Icc]

private theorem valuation_le_cap {p t M : ℕ} (hp : p.Prime) (h : t ≤ M) :
    t.factorization p ≤ Nat.log p M := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · exact Nat.le_log_of_pow_le hp.one_lt <| (Nat.le_of_dvd (Nat.pos_of_ne_zero ht)
      ((hp.pow_dvd_iff_le_factorization ht).2 le_rfl)).trans h

private theorem localMatrix_off (A : Finset ℕ) (M p : ℕ) (hp : p.Prime) (a b : A)
    (ha : 0 < a.val) (hb : 0 < b.val) (hne : a.val ≠ b.val)
    (hM : (a.val+b.val)/(a.val.gcd b.val) ≤ M) :
    localMatrix A M p a b = (((a.val.dist b.val)/(a.val.gcd b.val)).factorization p -
      (((a.val+b.val)/(a.val.gcd b.val)).factorization p : ℝ)) * Real.log p := by
  simp only [localMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  by_cases he : a.val.factorization p = b.val.factorization p
  · obtain ⟨hs, hd⟩ := local_normalize_eq hp ha hb hne he
    have hsum : ordCompl[p] a.val + ordCompl[p] b.val ≠ 0 :=
      Nat.ne_of_gt (Nat.add_pos_left (Nat.ordCompl_pos p ha.ne') _)
    have huNe : ordCompl[p] a.val ≠ ordCompl[p] b.val := by
      intro huv
      apply hne
      calc a.val = (ordProj[p] a.val) * ordCompl[p] a.val := (Nat.ordProj_mul_ordCompl_eq_self ..).symm
        _ = (ordProj[p] b.val) * ordCompl[p] b.val := congrArg₂ Nat.mul (congrArg (p ^ ·) he) huv
        _ = b.val := Nat.ordProj_mul_ordCompl_eq_self ..
    have hdist : Nat.dist (ordCompl[p] a.val) (ordCompl[p] b.val) ≠ 0 := (Nat.dist_pos_of_ne huNe).ne'
    have hds : a.val.dist b.val ≤ a.val + b.val := by unfold Nat.dist; omega
    have hcap_s := valuation_le_cap hp hM
    have hcap_d := valuation_le_cap hp ((Nat.div_le_div_right hds).trans hM)
    simp_rw [levelMatrix_apply_eq A p _ a b he]
    rw [sum_sub_distrib, levels_count hp hdist (hd ▸ hcap_d), levels_count hp hsum (hs ▸ hcap_s),
      ← hd, ← hs, mul_comm]
  · obtain ⟨hs, hd⟩ := local_normalize_ne hp ha hb hne he
    simp [levelMatrix_apply_ne A p _ a b he, hs, hd]

/-- A PSD kernel at each prime, with bounded diagonal and off-diagonals,
whose off-diagonal entries retain in absolute value a constant proportion of
the logarithm of the gcd-normalized sum. -/
theorem local_kernels (A S : Finset ℕ) (M : ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hprime : ∀ p ∈ S, p.Prime) (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S)
    (hM : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b)/(a.gcd b) ≤ M) (hMpos : 0 < M) :
    ∃ K : ℕ → Matrix A A ℝ, (∀ p ∈ S, (K p).PosSemidef) ∧
      (∀ p ∈ S, ∀ a : A, K p a a ≤ Real.log M) ∧
      (∀ a b : A, a ≠ b → -(Real.log M) ≤ ∑ p ∈ S, K p a b ∧ (∑ p ∈ S, K p a b) ≤ 0) ∧
      (∀ a b : A, a ≠ b → Real.log (((a:ℕ)+(b:ℕ))/((a:ℕ).gcd b) : ℕ) / 4 ≤ ∑ p ∈ S, |K p a b|) := by
  refine ⟨localMatrix A M, fun p _ => localMatrix_psd A M p,
    fun p hp => localMatrix_diag A M p (hprime p hp) hMpos, ?_⟩
  have pair (a b : A) (hne : a ≠ b) := local_entry_bounds a b M S (hpos _ a.2) (hpos _ b.2)
    (Subtype.coe_injective.ne hne) (hM _ a.2 _ b.2 (Subtype.coe_injective.ne hne))
    (hc _ a.2 _ b.2 (Subtype.coe_injective.ne hne))
  have entry (a b : A) (hne : a ≠ b) (p : ℕ) (hp : p ∈ S) :=
    localMatrix_off A M p (hprime p hp) a b (hpos _ a.2) (hpos _ b.2) (Subtype.coe_injective.ne hne)
      (hM _ a.2 _ b.2 (Subtype.coe_injective.ne hne))
  constructor <;> intro a b hne
  · rw [sum_congr rfl (entry a b hne)]
    exact (pair a b hne).1
  · rw [sum_congr rfl (fun p hp => congrArg abs (entry a b hne p hp))]
    exact (pair a b hne).2

end E126
