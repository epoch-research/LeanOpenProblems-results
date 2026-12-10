import FormalConjecturesUtil

/-! # Signed residue kernels for smooth restricted sumsets -/

namespace E126
open Finset

/-- Contrast same and opposite congruences at a modulus. -/
def residueContrast (q a b : ℕ) : ℝ :=
  (if q ∣ Nat.dist a b then 1 else 0) - (if q ∣ a+b then 1 else 0)

private theorem dvd_dist_iff_congr (q a b : ℕ) :
    q ∣ Nat.dist a b ↔ (a : ZMod q) = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

private theorem dvd_add_iff_opposite (q a b : ℕ) : q ∣ a+b ↔ (a : ZMod q) = -b := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, eq_neg_iff_add_eq_zero]

private def spike {α : Type*} [DecidableEq α] (x y : α) : ℝ := if x=y then 1 else 0

private lemma spike_sum {α : Type*} [DecidableEq α] [Fintype α] (x y : α) :
    ∑ z : α, spike x z * spike y z = spike y x := by
  by_cases h : x=y <;> simp [spike, h, Ne.symm]

private lemma contrast_gram {q : ℕ} [NeZero q] (a b : ℕ) :
    2 * residueContrast q a b = ∑ z : ZMod q,
      (spike (a : ZMod q) z - spike (- (a : ZMod q)) z) *
      (spike (b : ZMod q) z - spike (- (b : ZMod q)) z) := by
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, spike_sum]
  simp only [residueContrast, dvd_dist_iff_congr, dvd_add_iff_opposite, spike, neg_inj]
  have hn : ((b : ZMod q) = -a) ↔ ((a : ZMod q) = -b) := by
    rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm]
  simp only [show ((b : ZMod q) = a) ↔ (a : ZMod q) = b from eq_comm, hn,
      show ((- (b : ZMod q)) = a) ↔ (a : ZMod q) = -b from eq_comm]
  ring

private lemma residueContrast_positive (B : Finset ℕ) (w : ℕ → ℝ) {q : ℕ} (hq : q ≠ 0) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, w a * residueContrast q a b * w b := by
  classical
  let _ : NeZero q := ⟨hq⟩
  let f (z : ZMod q) (a : ℕ) := w a * (spike (a : ZMod q) z - spike (- (a : ZMod q)) z)
  have he (a b : ℕ) : (2:ℝ) * (w a * residueContrast q a b * w b) =
      ∑ z : ZMod q, f z a * f z b := by
    calc
      _ = w a * (2 * residueContrast q a b) * w b := by ring
      _ = _ := by rw [contrast_gram, Finset.mul_sum, Finset.sum_mul]; congr 1; ext z; dsimp [f]; ring
  have hEq : (2:ℝ) * (∑ a ∈ B, ∑ b ∈ B, w a * residueContrast q a b * w b) =
      ∑ z : ZMod q, (∑ a ∈ B, f z a)^2 := by
    simp_rw [Finset.mul_sum, he]
    simp_rw [Finset.sum_comm (s := B) (t := Finset.univ) (f := fun b z => f z _ * f z b)]
    rw [Finset.sum_comm (s := B) (t := Finset.univ) (f := fun a z => ∑ b ∈ B, f z a * f z b)]
    simp_rw [pow_two, Finset.sum_mul_sum]
  linarith [Finset.sum_nonneg (s := Finset.univ) (fun z _ => sq_nonneg (∑ a ∈ B, f z a))]

/-- The signed congruence contrast across every relevant prime power in `[1, 2M]`. -/
noncomputable def Kernel (M p a b : ℕ) : ℝ :=
  (∑ j ∈ range (Nat.log p (2*M)), residueContrast (p^(j+1)) a b) * Real.log p

lemma kernel_symm (M p a b : ℕ) : Kernel M p a b = Kernel M p b a := by
  simp only [Kernel, residueContrast, Nat.dist_comm a b, Nat.add_comm a b]

lemma kernel_positive (B : Finset ℕ) (M : ℕ) {p : ℕ} (hp : p.Prime) (w : ℕ → ℝ) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, w a * Kernel M p a b * w b := by
  let R := range (Nat.log p (2*M))
  let k (j a b : ℕ) := w a * residueContrast (p^(j+1)) a b * w b
  have he (a b : ℕ) : w a * Kernel M p a b * w b =
      ∑ j ∈ R, k j a b * Real.log p := by
    unfold Kernel R k
    simp only [Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [he, Finset.sum_comm (s := B) (t := R) (f := fun b j => k j _ b * _),
    Finset.sum_comm (s := B) (t := R) (f := fun a j => ∑ b ∈ B, k j a b * _),
    ← Finset.sum_mul]
  apply mul_nonneg _ (Real.log_natCast_nonneg p)
  exact Finset.sum_nonneg fun j _ => residueContrast_positive B w (pow_ne_zero _ hp.ne_zero)

lemma kernel_diag (M p a : ℕ) (hp : p.Prime) (hM : 0<M) : Kernel M p a a ≤ Real.log (2*M : ℕ) := by
  have hlog := Real.log_natCast_nonneg p
  have hi (q : ℕ) : residueContrast q a a ≤ 1 := by
    simp only [residueContrast, Nat.dist_self, dvd_zero, if_true]
    split <;> norm_num
  calc
    Kernel M p a a ≤ (∑ _ ∈ range (Nat.log p (2*M)), (1:ℝ)) * Real.log p :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun _ _ => hi _)) hlog
    _ = Real.log ((p : ℝ)^(Nat.log p (2*M))) := by simp [Real.log_pow]
    _ ≤ _ := Real.log_le_log (by exact pow_pos (Nat.cast_pos.mpr hp.pos) _)
      (by exact_mod_cast Nat.pow_log_le_self p (show 2*M ≠ 0 by omega))

private theorem levels_sum {p n H : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hB : n ≤ H) :
    (∑ j ∈ range (Nat.log p H), if p^(j+1) ∣ n then (1:ℝ) else 0) = n.factorization p := by
  have hle := Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hn).trans hB)
  rw [Finset.sum_boole]
  congr 1
  have he : {j ∈ range (Nat.log p H) | p^(j+1) ∣ n} = range (n.factorization p) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, hp.pow_dvd_iff_le_factorization hn]; omega
  rw [he, Finset.card_range]

lemma kernel_offdiag {M p a b : ℕ} (hp : p.Prime) (ha : a ≤ M) (hb : b ≤ M) (hne : a ≠ b) :
    Kernel M p a b = (((Nat.dist a b).factorization p : ℝ) - ((a+b).factorization p : ℝ)) * Real.log p := by
  have hd : Nat.dist a b ≤ 2*M := by simp [Nat.dist]; omega
  have hs : a+b ≤ 2*M := by omega
  rw [Kernel]; simp only [residueContrast, Finset.sum_sub_distrib]
  rw [levels_sum hp (Nat.dist_pos_of_ne hne).ne' hd, levels_sum hp (show a+b ≠ 0 by omega) hs]

end E126
