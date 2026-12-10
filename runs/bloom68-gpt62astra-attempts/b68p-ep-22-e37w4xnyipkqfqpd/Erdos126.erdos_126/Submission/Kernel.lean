import Submission.Defs

/-! Nonnegativity of the truncated signed local kernel. -/

namespace Erdos126Aux

/-- At a single modulus, the signed collision count is half the sum of
`(c x - c (-x))²`, where `c` counts elements with a given residue. -/
private theorem collision_nonneg {α G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (s : Finset α) (f : α → G) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s,
      ((if f a = f b then (1 : ℝ) else 0) - (if f a = -f b then 1 else 0)) := by
  classical
  let c (x : G) : ℝ := ∑ b ∈ s, if x = f b then 1 else 0
  have hist (g : G → ℝ) : ∑ x, c x * g x = ∑ b ∈ s, g (f b) := by
    simp only [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [ite_mul]
  have perm : (∑ x : G, c (-x) ^ 2) = ∑ x : G, c x ^ 2 :=
    Equiv.sum_comp (Equiv.neg G) (fun x => c x ^ 2)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (x : G) _ =>
    show c x ^ 2 - c (-x) ^ 2 ≤ 2 * (c x * (c x - c (-x))) by
      nlinarith only [sq_nonneg (c x - c (-x))])
  rw [Finset.sum_sub_distrib, perm, sub_self, ← Finset.mul_sum, hist] at h
  have hh : 0 ≤ ∑ a ∈ s, (c (f a) - c (-f a)) := by linarith only [h]
  simpa only [c, Finset.sum_sub_distrib, neg_eq_iff_eq_neg] using hh

private theorem cast_eq_iff_dvd_dist (a b q : ℕ) :
    (a : ZMod q) = (b : ZMod q) ↔ q ∣ Nat.dist a b := by
  rcases le_total a b with hab | hba
  · rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hab, Nat.dist_eq_sub_of_le hab]
  · rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hba,
      Nat.dist_eq_sub_of_le_right hba]

private theorem cast_eq_neg_iff_dvd_add (a b q : ℕ) :
    (a : ZMod q) = -(b : ZMod q) ↔ q ∣ a + b := by
  rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

/-- Absolute exponent `i + 1`, with the relative cutoff imposed on both inputs. -/
private noncomputable def layer (p N i a b : ℕ) : ℝ :=
  if i < min (a.factorization p) (b.factorization p) + N then
    (if p ^ (i + 1) ∣ Nat.dist a b then 1 else 0) - (if p ^ (i + 1) ∣ a + b then 1 else 0)
  else 0

private theorem layer_nonneg (B : Finset ℕ) {p : ℕ} (hp : p.Prime) (N i : ℕ) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, layer p N i a b := by
  classical
  let : NeZero (p ^ (i + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h := collision_nonneg (B.filter (fun a => i < a.factorization p + N))
    (fun a => (a : ZMod (p ^ (i + 1))))
  refine h.trans_eq ?_
  simp only [Finset.sum_filter, cast_eq_iff_dvd_dist, cast_eq_neg_iff_dvd_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcut (b : ℕ) : i < min (a.factorization p) (b.factorization p) + N ↔
      i < a.factorization p + N ∧ i < b.factorization p + N := by omega
  by_cases ha : i < a.factorization p + N <;> simp [layer, hcut, ha]

private theorem common_val_bounds {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) :
    min (a.factorization p) (b.factorization p) ≤ (Nat.dist a b).factorization p ∧
    min (a.factorization p) (b.factorization p) ≤ (a + b).factorization p := by
  let v := min (a.factorization p) (b.factorization p)
  have hpa : p ^ v ∣ a := (hp.pow_dvd_iff_le_factorization ha.ne').2 (min_le_left _ _)
  have hpb : p ^ v ∣ b := (hp.pow_dvd_iff_le_factorization hb.ne').2 (min_le_right _ _)
  have hd : p ^ v ∣ Nat.dist a b := dvd_add (Nat.dvd_sub hpa hpb) (Nat.dvd_sub hpb hpa)
  exact ⟨(hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').1 hd,
    (hp.pow_dvd_iff_le_factorization (by omega : a + b ≠ 0)).1 (dvd_add hpa hpb)⟩

private theorem sum_lt_one {d M : ℕ} (h : d ≤ M) :
    (∑ i ∈ Finset.range M, if i < d then (1 : ℝ) else 0) = d := by
  rw [← Finset.sum_filter]
  have hf : (Finset.range M).filter (fun i => i < d) = Finset.range d := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hf]

private theorem layer_sum_offdiag {p N M a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (hplus : plusDepth p a b ≤ N) (hminus : minusDepth p a b ≤ N)
    (hM : min (a.factorization p) (b.factorization p) + N ≤ M) :
    (∑ i ∈ Finset.range M, layer p N i a b) = (minusDepth p a b : ℝ) - (plusDepth p a b : ℝ) := by
  let v := min (a.factorization p) (b.factorization p)
  let d := (Nat.dist a b).factorization p
  let e := (a + b).factorization p
  obtain ⟨hd, he⟩ := common_val_bounds hp ha hb hne
  change v ≤ d at hd
  change v ≤ e at he
  change d - v ≤ N at hminus
  change e - v ≤ N at hplus
  change v + N ≤ M at hM
  have hdN : d ≤ v + N := by omega
  have heN : e ≤ v + N := by omega
  have entry (i : ℕ) : layer p N i a b =
      (if i < d then (1 : ℝ) else 0) - (if i < e then 1 else 0) := by
    simp only [layer, hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne',
      hp.pow_dvd_iff_le_factorization (by omega : a + b ≠ 0)]
    change (if i < v + N then
      (if i < d then (1 : ℝ) else 0) - (if i < e then 1 else 0) else 0) = _
    by_cases hi : i < v + N
    · simp only [if_pos hi]
    · simp [hi, show ¬i < d by omega, show ¬i < e by omega]
  simp_rw [entry]
  rw [Finset.sum_sub_distrib, sum_lt_one (hdN.trans hM), sum_lt_one (heN.trans hM)]
  change (d : ℝ) - (e : ℝ) = ((d - v : ℕ) : ℝ) - ((e - v : ℕ) : ℝ)
  rw [Nat.cast_sub hd, Nat.cast_sub he]
  ring

private theorem layer_sum_diag {p N M a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hM : a.factorization p + N ≤ M) : (∑ i ∈ Finset.range M, layer p N i a a) ≤ (N : ℝ) := by
  let v := a.factorization p
  change v + N ≤ M at hM
  calc
    _ ≤ ∑ i ∈ Finset.range M,
        ((if i < v + N then (1 : ℝ) else 0) - (if i < v then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [layer, min_self, Nat.dist_self, dvd_zero, if_true]
      change (if i < v + N then (1 : ℝ) - (if p ^ (i + 1) ∣ a + a then 1 else 0) else 0) ≤ _
      by_cases hi : i < v
      · have hdvd : p ^ (i + 1) ∣ a := (hp.pow_dvd_iff_le_factorization ha.ne').2 hi
        simp [hi, show i < v + N by omega, dvd_add hdvd hdvd]
      · by_cases hc : i < v + N
        · simp only [if_neg hi, if_pos hc, sub_zero]
          split_ifs <;> norm_num
        · simp [hi, hc]
    _ = N := by
      rw [Finset.sum_sub_distrib, sum_lt_one hM, sum_lt_one (show v ≤ M by omega), Nat.cast_add]
      ring

theorem kern_sum_nonneg (B : Finset ℕ) {p : ℕ} (hp : p.Prime) (hB : ∀ a ∈ B, 0 < a)
    {T : ℝ} (hT : 0 ≤ T) (hplus : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → weight p a b ≤ T)
    (hminus : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → diffWeight p a b ≤ T) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, kern T p a b := by
  classical
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  let N := ⌊T / Real.log p⌋₊
  let M := B.sup (fun a => a.factorization p + N)
  have hM (a : ℕ) (ha : a ∈ B) : a.factorization p + N ≤ M :=
    Finset.le_sup (f := fun a : ℕ => a.factorization p + N) ha
  have hNT : (N : ℝ) * Real.log p ≤ T :=
    (le_div_iff₀ hlog).1 (Nat.floor_le (div_nonneg hT hlog.le))
  have pair_le (a : ℕ) (ha : a ∈ B) (b : ℕ) (hb : b ∈ B) :
      (∑ i ∈ Finset.range M, layer p N i a b) * Real.log p ≤ kern T p a b := by
    by_cases h : a = b
    · subst b
      rw [kern, if_pos rfl]
      exact (mul_le_mul_of_nonneg_right (layer_sum_diag hp (hB a ha) (hM a ha)) hlog.le).trans hNT
    · have hpN : plusDepth p a b ≤ N := Nat.le_floor ((le_div_iff₀ hlog).2 (hplus a ha b hb h))
      have hmN : minusDepth p a b ≤ N := Nat.le_floor ((le_div_iff₀ hlog).2 (hminus a ha b hb h))
      have hcap := (Nat.add_le_add_right (min_le_left (a.factorization p) (b.factorization p)) N).trans
        (hM a ha)
      rw [layer_sum_offdiag hp (hB a ha) (hB b hb) h hpN hmN hcap, kern, if_neg h,
        diffWeight, weight, sub_mul]
  calc
    0 ≤ (∑ i ∈ Finset.range M, ∑ a ∈ B, ∑ b ∈ B, layer p N i a b) * Real.log p :=
      mul_nonneg (Finset.sum_nonneg (fun i _ => layer_nonneg B hp N i)) hlog.le
    _ = ∑ a ∈ B, ∑ b ∈ B, (∑ i ∈ Finset.range M, layer p N i a b) * Real.log p := by
      rw [Finset.sum_comm (s := Finset.range M) (t := B)]
      simp_rw [Finset.sum_comm (s := Finset.range M) (t := B), Finset.sum_mul]
    _ ≤ _ := Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (pair_le a ha))

end Erdos126Aux
