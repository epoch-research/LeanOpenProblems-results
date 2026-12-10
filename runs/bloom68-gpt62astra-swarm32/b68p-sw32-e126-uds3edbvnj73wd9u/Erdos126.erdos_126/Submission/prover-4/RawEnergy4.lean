import FormalConjecturesUtil

/-! A single-place energy estimate, by counting equal and opposite residue classes. -/

namespace Erdos126

private theorem dvd_dist_cast4 (m a b : ℕ) :
    m ∣ Nat.dist a b ↔ (b : ZMod m) = (a : ZMod m) := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff]
    exact eq_comm
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.modEq_iff_dvd' h, ← ZMod.natCast_eq_natCast_iff]

private theorem dvd_add_cast4 (m a b : ℕ) :
    m ∣ a + b ↔ (b : ZMod m) = -(a : ZMod m) := by
  calc
    m ∣ a + b ↔ ((a+b : ℕ) : ZMod m) = ((0:ℕ) : ZMod m) := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_zero_iff_dvd]
    _ ↔ (b : ZMod m) = -(a : ZMod m) := by simp [eq_neg_iff_add_eq_zero, add_comm]

private theorem level_energy4 (B : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    -(B.card : ℝ) ≤ ∑ xy ∈ B.offDiag,
      ((if m ∣ Nat.dist xy.1 xy.2 then (1 : ℝ) else 0) -
       (if m ∣ xy.1 + xy.2 then (1 : ℝ) else 0)) := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  let w : ZMod m → ℝ := fun t => (B.filter (fun i : ℕ => (i : ZMod m) = t)).card
  have hcount (g : ZMod m → ZMod m) :
      ∑ xy ∈ B ×ˢ B, (if (xy.2 : ZMod m) = g (xy.1 : ZMod m) then (1 : ℝ) else 0) =
        ∑ t : ZMod m, w t * w (g t) := by
    rw [Finset.sum_product]
    conv_lhs => arg 2; intro x; rw [Finset.sum_boole]
    change ∑ x ∈ B, w (g (x : ZMod m)) = _
    rw [← Finset.sum_fiberwise B (fun i : ℕ => (i : ZMod m))
      (fun i => w (g (i : ZMod m)))]
    apply Finset.sum_congr rfl
    intro t ht
    calc
      _ = ∑ i ∈ B.filter (fun i : ℕ => (i : ZMod m) = t), w (g t) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp [w, nsmul_eq_mul]
  have hperm := Equiv.sum_comp (Equiv.neg (ZMod m)) (fun t => w t * w t)
  change ∑ t : ZMod m, w (-t) * w (-t) = ∑ t : ZMod m, w t * w t at hperm
  have hsq : ∑ t : ZMod m, (w t - w (-t))^2 ≥ 0 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hxy : 2 * ∑ t : ZMod m, w t * w (-t) ≤
      ∑ t : ZMod m, w t * w t + ∑ t : ZMod m, w (-t) * w (-t) := by
    calc
      _ = ∑ t : ZMod m, 2 * (w t * w (-t)) := Finset.mul_sum ..
      _ ≤ ∑ t : ZMod m, (w t * w t + w (-t) * w (-t)) :=
          Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (w i - w (-i))])
      _ = _ := Finset.sum_add_distrib
  have hfull : 0 ≤ ∑ xy ∈ B ×ˢ B,
      ((if m ∣ Nat.dist xy.1 xy.2 then (1 : ℝ) else 0) -
       (if m ∣ xy.1 + xy.2 then (1 : ℝ) else 0)) := by
    simp only [Finset.sum_sub_distrib, dvd_dist_cast4, dvd_add_cast4]
    have hid := hcount id
    simp only [id_eq] at hid
    rw [hid, hcount Neg.neg]
    linarith
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _),
      Finset.sum_diag] at hfull
  have hdiag : ∑ z ∈ B,
      ((if m ∣ Nat.dist z z then (1 : ℝ) else 0) -
       (if m ∣ z + z then (1 : ℝ) else 0)) ≤ B.card := by
    calc
      _ ≤ ∑ z ∈ B, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by split_ifs <;> norm_num)
      _ = _ := by simp
  dsimp only at hfull
  linarith

private theorem fact_repr4 {q n L : ℕ} (hq : q.Prime) (hn : n ≠ 0)
    (hL : n.factorization q ≤ L) :
    (n.factorization q : ℝ) = ∑ i ∈ Finset.range L,
       if q ^ (i+1) ∣ n then (1 : ℝ) else 0 := by
  classical
  have he : (Finset.range L).filter (fun i : ℕ => q ^ (i+1) ∣ n) =
      Finset.range (n.factorization q) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hq.pow_dvd_iff_le_factorization hn]
    omega
  simp [Finset.sum_boole, he]

/-- The discrepancy between the valuation of pairwise differences and pairwise sums
has lower bound just a single logarithmic height per summand on the diagonal. -/
theorem energy4 {B : Finset ℕ} {q M : ℕ} (hq : q.Prime)
    (hm : ∀ b ∈ B, 0 < b ∧ b ≤ M) :
    -(B.card : ℝ) * Real.log (2*M : ℕ) ≤
      ∑ xy ∈ B.offDiag, (((Nat.dist xy.1 xy.2).factorization q : ℝ) -
        ((xy.1 + xy.2).factorization q : ℝ)) * Real.log q := by
  classical
  rcases B.eq_empty_or_nonempty with hB | ⟨b,hb⟩
  · simp [hB]
  have hM : M ≠ 0 := (lt_of_lt_of_le (hm b hb).1 (hm b hb).2).ne'
  let L := Nat.log q (2*M)
  have hlog : (L : ℝ) * Real.log q ≤ Real.log (2*M : ℕ) := by
    rw [← Real.log_pow]
    have hp : (0 : ℝ) < q := by exact_mod_cast hq.pos
    apply Real.log_le_log (pow_pos hp _)
    exact_mod_cast Nat.pow_log_le_self q (mul_ne_zero (by decide) hM)
  have hbound (n : ℕ) (hn : n ≠ 0) (hnM : n ≤ 2*M) : n.factorization q ≤ L := by
    apply Nat.le_log_of_pow_le hq.one_lt
    apply le_trans _ hnM
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((hq.pow_dvd_iff_le_factorization hn).2 le_rfl)
  have hrepr (xy : ℕ × ℕ) (hxy : xy ∈ B.offDiag) :
      (((Nat.dist xy.1 xy.2).factorization q : ℝ) - ((xy.1+xy.2).factorization q : ℝ)) =
      ∑ i ∈ Finset.range L,
       ((if q ^ (i+1) ∣ Nat.dist xy.1 xy.2 then (1 : ℝ) else 0) -
        (if q ^ (i+1) ∣ xy.1+xy.2 then (1 : ℝ) else 0)) := by
    obtain ⟨ha,hb,hne⟩ := Finset.mem_offDiag.mp hxy
    have hd : Nat.dist xy.1 xy.2 ≠ 0 := fun h => hne (Nat.eq_of_dist_eq_zero h)
    have hsum : xy.1+xy.2 ≠ 0 := by have := (hm _ ha).1; omega
    have haM := (hm _ ha).2; have hbM := (hm _ hb).2
    rw [Finset.sum_sub_distrib,
      ← fact_repr4 hq hd (hbound _ hd (by unfold Nat.dist; omega)),
      ← fact_repr4 hq hsum (hbound _ hsum (by omega))]
  have havg : -(B.card : ℝ) * L ≤ ∑ xy ∈ B.offDiag,
        (((Nat.dist xy.1 xy.2).factorization q : ℝ) - ((xy.1+xy.2).factorization q : ℝ)) := by
    calc
      _ = ∑ i ∈ Finset.range L, -(B.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.range L, ∑ xy ∈ B.offDiag,
       ((if q ^ (i+1) ∣ Nat.dist xy.1 xy.2 then (1 : ℝ) else 0) -
        (if q ^ (i+1) ∣ xy.1+xy.2 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun i _ => level_energy4 B (pow_pos hq.pos _))
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i hi => (hrepr i hi).symm)
  rw [← Finset.sum_mul]
  calc
    _ ≤ -(B.card : ℝ) * ((L : ℝ) * Real.log q) := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (Nat.cast_nonneg _))
    _ = -(B.card : ℝ) * L * Real.log q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right havg (Real.log_natCast_nonneg _)

end Erdos126
