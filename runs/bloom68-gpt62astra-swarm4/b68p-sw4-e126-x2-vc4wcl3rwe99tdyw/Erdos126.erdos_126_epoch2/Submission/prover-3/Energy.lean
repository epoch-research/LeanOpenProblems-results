import Submission.EnergyUpper
import Submission.Weak

/-! # Bounding a row of excess prime valuations

If a subset has all its pair sums with the anchor `a` divisible by a high power of `p`,
the subset occupies the residue of `-a`. At each extra prime-power level it contributes
`B.card ^ 2` to the collision energy. Positivity at all other levels and the upper energy
bound give a weak tail estimate for the row.
-/

namespace Erdos126

noncomputable def excess (a b p : ℕ) : ℝ :=
  (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p

theorem sum_excess_le (A S : Finset ℕ) (M a p : ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hM : ∀ x ∈ A, x ≤ M)
    (hprime : ∀ q ∈ S, Nat.Prime q)
    (hsmooth : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S)
    (ha : a ∈ A) (hp : p ∈ S) :
    ∑ b ∈ A, excess a b p ≤ (S.card + 1 : ℝ) * Real.sqrt A.card * Real.log (2*M : ℕ) := by
  classical
  have hap := hpos a ha
  have hMpos := hap.trans_le (hM a ha)
  have hprimep := hprime p hp
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hprimep.one_lt)
  let G := (2*a).factorization p
  let V (b : ℕ) := (a+b).factorization p
  change (∑ b ∈ A, ((V b-G : ℕ):ℝ) * Real.log p) ≤ _
  apply sum_le_of_weak_tail ⟨a, ha⟩ (Real.log_pos (by exact_mod_cast (by omega : 1 < 2*M))) (Nat.cast_nonneg _)
  · intro b hb
    have hmax : V b ≤ Nat.log p (2*M) := val_le_log_end hprimep (by omega) (by have := hM a ha; have := hM b hb; omega)
    apply le_trans _ (log_end_mul_le hprimep (by omega))
    gcongr
    omega
  · intro B hBA b hb he hmin
    have hBpos : (0:ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr ⟨b,hb⟩
    have hvg : G < V b := by
      by_contra! h
      simp only [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul, lt_self_iff_false] at he
    have hle (x) (hx : x ∈ B) : V b ≤ V x := by
      have hm := (mul_le_mul_iff_left₀ hlogp).mp (hmin x hx)
      have hnm : V b - G ≤ V x - G := by exact_mod_cast hm
      omega
    let I := Finset.Icc (G+1) (V b)
    let J (q : ℕ) := Finset.Icc 1 (Nat.log q (2*M))
    have hIJ : I ⊆ J p := by
      have hmax : V b ≤ Nat.log p (2*M) := val_le_log_end hprimep (by omega) (by have := hM a ha; have := hM b (hBA hb); omega)
      intro t ht
      have ht := Finset.mem_Icc.mp ht
      apply Finset.mem_Icc.mpr
      omega
    let C (q t : ℕ) := ∑ x ∈ B, ∑ y ∈ B, coll (q ^ t) x y
    have hC0 (q) (hq:q∈S) (t) : 0 ≤ C q t :=
      sum_coll_nonneg B (q^t) (pow_pos (hprime q hq).pos _)
    have hCI (t) (ht:t∈I) : C p t = (B.card : ℝ) * B.card := by
      have ht := Finset.mem_Icc.mp ht
      have hs (x) (hx:x∈B) : (x : ZMod (p^t)) = -(a : ZMod (p^t)) := by
        rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, add_comm]
        exact (hprimep.pow_dvd_iff_le_factorization (by omega)).mpr (ht.2.trans (hle x hx))
      have hna : -(a : ZMod (p^t)) ≠ (a : ZMod (p^t)) := by
        intro hn
        have hh : (a : ZMod (p^t)) + (a : ZMod (p^t)) = 0 := add_eq_zero_iff_eq_neg.mpr hn.symm
        rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff, ← two_mul] at hh
        have hv := (hprimep.pow_dvd_iff_le_factorization (by omega)).mp hh
        change t ≤ G at hv
        omega
      have helem (x) (hx:x∈B) (y) (hy:y∈B) : coll (p^t) x y = 1 := by
        simp [coll, hs x hx, hs y hy, hna]
      calc
        C p t = ∑ x ∈ B, ∑ y ∈ B, (1:ℝ) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => helem x hx y hy
        _ = _ := by simp
    have htel : (∑ t ∈ I, C p t) = ((V b-G : ℕ):ℝ) * ((B.card : ℝ) * B.card) := by
      rw [Finset.sum_congr rfl hCI]
      simp [I]
    have low : (B.card : ℝ) * (B.card * (((V b-G : ℕ):ℝ) * Real.log p)) ≤
        ∑ q ∈ S, (∑ t ∈ J q, C q t) * Real.log q := calc
      _ = (∑ t ∈ I, C p t) * Real.log p := by rw [htel]; ring
      _ ≤ (∑ t ∈ J p, C p t) * Real.log p := by
        apply mul_le_mul_of_nonneg_right _ hlogp.le
        exact Finset.sum_le_sum_of_subset_of_nonneg hIJ (fun i _ _ => hC0 p hp i)
      _ ≤ _ := Finset.single_le_sum (fun q hq => mul_nonneg (Finset.sum_nonneg fun i _ => hC0 q hq i)
        (Real.log_natCast_nonneg q)) hp
    have highe := sum_energy_le B S M hMpos (fun x hx=> hM x (hBA hx)) hprime
      (fun x hx y hy=> hsmooth x (hBA hx) y (hBA hy))
    have htotal := low.trans highe
    rw [mul_assoc] at htotal
    exact (mul_le_mul_iff_right₀ hBpos).mp htotal

end Erdos126
