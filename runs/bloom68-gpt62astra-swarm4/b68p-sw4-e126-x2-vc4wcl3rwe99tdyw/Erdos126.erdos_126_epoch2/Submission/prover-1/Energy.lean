import Submission.EnergyUpper
import Submission.Weak

/-!
# Bounds on the excess prime valuations along one row

Above the valuation of `2*a`, a common congruence `x ≡ -a` cannot also give
opposite residues. Thus a set all of whose row entries have large excess gives
a quadratic contribution to the collision energy at each intervening level.
-/

namespace Erdos126

noncomputable def excess (a b p : ℕ) : ℝ :=
  (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p

private theorem coll_eq_one {m a x y : ℕ} (hx : m ∣ a+x) (hy : m ∣ a+y)
    (hnot : ¬ m ∣ 2*a) : coll m x y = 1 := by
  have reduce (z : ℕ) (hz : m ∣ a+z) : (z : ZMod m) = -(a : ZMod m) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, Nat.add_comm, ZMod.natCast_eq_zero_iff]
    exact hz
  have ha : (-(a : ZMod m)) ≠ a := by
    intro hh
    apply hnot
    rw [← ZMod.natCast_eq_zero_iff, two_mul, Nat.cast_add]
    exact add_eq_zero_iff_eq_neg.mpr hh.symm
  simp [coll, reduce x hx, reduce y hy, ha]

private theorem weak_excess (A S : Finset ℕ) (M a p : ℕ)
    (hpos : ∀ x ∈ A, 0 < x) (hM : ∀ x ∈ A, x ≤ M) (hprime : ∀ q ∈ S, Nat.Prime q)
    (hsmooth : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S)
    (ha : a ∈ A) (hp : p ∈ S) (B : Finset ℕ) (hBA : B ⊆ A) (b : ℕ) (hb : b ∈ B)
    (hE : 0 < excess a b p) (hmin : ∀ x ∈ B, excess a b p ≤ excess a x p) :
    (B.card : ℝ) * excess a b p ≤ S.card * Real.log (2*M : ℕ) := by
  classical
  have hpp := hprime p hp
  have hL : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
  let v := (2*a).factorization p
  let w (x : ℕ) := (a+x).factorization p
  have hvlt : v < w b := by
    by_contra! hle
    have hz : w b - v = 0 := by omega
    change 0 < ((w b-v : ℕ) : ℝ) * Real.log p at hE
    simp [hz] at hE
  have hw_le (x : ℕ) (hx : x ∈ B) : w b ≤ w x := by
    have he := hmin x hx
    change ((w b - v : ℕ) : ℝ) * Real.log p ≤ ((w x - v : ℕ) : ℝ) * Real.log p at he
    have hn : w b - v ≤ w x - v := by exact_mod_cast (le_of_mul_le_mul_right he hL)
    omega
  have hapos := hpos a ha
  have haM := hM a ha
  have hbM := hM b (hBA hb)
  let I := Finset.Icc (v+1) (w b)
  let C (q t : ℕ) := ∑ x ∈ B, ∑ y ∈ B, coll (q^t) x y
  have hsub : I ⊆ Finset.Icc 1 (Nat.log p (2*M)) := by
    intro t ht
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp ht
    have hwl : w b ≤ Nat.log p (2*M) := val_le_log_end hpp (by omega) (by omega)
    exact Finset.mem_Icc.mpr ⟨by omega, h2.trans hwl⟩
  have hC (q : ℕ) (hq : q ∈ S) (t : ℕ) : 0 ≤ C q t :=
    sum_coll_nonneg B _ (Nat.pow_pos (hprime q hq).pos)
  have hval (t : ℕ) (ht : t ∈ I) : C p t = (B.card : ℝ)^2 := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ht
    have hnot : ¬p^t ∣ 2*a := by
      rw [hpp.pow_dvd_iff_le_factorization (by omega)]
      change ¬ t ≤ v
      omega
    have hd (x : ℕ) (hx : x ∈ B) : p^t ∣ a+x := by
      rw [hpp.pow_dvd_iff_le_factorization (by omega)]
      exact hu.trans (hw_le x hx)
    calc
      C p t = ∑ x ∈ B, ∑ y ∈ B, (1 : ℝ) :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
          coll_eq_one (hd x hx) (hd y hy) hnot
      _ = _ := by simp [sq, nsmul_eq_mul]
  have hlevels : (∑ t ∈ I, C p t) = ((w b - v : ℕ) : ℝ) * B.card^2 := by
    rw [Finset.sum_congr rfl hval]
    simp [I, Nat.card_Icc, nsmul_eq_mul]
  have hroute : (B.card : ℝ)^2 * excess a b p ≤ (B.card : ℝ) * S.card * Real.log (2*M : ℕ) := by
    calc
      (B.card : ℝ)^2 * excess a b p = (∑ t ∈ I, C p t) * Real.log p := by
        rw [hlevels]; change _^2 * (((w b-v:ℕ):ℝ)*_) = _; ring
      _ ≤ (∑ t ∈ Finset.Icc 1 (Nat.log p (2*M)), C p t) * Real.log p := by
        apply mul_le_mul_of_nonneg_right _ hL.le
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => hC p hp t
      _ ≤ ∑ q ∈ S, (∑ t ∈ Finset.Icc 1 (Nat.log q (2*M)), C q t) * Real.log q := by
        exact Finset.single_le_sum (s := S) (f := fun q => (∑ t ∈ Finset.Icc 1 (Nat.log q (2*M)), C q t) * Real.log q)
          (fun q hq => mul_nonneg (Finset.sum_nonneg (fun t _ => hC q hq t)) (Real.log_natCast_nonneg _)) hp
      _ ≤ _ := sum_energy_le B S M (by omega) (fun x hx => hM x (hBA hx)) hprime
        (fun x hx y hy hne => hsmooth x (hBA hx) y (hBA hy) hne)
  have hcard : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (show B.Nonempty from ⟨b,hb⟩)
  exact le_of_mul_le_mul_left (a := (B.card : ℝ)) (by linarith only [hroute]) hcard

theorem sum_excess_le (A S : Finset ℕ) (M a p : ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (hM : ∀ x ∈ A, x ≤ M) (hprime : ∀ q ∈ S, Nat.Prime q)
    (hsmooth : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S)
    (ha : a ∈ A) (hp : p ∈ S) :
    ∑ b ∈ A, excess a b p ≤ (S.card + 1 : ℝ) * Real.sqrt A.card * Real.log (2*M : ℕ) := by
  have hapos := hpos a ha
  have haM := hM a ha
  apply sum_le_of_weak_tail ⟨a,ha⟩ (Real.log_pos (by exact_mod_cast (by omega : 1 < 2*M))) (Nat.cast_nonneg _)
  · intro b hb
    have hbM := hM b hb
    have hh := val_le_log_end (hprime p hp) (n := a+b) (H := 2*M) (by omega) (by omega)
    apply le_trans ?_ (log_end_mul_le (hprime p hp) (by omega : 0 < 2*M))
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
    exact_mod_cast (by omega : (a+b).factorization p - (2*a).factorization p ≤ Nat.log p (2*M))
  · exact weak_excess A S M a p hpos hM hprime hsmooth ha hp

end Erdos126
