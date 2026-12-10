import Submission.EnergyUpper
import Submission.Weak

/-! # Controlling excess valuations by residue collisions -/

namespace Erdos126

noncomputable def excess (a b p : ℕ) : ℝ :=
  (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p

private lemma coll_one_of_two {a x y q : ℕ} (hx : q ∣ a+x) (hy : q ∣ a+y)
    (h : ¬ q ∣ 2*a) : coll q x y = 1 := by
  have he {z : ℕ} (hz : q ∣ a+z) : (z : ZMod q) = -a := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff, add_comm]
    exact hz
  have hne : -(a : ZMod q) ≠ a := by
    intro hh
    apply h
    rw [← ZMod.natCast_eq_zero_iff, two_mul, Nat.cast_add, add_eq_zero_iff_eq_neg]
    exact hh.symm
  simp [coll, he hx, he hy, hne]

/-- Each prime obeys a weak tail estimate on its excess valuation, by counting equal
(non-opposite) residue pairs among all points in each superlevel set. -/
theorem sum_excess_le (A S : Finset ℕ) (M a p : ℕ) (hpos : ∀ x ∈ A, 0 < x)
    (hM : ∀ x ∈ A, x ≤ M) (hprime : ∀ q ∈ S, Nat.Prime q)
    (hsmooth : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S)
    (ha : a ∈ A) (hp : p ∈ S) : ∑ b ∈ A, excess a b p ≤
    (S.card + 1 : ℝ) * Real.sqrt A.card * Real.log (2*M : ℕ) := by
  have ha0 := hpos a ha
  have haM := hM a ha
  have hp' := hprime p hp
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp'.one_lt)
  let E := fun b => excess a b p
  let L := Real.log (2*M : ℕ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < 2*M))
  let e (b : ℕ) := (a+b).factorization p
  let d := (2*a).factorization p
  let J (t : ℕ) := Finset.Icc 1 (Nat.log t (2*M))
  have hval (b : ℕ) (hb : b ∈ A) : e b ≤ Nat.log p (2*M) :=
    val_le_log_end hp' (by omega) (by have := hM b hb; omega)
  apply sum_le_of_weak_tail ⟨a,ha⟩ hL (Nat.cast_nonneg _)
  · intro b hb
    calc
      excess a b p ≤ (Nat.log p (2*M) : ℝ) * Real.log p := by
        unfold excess; gcongr; exact (Nat.sub_le ..).trans (hval b hb)
      _ ≤ _ := log_end_mul_le hp' (by omega)
  intro B hBA b hb hEb hm
  have hbA := hBA hb
  have hdb : d < e b := by
    by_contra! h
    change 0 < ((e b - d : ℕ):ℝ) * Real.log p at hEb
    simp [Nat.sub_eq_zero_of_le h] at hEb
  have he (x : ℕ) (hx : x ∈ B) : e b ≤ e x := by
    have hw := hm x hx
    change ((e b - d : ℕ):ℝ) * Real.log p ≤ ((e x - d : ℕ):ℝ) * Real.log p at hw
    have hsub : e b - d ≤ e x - d := by exact_mod_cast le_of_mul_le_mul_right hw hl
    omega
  let c (q t : ℕ) := ∑ x ∈ B, ∑ y ∈ B, coll (q^t) x y
  have hc (q : ℕ) (hq : q ∈ S) (t : ℕ) : 0 ≤ c q t :=
    sum_coll_nonneg B _ (Nat.pow_pos (hprime q hq).pos)
  have hlev (t : ℕ) (ht : t ∈ Finset.Ioc d (e b)) : c p t = (B.card : ℝ)^2 := by
    obtain ⟨htd,hbt⟩ := Finset.mem_Ioc.mp ht
    have hga (x : ℕ) (hx : x ∈ B) : p^t ∣ a+x :=
      (hp'.pow_dvd_iff_le_factorization (by omega)).2 (hbt.trans (he x hx))
    have hq : ¬p^t ∣ 2*a := fun hh => Nat.not_le_of_gt htd
      ((hp'.pow_dvd_iff_le_factorization (by positivity)).mp hh)
    have h1 (x : ℕ) (hx : x ∈ B) : (∑ y ∈ B, coll (p^t) x y) = (B.card : ℝ) := by
      calc
        _ = ∑ y ∈ B, (1 : ℝ) := Finset.sum_congr rfl fun y hy =>
          coll_one_of_two (hga x hx) (hga y hy) hq
        _ = _ := by simp
    dsimp [c]
    calc
      _ = ∑ _ ∈ B, (B.card : ℝ) := Finset.sum_congr rfl h1
      _ = _ := by simp [pow_two]
  have hJ : Finset.Ioc d (e b) ⊆ J p := by
    intro i hi
    obtain ⟨hil,hir⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, hir.trans (hval b hbA)⟩
  have hcount : (B.card : ℝ)^2 * ((e b - d : ℕ):ℝ) ≤ ∑ t ∈ J p, c p t := by
    calc
      _ = ∑ _ ∈ Finset.Ioc d (e b), (B.card : ℝ)^2 := by simp [Nat.card_Ioc, mul_comm]
      _ = ∑ t ∈ Finset.Ioc d (e b), c p t := Finset.sum_congr rfl fun _ ht => (hlev _ ht).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hJ fun t _ _ => hc p hp t
  let K q := (∑ t ∈ J q, c q t) * Real.log q
  have htot : (B.card : ℝ)^2 * excess a b p ≤ ∑ q ∈ S, K q := by
    rw [excess, ← mul_assoc]
    calc
      _ ≤ K p := mul_le_mul_of_nonneg_right hcount hl.le
      _ ≤ _ := Finset.single_le_sum (f := K) (fun q hq =>
        mul_nonneg (Finset.sum_nonneg fun t _ => hc q hq t) (Real.log_natCast_nonneg q)) hp
  have hcap := sum_energy_le B S M (by omega) (fun x hx => hM x (hBA hx)) hprime
    (fun x hx y hy hxy => hsmooth x (hBA hx) y (hBA hy) hxy)
  have h := htot.trans hcap
  rw [pow_two, mul_assoc, mul_assoc] at h
  apply le_of_mul_le_mul_left h
  exact_mod_cast Finset.card_pos.mpr ⟨b,hb⟩

end Erdos126
