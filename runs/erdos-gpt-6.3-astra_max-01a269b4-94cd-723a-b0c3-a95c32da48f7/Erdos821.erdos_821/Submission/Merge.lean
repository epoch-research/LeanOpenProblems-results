import Submission.Inputs

/-! Merging the marked-prime expansion with clean divisor weights. -/
namespace E821.Band
open Finset

variable (b : Band) (D S : Finset ℕ) (A : ℕ → ℂ)
  (hd : ∀ d ∈ D, 0 < d ∧ b.clean d) (hs : ∀ j ∈ S, b.clean j) (i t : ℕ)

lemma clean_mul {d j : ℕ} (hd : b.clean d) (hj : b.clean j) : b.clean (d*j) := by
  intro p hp h
  exact ((b.prime p hp).dvd_mul.mp h).elim (hd p hp) (hj p hp)

lemma cardP_coprime {n : ℕ} (hn : b.clean n) (U : Finset b.Pr) :
    Nat.Coprime (b.cardP U) n := by
  exact Nat.Coprime.prod_left fun p _ => (b.pr p).coprime_iff_not_dvd.mpr (hn _ p.property)

lemma marks_mul_cardP {d : ℕ} (h : b.clean d) (U : Finset b.Pr) :
    b.marks (d * b.cardP U) = U := by
  ext p
  rw [b.marks_mem, (b.pr p).dvd_mul, or_iff_right (h _ p.property), cardP,
    (b.pr p).prime.dvd_finsetProd_iff]
  simp [fun q : b.Pr => Nat.prime_dvd_prime_iff_eq (b.pr p) (b.pr q)]

lemma mixCoef_mul_cardP {d : ℕ} (h : b.clean d) (U : Finset b.Pr) :
    b.mixCoef i A (d * b.cardP U) = (b.score i U.card : ℂ) * A d := by
  rw [mixCoef, b.marks_mul_cardP h, Nat.mul_div_cancel _ (b.cardP_pos U)]

include hd

theorem merge_mem (n : ℕ) (hn : n ∈ b.merged D t) :
    ∃ d ∈ D, ∃ U ∈ b.small t, n = d * b.cardP U ∧
      b.mixCoef i A n = (b.score i U.card : ℂ) * A d := by
  obtain ⟨⟨d, U⟩, h, rfl⟩ := mem_image.mp hn
  obtain ⟨hd', hu⟩ := mem_product.mp h
  exact ⟨d, hd', U, hu, rfl, b.mixCoef_mul_cardP A i (hd d hd').2 U⟩

/-- The marks recover the second coordinate, so merging loses no summands. -/
private lemma sum_merged (f : ℕ → ℂ) :
    ∑ n ∈ b.merged D t, f n = ∑ U ∈ b.small t, ∑ d ∈ D, f (d * b.cardP U) := by
  rw [merged, sum_image, sum_product, sum_comm]
  rintro ⟨d, U⟩ hdU ⟨e, V⟩ heV h
  change d * b.cardP U = e * b.cardP V at h
  have hm := congrArg b.marks h
  rw [b.marks_mul_cardP (hd d (mem_product.mp hdU).1).2,
      b.marks_mul_cardP (hd e (mem_product.mp heV).1).2] at hm
  subst V
  rw [Nat.eq_of_mul_eq_mul_right (b.cardP_pos U) h]

include hs

theorem invariant_jdv : b.invariant (jdv D A S) := by
  intro p hp n
  unfold jdv
  refine sum_congr rfl fun d hd' => sum_congr rfl fun j hj => ?_
  have h := b.clean_mul (hd d hd').2 (hs j hj)
  have hc := (b.prime p hp).coprime_iff_not_dvd.mpr (h p hp)
  simp only [hc.symm.dvd_mul_left]

/-- Factor out a weight whose effect on a clean divisor depends only on the
added marks. Both the pointwise and density kernels have this property. -/
private lemma merge_sum (F : ℕ → ℂ → ℂ) (g : Finset b.Pr → ℂ)
    (hf : ∀ U m, b.clean m → ∀ a, F (b.cardP U * m) ((b.score i U.card : ℂ) * a) =
      g U * F m a) :
    (∑ n ∈ b.merged D t, ∑ j ∈ S, F (n*j) (b.mixCoef i A n)) =
      (∑ U ∈ b.small t, g U) * ∑ d ∈ D, ∑ j ∈ S, F (d*j) (A d) := by
  rw [b.sum_merged D hd t, sum_mul]
  refine sum_congr rfl fun U _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d hd' => ?_
  rw [b.mixCoef_mul_cardP A i (hd d hd').2, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_comm d (b.cardP U), mul_assoc]
  exact hf U _ (b.clean_mul (hd d hd').2 (hs j hj)) _

/-- On clean inputs the merged divisor sum multiplies by the truncated marker. -/
theorem merge_value (n : ℕ) :
    jdv (b.merged D t) (b.mixCoef i A) S n = (b.approx i t n : ℂ) * jdv D A S n := by
  rw [approx, Complex.ofReal_sum]
  refine b.merge_sum D S A hd hs i t (fun m a => if m ∣ n then a else 0) _ ?_
  intro U m hm a
  have hc := b.cardP_coprime hm U
  have split_dvd : b.cardP U * m ∣ n ↔ b.cardP U ∣ n ∧ m ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases hu : b.cardP U ∣ n <;> simp [split_dvd, hu, mul_ite]

/-- At moduli below the band the marked product only contributes its mean. -/
theorem merge_den (q : ℕ) (hq : 1 ≤ q) (hp : ∀ p ∈ b.P, q < p) :
    jden (b.merged D t) (b.mixCoef i A) S q = (b.ave i t : ℂ) * jden D A S q := by
  have hq' : b.clean q := fun p h => Nat.not_dvd_of_pos_of_lt hq (hp p h)
  rw [ave, Complex.ofReal_sum]
  refine b.merge_sum D S A hd hs i t (fun m a => if q ∣ m then a / (m:ℂ) else 0) _ ?_
  intro U m _ a
  simp only [Complex.ofReal_div, Complex.ofReal_natCast, (b.cardP_coprime hq' U).symm.dvd_mul_left,
    Nat.cast_mul, mul_ite, mul_zero, div_mul_div_comm]

end E821.Band
