import Submission.TransferSetup

/-!
# Dilation identity

Conditioning on the auxiliary divisor `period S` turns each atom into a
marked correlation at shift `p`. The divisibility term of the mark restricts the
sum to multiples of `p`, giving a correlation at shift one.
-/
noncomputable section
namespace ET.DI
open Pad Finset Transfer

lemma invariant_period {S : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ q ∈ S, ∀ n, f (q*n) = f n) (n : ℕ) : f (period S * n) = f n := by
  induction S using Finset.induction_on with
  | empty => simp [period]
  | @insert q S hq ih =>
    rw [period, prod_insert hq, Nat.mul_assoc, hf q (mem_insert_self ..)]
    exact ih fun p hp ↦ hf p (mem_insert_of_mem hp)

/-- Change variables from the multiples of `r` in `(0,rX]` to `(0,X]`. -/
lemma avg_multiples {r X : ℕ} (hr : 0 < r) (hX : 0 < X) (F : ℕ → ℝ) :
    avg (r*X) (fun n ↦ if r ∣ n then F n else 0) =
      1 / (r:ℝ) * avg X (fun m ↦ F (r*m)) := by
  have he : ((r*X : ℕ) : ℝ) / r = (X:ℝ) := by
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hr.ne')]
  have hm := EP.sum_multiples hr ((r*X : ℕ) : ℝ) F
  rw [he] at hm
  simp only [box, Nat.floor_zero, Nat.floor_natCast] at hm
  rw [avg, hm, avg, Nat.cast_mul]
  field_simp

lemma avg_joint_mul {Q S : Finset ℕ} (h : Safe Q) (hs : S ∈ Q.powerset)
    {X : ℕ} (hX : 0 < X) (F : ℕ → ℝ) :
    avg (period S * X) (fun n ↦ den Q n * post Q n S * F n) =
      prior Q S * avg X (fun m ↦ F (period S * m)) := by
  have hr := (h.sub (mem_powerset.mp hs)).pos
  simp only [joint h (mem_powerset.mp hs), mul_assoc, mul_avg, ite_mul, zero_mul]
  rw [avg_multiples hr hX, mul_avg, ← mul_assoc (1 / _ : ℝ),
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne'), one_mul]

lemma avg_mark {p X : ℕ} (hp : 0 < p) (hX : 0 < X) {f g : ℕ → ℝ}
    (hf : ∀ n, f (p*n) = f n) (hg : ∀ n, g (p*n) = g n) :
    avg (p*X) (fun n ↦ mark p n * f n * g (n+p)) =
      1 / (p:ℝ) * corr X f g 1 - 1 / (p:ℝ) * corr (p*X) f g p := by
  simp only [mark, sub_mul, mul_assoc, ite_mul, zero_mul, one_mul, avg_sub, mul_avg]
  rw [avg_multiples hp hX]
  simp only [corr, ← Nat.mul_add_one, hf, hg]

lemma avg_atom {P Q S : Finset ℕ} {u : Cutoff} {J k p X : ℕ} {B δ : ℝ}
    (h : Ready P Q u J k B δ) (hp : p ∈ P) (hs : S ∈ Q.powerset) (hX : 0 < X)
    {f g : ℕ → ℝ} (hf : Invariant P Q f) (hg : Invariant P Q g) :
    avg (step p S * X) (atom Q f g p S) =
      prior Q S * (1 / (p:ℝ) * corr X f g 1 - 1 / (p:ℝ) * corr (p*X) f g p) := by
  have pp := (h.prime p hp).pos
  have hm (n : ℕ) : mark p (period S * n) = mark p n := by
    simp only [mark, (coprime_aux h hp hs).dvd_mul_left]
  have ha : atom Q f g p S = fun n ↦ den Q n * post Q n S *
      (mark p n * f n * g (n + step p S)) := by
    funext n
    simp only [atom, mul_assoc]
  have he : step p S = period S * p := Nat.mul_comm ..
  rw [ha, he, Nat.mul_assoc, avg_joint_mul h.safe hs (Nat.mul_pos pp hX)]
  simp only [hm, ← Nat.mul_add, hf.aux S hs, hg.aux S hs]
  rw [avg_mark pp hX (hf.prime p hp) (hg.prime p hp)]

end ET.DI

namespace ET.Transfer
open Pad Finset

/-- The full graph sum is the difference of the shift-one and prime-shift correlations. -/
theorem dilation_identity {P Q : Finset ℕ} {u : Cutoff} {J k : ℕ} {B δ : ℝ}
    (h : Ready P Q u J k B δ) (X : ℕ) (hX : 0 < X) {f g : ℕ → ℝ}
    (hf : Invariant P Q f) (hg : Invariant P Q g) :
    full P Q X f g = mass P * corr X f g 1 -
      ∑ p ∈ P, (1 / (p:ℝ)) * corr (p*X) f g p := by
  rw [full, mass, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [sum_congr rfl (fun S hs ↦ DI.avg_atom h hp hs hX hf hg), ← sum_mul, prior_sum, one_mul]

/-- The period bound puts every required prime dilation within the stability range. -/
theorem invariant_of_stable {P Q : Finset ℕ} {u : Cutoff} {J k : ℕ} {B δ : ℝ}
    (h : Ready P Q u J k B δ) {R : ℝ} (hR : (period P:ℝ) * period Q ≤ R)
    {f : ℕ → ℝ} (hf : Stable R f) : Invariant P Q f := by
  have bound {p : ℕ} (hd : p ∣ period P * period Q) : (p:ℝ) ≤ R := by
    have hp := Nat.le_of_dvd (Nat.mul_pos (period_pos h.prime) h.safe.pos) hd
    exact le_trans (by exact_mod_cast hp) hR
  constructor
  · intro p hp
    exact hf p (h.prime p hp) (bound (dvd_mul_of_dvd_left (dvd_period hp) _))
  · intro S hs n
    refine DI.invariant_period (fun q hq ↦ ?_) n
    have hq' := mem_powerset.mp hs hq
    exact hf q (h.safe.prime q hq') (bound (dvd_mul_of_dvd_right (dvd_period hq') _))

end ET.Transfer
