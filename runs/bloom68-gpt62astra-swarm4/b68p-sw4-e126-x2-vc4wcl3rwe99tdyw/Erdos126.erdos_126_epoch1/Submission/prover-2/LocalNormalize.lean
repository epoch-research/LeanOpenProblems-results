import FormalConjecturesUtil

/-! # Prime exponents of gcd-normalized sums and distances -/

namespace E126

/-- For equal `p`-exponents, dividing by the gcd has the same effect on the
`p`-exponents of the sum and distance as removing the common `p`-power. -/
theorem local_normalize_eq {a b p : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (he : a.factorization p = b.factorization p) :
    let u := (a + b) / (a.gcd b)
    let v := (Nat.dist a b) / (a.gcd b)
    let a' := ordCompl[p] a
    let b' := ordCompl[p] b
    u.factorization p = (a' + b').factorization p ∧
      v.factorization p = (Nat.dist a' b').factorization p := by
  intro u v a' b'
  let t := ordProj[p] a
  have hat : a = t * a' := (Nat.ordProj_mul_ordCompl_eq_self a p).symm
  have hbt : b = t * b' := by
    rw [show t = ordProj[p] b from congrArg (p ^ ·) he]
    exact (Nat.ordProj_mul_ordCompl_eq_self b p).symm
  have hs : a + b = t * (a' + b') :=
    (congrArg₂ Nat.add hat hbt).trans (Nat.mul_add ..).symm
  have hv : Nat.dist a b = t * Nat.dist a' b' :=
    (congrArg₂ Nat.dist hat hbt).trans (Nat.dist_mul_left ..)
  have hg : (a.gcd b).factorization p = a.factorization p := by
    simp [Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply, he]
  have cancel {n r : ℕ} (hd : a.gcd b ∣ n) (hn : n ≠ 0) (hnr : n = t * r) :
      (n / (a.gcd b)).factorization p = r.factorization p := by
    have hr : r ≠ 0 := fun h => hn (by simp [hnr, h])
    rw [Nat.factorization_div hd, Finsupp.tsub_apply, hg, hnr,
      Nat.factorization_mul (Nat.ordProj_pos a p).ne' hr, Finsupp.add_apply,
      show t.factorization p = a.factorization p from Nat.factorization_pow_self hp,
      Nat.add_sub_cancel_left]
  have da := Nat.gcd_dvd_left a b
  have db := Nat.gcd_dvd_right a b
  exact ⟨cancel (dvd_add da db) (by omega) hs,
    cancel (dvd_add (Nat.dvd_sub da db) (Nat.dvd_sub db da)) (Nat.dist_pos_of_ne hne).ne' hv⟩

/-- If the `p`-exponents differ, neither gcd-normalized entry has a `p`-factor. -/
theorem local_normalize_ne {a b p : ℕ} (_hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : a ≠ b) (he : a.factorization p ≠ b.factorization p) :
    let u := (a + b) / (a.gcd b)
    let v := (Nat.dist a b) / (a.gcd b)
    u.factorization p = 0 ∧ v.factorization p = 0 := by
  dsimp only
  -- If replacing either input by `n` preserves the gcd, the three pairwise
  -- minima of exponents coincide. Since the input exponents differ, the
  -- exponent of `n` must itself be the minimum.
  have cancel {n : ℕ} (hn : n ≠ 0) (h₁ : a.gcd n = a.gcd b) (h₂ : n.gcd b = a.gcd b) :
      (n / (a.gcd b)).factorization p = 0 := by
    have hd : a.gcd b ∣ n := h₁ ▸ Nat.gcd_dvd_right a n
    have h₁' := congrArg (fun k : ℕ => k.factorization p) h₁
    have h₂' := congrArg (fun k : ℕ => k.factorization p) h₂
    rw [Nat.factorization_div hd, Finsupp.tsub_apply]
    simp only [Nat.factorization_gcd ha.ne' hb.ne', Nat.factorization_gcd ha.ne' hn,
      Nat.factorization_gcd hn hb.ne', Finsupp.inf_apply] at h₁' h₂' ⊢
    omega
  constructor
  · exact cancel (by omega) (Nat.gcd_self_add_right a b) (Nat.gcd_add_self_left b a)
  · apply cancel (Nat.dist_pos_of_ne hne).ne' <;>
      rcases le_total a b with h | h <;> simp [Nat.dist, h]

end E126
