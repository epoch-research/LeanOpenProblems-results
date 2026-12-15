import Submission.Heights

/-!
# Prime powers in reduced sums and differences

Divisibility by a positive prime power is determined by the two valuations and
by the residues of the prime-free parts. This gives the valuation gap between
reduced sums and differences inside a cluster.
-/

namespace Erdos126

private theorem dvd_add_iff_neg {m x y : ℕ} :
    m ∣ x + y ↔ (x : ZMod m) = -(y : ZMod m) := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, eq_neg_iff_add_eq_zero]

private theorem dvd_dist_iff_eq {m x y : ℕ} :
    m ∣ x.dist y ↔ (x : ZMod m) = (y : ZMod m) := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

/-- Strip the common prime power before dividing by the remaining, prime-to-`p` gcd.
The operation on residues is negation for the sum and the identity for the distance. -/
private theorem pow_dvd_normalized_of_le {p a b k : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hk : 0 < k) (hab : a.factorization p ≤ b.factorization p) (f : ℕ → ℕ → ℕ)
    (r : (m : ℕ) → ZMod m → ZMod m) (hzero : ∀ m, r m 0 = 0)
    (hscale : ∀ d x y, f (d * x) (d * y) = d * f x y)
    (hdvd : ∀ m x y, m ∣ f x y ↔ (x : ZMod m) = r m (y : ZMod m)) :
    p ^ k ∣ f a b / a.gcd b ↔ a.factorization p = b.factorization p ∧
      (↑(ordCompl[p] a) : ZMod (p ^ k)) = r (p ^ k) ↑(ordCompl[p] b) := by
  let d := ordProj[p] a
  let x := ordCompl[p] a
  let y := p ^ (b.factorization p - a.factorization p) * ordCompl[p] b
  have ha' : d * x = a := Nat.ordProj_mul_ordCompl_eq_self a p
  have hb' : d * y = b := by
    dsimp [d, y]
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab]
    exact Nat.ordProj_mul_ordCompl_eq_self b p
  have hnormalized : f a b / a.gcd b = f x y / x.gcd y := by
    calc
      f a b / a.gcd b = f (d * x) (d * y) / (d * x).gcd (d * y) :=
        congrArg₂ (fun u v => f u v / u.gcd v) ha'.symm hb'.symm
      _ = f x y / x.gcd y := by
        rw [hscale, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ (Nat.ordProj_pos a p)]
  have hgcd : x.gcd y ∣ f x y := by
    apply (hdvd (x.gcd y) x y).2
    rw [(ZMod.natCast_eq_zero_iff x _).2 (Nat.gcd_dvd_left x y),
      (ZMod.natCast_eq_zero_iff y _).2 (Nat.gcd_dvd_right x y), hzero]
  have hx : ¬p ∣ x := Nat.not_dvd_ordCompl hp ha.ne'
  have hcop : (p ^ k).Coprime (x.gcd y) :=
    (hp.coprime_pow_of_not_dvd (fun h => hx (h.trans (Nat.gcd_dvd_left x y)))).symm
  have hcancel : p ^ k ∣ f x y / x.gcd y ↔ p ^ k ∣ f x y := by
    rw [← hcop.dvd_mul_right (m := f x y / x.gcd y), Nat.div_mul_cancel hgcd]
  rw [hnormalized, hcancel]
  by_cases he : a.factorization p = b.factorization p
  · have hy : y = ordCompl[p] b := by simp [y, he]
    rw [and_iff_right he, hy]
    exact hdvd _ _ _
  · refine iff_of_false ?_ (fun h => he h.1)
    intro h
    have hpx : p ∣ f x y := (dvd_pow_self p hk.ne').trans h
    have hpy : p ∣ y :=
      dvd_mul_of_dvd_left (dvd_pow_self p (Nat.sub_pos_of_lt (lt_of_le_of_ne hab he)).ne') _
    have hr := (hdvd p x y).1 hpx
    rw [(ZMod.natCast_eq_zero_iff y p).2 hpy, hzero] at hr
    exact hx ((ZMod.natCast_eq_zero_iff x p).1 hr)

/-- A positive prime power divides the reduced sum exactly when the valuations agree
and the prime-free parts have opposite residues. -/
theorem pow_dvd_normSum_iff {p a b k : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) : p ^ k ∣ normSum a b ↔ a.factorization p = b.factorization p ∧
      (↑(ordCompl[p] a) : ZMod (p ^ k)) = -(↑(ordCompl[p] b) : ZMod (p ^ k)) := by
  have ordered {x y : ℕ} (hx : 0 < x) (hxy : x.factorization p ≤ y.factorization p) :
      p ^ k ∣ normSum x y ↔ x.factorization p = y.factorization p ∧
        (↑(ordCompl[p] x) : ZMod (p ^ k)) = -(↑(ordCompl[p] y) : ZMod (p ^ k)) :=
    pow_dvd_normalized_of_le hp hx hk hxy (· + ·) (fun _ z => -z) (fun _ => neg_zero)
      (fun d x y => (mul_add d x y).symm) (fun _ _ _ => dvd_add_iff_neg)
  rcases le_total (a.factorization p) (b.factorization p) with h | h
  · exact ordered ha h
  · have hcomm : normSum a b = normSum b a := by
      simp only [normSum, add_comm a b, Nat.gcd_comm a b]
    rw [hcomm, ordered hb h]
    constructor <;> rintro ⟨he, hr⟩ <;> exact ⟨he.symm, by rw [hr, neg_neg]⟩

/-- A positive prime power divides the reduced difference exactly when the valuations agree
and the prime-free parts have equal residues. This includes the diagonal `a = b`. -/
theorem pow_dvd_normDiff_iff {p a b k : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hk : 0 < k) : p ^ k ∣ normDiff a b ↔ a.factorization p = b.factorization p ∧
      (↑(ordCompl[p] a) : ZMod (p ^ k)) = (↑(ordCompl[p] b) : ZMod (p ^ k)) := by
  have ordered {x y : ℕ} (hx : 0 < x) (hxy : x.factorization p ≤ y.factorization p) :
      p ^ k ∣ normDiff x y ↔ x.factorization p = y.factorization p ∧
        (↑(ordCompl[p] x) : ZMod (p ^ k)) = (↑(ordCompl[p] y) : ZMod (p ^ k)) :=
    pow_dvd_normalized_of_le hp hx hk hxy Nat.dist (fun _ z => z) (fun _ => rfl)
      Nat.dist_mul_left (fun _ _ _ => dvd_dist_iff_eq)
  rcases le_total (a.factorization p) (b.factorization p) with h | h
  · exact ordered ha h
  · have hcomm : normDiff a b = normDiff b a := by
      simp only [normDiff, Nat.dist_comm a b, Nat.gcd_comm a b]
    rw [hcomm, ordered hb h]
    exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- Two numbers with reduced sums of high `p`-adic valuation against the same `a`
have a reduced difference whose valuation exceeds that of their reduced sum by at least `k`. -/
theorem cluster_gap {p a b c k : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hbc : b ≠ c) (hk : 0 < k)
    (hab : k + (2 : ℕ).factorization p ≤ (normSum a b).factorization p)
    (hac : k + (2 : ℕ).factorization p ≤ (normSum a c).factorization p) :
    k + (normSum b c).factorization p ≤ (normDiff b c).factorization p := by
  let t := (2 : ℕ).factorization p
  have hab' : k + t ≤ (normSum a b).factorization p := hab
  have hac' : k + t ≤ (normSum a c).factorization p := hac
  have hsum_ne {x y : ℕ} (hx : 0 < x) : normSum x y ≠ 0 :=
    (Nat.div_pos ((Nat.gcd_le_left y hx).trans (Nat.le_add_right x y))
      (Nat.gcd_pos_of_pos_left y hx)).ne'
  have from_sum {x y j : ℕ} (hx : 0 < x) (hy : 0 < y) (hj : 0 < j)
      (h : j ≤ (normSum x y).factorization p) :=
    (pow_dvd_normSum_iff hp hx hy hj).1
      ((hp.pow_dvd_iff_le_factorization (hsum_ne (y := y) hx)).2 h)
  have hlarge : 0 < k + t := by omega
  obtain ⟨habv, habr⟩ := from_sum ha hb hlarge hab'
  obtain ⟨hacv, hacr⟩ := from_sum ha hc hlarge hac'
  have hdiff_dvd : p ^ (k + t) ∣ normDiff b c :=
    (pow_dvd_normDiff_iff hp hb hc hlarge).2
      ⟨habv.symm.trans hacv, neg_injective (habr.symm.trans hacr)⟩
  have hdiff_ne : normDiff b c ≠ 0 := by
    have hgb := Nat.gcd_dvd_left b c
    have hgc := Nat.gcd_dvd_right b c
    have hg : b.gcd c ∣ b.dist c := Nat.dvd_add (Nat.dvd_sub hgb hgc) (Nat.dvd_sub hgc hgb)
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.dist_pos_of_ne hbc) hg)
      (Nat.gcd_pos_of_pos_left c hb)).ne'
  have hdiff := (hp.pow_dvd_iff_le_factorization hdiff_ne).1 hdiff_dvd
  -- A larger valuation for the reduced sum of `b` and `c` would force `p^(t+1) ∣ 2`.
  have hsum : (normSum b c).factorization p ≤ t := by
    by_contra! h
    have hsmall : 0 < t + 1 := Nat.succ_pos t
    obtain ⟨_, habr'⟩ := from_sum ha hb hsmall (by omega)
    obtain ⟨_, hacr'⟩ := from_sum ha hc hsmall (by omega)
    obtain ⟨_, hbcr'⟩ := from_sum hb hc hsmall (by omega)
    have hz : (↑(2 * ordCompl[p] a) : ZMod (p ^ (t + 1))) = 0 := by
      calc
        (↑(2 * ordCompl[p] a) : ZMod (p ^ (t + 1))) =
            (↑(ordCompl[p] a) : ZMod (p ^ (t + 1))) + ↑(ordCompl[p] a) := by
              rw [two_mul, Nat.cast_add]
        _ = -(↑(ordCompl[p] b) : ZMod (p ^ (t + 1))) - ↑(ordCompl[p] c) := by
              simpa only [sub_eq_add_neg] using congrArg₂ (· + ·) habr' hacr'
        _ = 0 := by rw [hbcr', neg_neg, sub_self]
    have hm := (ZMod.natCast_eq_zero_iff (2 * ordCompl[p] a) (p ^ (t + 1))).1 hz
    have h2 : p ^ (t + 1) ∣ 2 :=
      (hp.coprime_pow_of_not_dvd (Nat.not_dvd_ordCompl hp ha.ne')).symm.dvd_of_dvd_mul_right hm
    exact Nat.not_succ_le_self t ((hp.pow_dvd_iff_le_factorization (by decide : (2 : ℕ) ≠ 0)).1 h2)
  omega

end Erdos126
