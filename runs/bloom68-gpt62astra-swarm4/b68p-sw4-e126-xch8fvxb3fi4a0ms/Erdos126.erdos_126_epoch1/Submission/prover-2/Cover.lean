import Submission.Kernel

/-! # Counting the neighbors of a diameter endpoint -/

namespace Erdos126

/-- Positive excess in the p-adic valuation of x+y requires equal valuations. -/
lemma sameVal_of_near {p x y m : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (hm : 0 < m)
    (hne : min (x.factorization p) (y.factorization p) + m ≤ (y+x).factorization p) :
    x.factorization p = y.factorization p := by
  have hs : y + x ≠ 0 := by omega
  rcases lt_trichotomy (x.factorization p) (y.factorization p) with h|h|h
  · rw [min_eq_left h.le] at hne
    have hs' : p^(x.factorization p+1) ∣ y+x :=
      (hp.pow_dvd_iff_le_factorization hs).mpr (by omega)
    have hy' : p^(x.factorization p+1) ∣ y :=
      (hp.pow_dvd_iff_le_factorization hy).mpr (by omega)
    have hx' := (hp.pow_dvd_iff_le_factorization hx).mp ((Nat.dvd_add_right hy').mp hs')
    omega
  · exact h
  · rw [min_eq_right h.le] at hne
    have hs' : p^(y.factorization p+1) ∣ y+x :=
      (hp.pow_dvd_iff_le_factorization hs).mpr (by omega)
    have hx' : p^(y.factorization p+1) ∣ x :=
      (hp.pow_dvd_iff_le_factorization hx).mpr (by omega)
    have hy' := (hp.pow_dvd_iff_le_factorization hy).mp ((Nat.dvd_add_left hx').mp hs')
    omega

/-- Two vertices having the same high-cancellation anchor give exclusively same-residue
contributions through the given depth. The first layer at 2 is skipped. -/
lemma level_one_of_near {p x y z m k : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hk : (if p = 2 then 1 else 0) < k) (hkm : k ≤ m)
    (hxy : min (x.factorization p) (y.factorization p) + m ≤ (y+x).factorization p)
    (hxz : min (x.factorization p) (z.factorization p) + m ≤ (z+x).factorization p) :
    level p k y z = 1 := by
  have hm : 0 < m := by omega
  have he := sameVal_of_near hp hx hy hm hxy
  have hf := sameVal_of_near hp hx hz hm hxz
  have hef := he.symm.trans hf
  rw [← he, min_self] at hxy
  rw [← hf, min_self] at hxz
  let q := p^(y.factorization p + k)
  have hys : q ∣ y + x := (hp.pow_dvd_iff_le_factorization (show y+x ≠ 0 by omega)).mpr (by omega)
  have hzs : q ∣ z + x := (hp.pow_dvd_iff_le_factorization (show z+x ≠ 0 by omega)).mpr (by omega)
  have heq : y ≡ z [MOD q] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl x)
    ((Nat.modEq_zero_iff_dvd.mpr hys).trans (Nat.modEq_zero_iff_dvd.mpr hzs).symm)
  have hnd : ¬q ∣ y + z := by
    intro h
    have hdouble : q ∣ y+y := Nat.modEq_zero_iff_dvd.mp
      (((Nat.ModEq.refl y).add heq).trans (Nat.modEq_zero_iff_dvd.mpr h))
    have ht := (hp.pow_dvd_iff_le_factorization (show y+y ≠ 0 by omega)).mp hdouble
    have h2 : (2:ℕ).factorization p = if p = 2 then 1 else 0 := by
      rw [Nat.prime_two.factorization]
      by_cases he2 : p=2 <;> simp [he2]
    rw [← two_mul, Nat.factorization_mul (by decide) hy, Finsupp.add_apply, h2] at ht
    omega
  rw [level, if_pos hef, if_pos heq, if_neg hnd, sub_zero]

set_option maxHeartbeats 800000 in
/-- Cover a set of far points by one deep negative neighborhood per prime, then invoke
positive-semidefinite occupancy of each neighborhood. -/
theorem far_card_of_prime_witness (F S : Finset ℕ) (L : ℕ → ℕ) (D x : ℕ)
    (hD : 1 < D) (hx : x ≠ 0) (hpos : ∀ y ∈ F, y ≠ 0)
    (hpr : ∀ p ∈ S, p.Prime)
    (hdiag : ∀ p ∈ S, (L p : ℝ) * Real.log p ≤ Real.log D)
    (hoff : ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
      ∑ p ∈ S, kernel p (L p) a b * Real.log p ≤ 0)
    (hw : ∀ y ∈ F, ∃ q ∈ S, ∃ m : ℕ, m ≤ L q ∧
       min (x.factorization q) (y.factorization q) + m ≤ (y+x).factorization q ∧
       (if q = 2 then 1 else 0) < m ∧
       Real.log D ≤ (4 * (S.card : ℝ)) * (((m : ℝ) - (if q = 2 then 1 else 0)) * Real.log q)) :
    F.card ≤ 4 * S.card^3 := by
  classical
  let δ := fun q : ℕ => (if q = 2 then 1 else 0 : ℕ)
  let good := fun q m : ℕ => Real.log D ≤ (4 * (S.card : ℝ)) *
    (((m : ℝ) - (δ q : ℝ)) * Real.log q)
  let near := fun q m y : ℕ => min (x.factorization q) (y.factorization q) + m ≤
    (y+x).factorization q
  let B := fun q : ℕ => F.filter (fun y => ∃ m, m ≤ L q ∧ near q m y ∧ good q m)
  have hsub : F ⊆ S.biUnion B := by
    intro y hy
    obtain ⟨q, hq, m, hm, hn, _, hg⟩ := hw y hy
    have hg' : good q m := by
      dsimp [good,δ]
      by_cases h : q=2 <;> simpa only [h, if_true, if_false, Nat.cast_one, Nat.cast_zero] using hg
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hy, m, hm, hn, hg'⟩⟩
  have hb : ∀ q ∈ S, (B q).card ≤ 4*S.card^2 := by
    intro q hq
    by_cases hne : (B q).Nonempty
    · have ex : ∃ m, m ≤ L q ∧ good q m := by
        obtain ⟨y,hy⟩ := hne
        obtain ⟨m,hm,_,hgood⟩ := (Finset.mem_filter.mp hy).2
        exact ⟨m,hm,hgood⟩
      let m := Nat.find ex
      obtain ⟨hm,hg⟩ : m ≤ L q ∧ good q m := Nat.find_spec ex
      let t := ((m : ℝ) - (δ q : ℝ)) * Real.log q
      have hge : Real.log D ≤ (4 * (S.card : ℝ)) * t := hg
      have hlog : 0 < Real.log D := Real.log_pos (by exact_mod_cast hD)
      have ht : 0 < t := by
        by_contra! h
        have H := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * (S.card : ℝ) by positivity) h
        linarith
      have hqlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (hpr q hq).one_lt)
      have hδ : δ q ≤ m := by
        have hp : 0 < (m : ℝ) - (δ q : ℝ) := (mul_pos_iff_of_pos_right hqlog).mp ht
        exact_mod_cast (sub_pos.mp hp).le
      have hnear : ∀ y ∈ B q, near q m y := by
        intro y hy
        obtain ⟨j,hj,hn,hj'⟩ := (Finset.mem_filter.mp hy).2
        have hmin : m ≤ j := Nat.find_min' ex ⟨hj,hj'⟩
        exact (Nat.add_le_add_left hmin _).trans hn
      have eqs : ∀ k : ℕ, δ q < k → k ≤ m → ∀ a ∈ B q, ∀ b ∈ B q,
          level q k a b = 1 := by
        intro k hk hkm a ha b hb
        exact level_one_of_near (hpr _ hq) hx (hpos _ (Finset.mem_filter.mp ha).1)
          (hpos _ (Finset.mem_filter.mp hb).1) hk hkm (hnear _ ha) (hnear _ hb)
      have H := card_mul_le_of_levels (B q) S L D q m (δ q) hq hδ hm hdiag
        (fun a ha b hb hab => hoff _ (Finset.mem_filter.mp ha).1 _ (Finset.mem_filter.mp hb).1 hab) eqs
      have r : ((B q).card : ℝ) ≤ 4*(S.card : ℝ)^2 := by
        apply le_of_mul_le_mul_right (a := t) _ ht
        calc
          ((B q).card : ℝ) * t ≤ (S.card : ℝ) * Real.log D := H
          _ ≤ (S.card : ℝ) * ((4*(S.card : ℝ))*t) := mul_le_mul_of_nonneg_left hge (by positivity)
          _ = 4*(S.card : ℝ)^2*t := by ring
      exact_mod_cast r
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  calc
    F.card ≤ (S.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ S, (B q).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, 4*S.card^2 := Finset.sum_le_sum hb
    _ = 4*S.card^3 := by simp; ring

end Erdos126
