import Submission.SelDef
import Submission.ColRef

/-!
# Counting and factoring sifted columns

Using the residue in `(-d,0]` makes the positive terms of the progression exactly
`d*j + rem a d` for positive `j`, even when the excluded residue `a` is negative.
The plain progression count is a special case of the same change of variables.
-/

set_option autoImplicit false

namespace E970
open Real Finset Filter
noncomputable section

private lemma rem_eq_neg_mod (a : ℤ) (d : ℕ) : rem a d = -((-a) % (d:ℤ)) := by
  rw [rem, shift, Int.emod_def]
  ring

lemma rem_le (a : ℤ) (d : ℕ) (hd : 0 < d) : rem a d ≤ 0 := by
  rw [rem_eq_neg_mod, neg_nonpos]
  exact Int.emod_nonneg _ (Int.natCast_pos.mpr hd).ne'

lemma neg_lt_rem (a : ℤ) (d : ℕ) (hd : 0 < d) : -(d:ℤ) < rem a d := by
  rw [rem_eq_neg_mod, neg_lt_neg_iff]
  exact Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hd)

lemma col_factor (x : ℝ) (a : ℤ) (d e z : ℕ) (hd : 0 < d)
    (hrough : ∀ p ∈ Nat.primesBelow z, ¬ p ∣ d) :
    col x a (d*e) z = col ((x - rem a d)/d) (shift a d) e z := by
  let f (j : ℕ) := ((d:ℤ)*j + rem a d).toNat
  have hdZ : (0:ℤ) < d := Int.natCast_pos.mpr hd
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  -- The lower residue bound guarantees that `toNat` loses nothing for j ≥ 1.
  have hpos (j : ℕ) (hj : 0 < j) : 0 < (d:ℤ)*j + rem a d := by
    have hjZ : (1:ℤ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj.ne'
    have hmul := le_mul_of_one_le_right hdZ.le hjZ
    linarith [neg_lt_rem a d hd]
  have hf (j : ℕ) (hj : 0 < j) : (f j:ℤ) = (d:ℤ)*j + rem a d :=
    Int.toNat_of_nonneg (hpos j hj).le
  have hmap (j : ℕ) (hj : 0 < j) :
      f j ∈ (seg x).filter (fun n : ℕ ↦ ((d*e : ℕ):ℤ) ∣ (n:ℤ) - a ∧ clean a z n) ↔
      j ∈ (seg ((x - rem a d)/d)).filter
        (fun n : ℕ ↦ (e:ℤ) ∣ (n:ℤ) - shift a d ∧ clean (shift a d) z n) := by
    have hfp : 0 < f j := Int.pos_iff_toNat_pos.mp (hpos j hj)
    have hbound : (f j:ℝ) = (d:ℝ)*j + rem a d := by
      rw [← Int.cast_natCast, hf j hj, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Int.cast_natCast]
    -- Cancel the same factor on both sides of the divisibility condition;
    -- no coprimality between d and e is needed.
    have he : (f j:ℤ) - a = (d:ℤ) * ((j:ℤ) - shift a d) := by
      rw [hf j hj, rem]
      ring
    simp only [mem_filter, mem_seg, hj, hfp, true_and, hbound, le_div_iff₀' hdR,
      le_sub_iff_add_le, ColAux.clean_cancel hrough he, he, Nat.cast_mul,
      Int.mul_dvd_mul_iff_left hdZ.ne']
  symm
  unfold col
  apply congrArg Nat.cast
  refine card_bij (fun j _ ↦ f j) ?_ ?_ ?_
  · intro j hj
    exact (hmap j (mem_seg.mp (mem_filter.mp hj).1).1).mpr hj
  · intro j hj k hk heq
    have he : (f j:ℤ) = f k := Int.ofNat_inj.mpr heq
    rw [hf j (mem_seg.mp (mem_filter.mp hj).1).1,
      hf k (mem_seg.mp (mem_filter.mp hk).1).1] at he
    exact Int.ofNat_inj.mp (mul_left_cancel₀ hdZ.ne' (add_right_cancel he))
  · intro n hn
    have hnZ : (0:ℤ) < n := Int.natCast_pos.mpr (mem_seg.mp (mem_filter.mp hn).1).1
    have hdvd : (d:ℤ) ∣ (n:ℤ) - a :=
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right d e)).trans (mem_filter.mp hn).2.1
    -- If n − a = d*k, the only possible preimage is k + shift a d.
    obtain ⟨k, hk⟩ := hdvd
    let m := k + shift a d
    have he : (n:ℤ) = d*m + rem a d := by
      dsimp [m, rem]
      linarith
    have hm : 0 < m := by
      by_contra! h
      have hdm := mul_nonpos_of_nonneg_of_nonpos hdZ.le h
      linarith [rem_le a d hd]
    have hm' := Int.pos_iff_toNat_pos.mp hm
    have hfn : f m.toNat = n := by
      apply Int.ofNat_inj.mp
      rw [hf _ hm', Int.toNat_of_nonneg hm.le, ← he]
    refine ⟨m.toNat, (hmap _ hm').mp ?_, hfn⟩
    rwa [hfn]

private lemma col_zero (x : ℝ) (a : ℤ) (d : ℕ) : col x a d 0 = countMod x a d := by
  simp [col, countMod, clean]

lemma count_mod_bound {x : ℝ} (hx : 0 ≤ x) (a : ℤ) (d : ℕ) (hd : 0 < d) :
    |countMod x a d - x/d| ≤ 1 := by
  let y := (x - rem a d)/d
  have he : countMod x a d = (⌊y⌋₊:ℝ) := by
    have he' := col_factor x a d 1 0 hd (by simp)
    rw [mul_one, col_zero, col_zero] at he'
    simpa [countMod, ColAux.card_seg, y] using he'
  -- The shifted endpoint lies in [x/d, x/d + 1), then we round down.
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hr : (rem a d:ℝ) ≤ 0 := by exact_mod_cast rem_le a d hd
  have hr' : -(d:ℝ) < rem a d := by exact_mod_cast neg_lt_rem a d hd
  have hxy : x/d ≤ y := div_le_div_of_nonneg_right (by linarith) hdR.le
  have hyx : y < x/d + 1 := by
    have hlt : (-1:ℝ) < (rem a d:ℝ)/d := (lt_div_iff₀ hdR).mpr (by simpa using hr')
    dsimp [y]
    rw [sub_div]
    linarith
  have hy := (div_nonneg hx hdR.le).trans hxy
  rw [he, abs_le]
  constructor
  · linarith [Nat.lt_floor_add_one y]
  · linarith [Nat.floor_le hy]

lemma col_mono {x y : ℝ} (hxy : x ≤ y) (a : ℤ) (d z : ℕ) : col x a d z ≤ col y a d z := by
  unfold col
  refine Nat.cast_le.mpr (card_le_card (filter_subset_filter _ ?_))
  intro n hn
  obtain ⟨hn0, hnx⟩ := mem_seg.mp hn
  exact mem_seg.mpr ⟨hn0, hnx.trans hxy⟩

lemma col_anti (x : ℝ) (a : ℤ) (d : ℕ) {z w : ℕ} (hzw : z ≤ w) :
    col x a d w ≤ col x a d z := by
  unfold col
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  obtain ⟨hs, hdiv, hc⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hs, hdiv, fun p hp ↦ hc p (Nat.primesBelow_mono hzw hp)⟩

lemma col_nonneg (x : ℝ) (a : ℤ) (d z : ℕ) : 0 ≤ col x a d z := Nat.cast_nonneg _

lemma col_bound {x : ℝ} (hx : 0 ≤ x) (a : ℤ) (d z : ℕ) (hd : 0 < d) :
    col x a d z ≤ x/d + 1 := by
  refine (col_anti x a d (Nat.zero_le z)).trans ?_
  rw [col_zero]
  linarith [(abs_le.mp (count_mod_bound hx a d hd)).2]

lemma buchstab (x : ℝ) (a : ℤ) (d z : ℕ)
    (hrough : ∀ p ∈ Nat.primesBelow z, ¬ p ∣ d) :
    col x a d z + ∑ p ∈ Nat.primesBelow z, col x a (d*p) p = countMod x a d := by
  let s := (seg x).filter (fun n : ℕ ↦ (d:ℤ) ∣ (n:ℤ) - a)
  have htop : col x a d z = ∑ _ ∈ s.filter (clean a z), (1:ℝ) := by
    simp [col, s, filter_filter]
  have hchild (p : ℕ) (hp : p ∈ Nat.primesBelow z) :
      col x a (d*p) p =
        ∑ _ ∈ (s.filter (clean a p)).filter (fun n : ℕ ↦ (p:ℤ) ∣ (n:ℤ) - a), (1:ℝ) := by
    -- Here roughness ensures the two divisibility tests combine to modulus d*p.
    have hcop : d.Coprime p :=
      ((Nat.prime_of_mem_primesBelow hp).coprime_iff_not_dvd.mpr (hrough p hp)).symm
    have hdvd (t : ℤ) : ((d*p : ℕ):ℤ) ∣ t ↔ (d:ℤ) ∣ t ∧ (p:ℤ) ∣ t := by
      simp only [Int.natCast_dvd]
      exact ⟨fun h ↦ ⟨(dvd_mul_right d p).trans h, (dvd_mul_left p d).trans h⟩,
        fun h ↦ hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [col, sum_const, nsmul_eq_mul, mul_one]
    apply congrArg (fun t : Finset ℕ ↦ (t.card:ℝ))
    ext n
    simp only [s, mem_filter, hdvd]
    tauto
  rw [htop, sum_congr rfl hchild, ColAux.sift_sum]
  simp [s, countMod]

end
end E970
