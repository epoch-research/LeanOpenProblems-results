import Submission.PtBase

/-! # Complete periods for pairs of marked weights with the extra sieve -/

open Finset Real
noncomputable section
namespace Erdos5.Av

variable {k l w X h p : ℕ} {W : ℕ → ℕ} {x : Chart k}

private def residueAvg (p : ℕ) (f : ℕ → ℝ) : ℝ := |∑ i ∈ range p, f i| / p

private lemma residueAvg_nonneg (p : ℕ) (f : ℕ → ℝ) : 0 ≤ residueAvg p f :=
  div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

private def siftAt (p n : ℕ) : ℝ := if p ∣ n then 0 else 1

private def siftPair (p h n : ℕ) : ℝ := siftAt p n * siftAt p (n+h)

private lemma siftAt_prod (w n : ℕ) : (∏ p ∈ Sift.small w, siftAt p n) =
    if (primorial w).Coprime n then 1 else 0 := by
  change _ = if (∏ p ∈ Sift.small w, p).Coprime n then 1 else 0
  simp only [Nat.coprime_prod_left_iff]
  split_ifs with hc
  · exact prod_eq_one fun p hs => if_neg ((Sift.mem_small.mp hs).1.coprime_iff_not_dvd.mp (hc p hs))
  · push Not at hc
    obtain ⟨p, hs, hn⟩ := hc
    have hd := not_not.mp (mt (Sift.mem_small.mp hs).1.coprime_iff_not_dvd.mpr hn)
    exact prod_eq_zero hs (if_pos hd)

private lemma siftAt_sum (hp : p.Prime) (f : ℕ → ℝ) :
    ∑ i ∈ range p, siftAt p i * f i = (∑ i ∈ range p, f i) - f 0 := by
  have hm : 0 ∈ range p := mem_range.mpr hp.pos
  rw [← sum_erase_eq_sub hm, ← add_sum_erase _ _ hm,
    show siftAt p 0 = 0 from if_pos (dvd_zero p), zero_mul, zero_add]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hne, hr⟩ := mem_erase.mp hi
  have hn : ¬p ∣ i := fun hd => hne (Nat.eq_zero_of_dvd_of_lt hd (mem_range.mp hr))
  rw [siftAt, if_neg hn, one_mul]

private lemma sieve_factor_pos (hp : p.Prime) : 0 < 1 - 1/(p:ℝ) :=
  sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hp.pos)).mpr (Nat.one_lt_cast.mpr hp.one_lt))

/-- The two excluded residues coincide precisely at a prime dividing the shift. -/
private lemma siftPair_avg (hp : p.Prime) (hh : 0 < h) :
    residueAvg p (siftPair p h) ≤ (1 - 1/(p:ℝ))^2 *
      (if p ∈ h.primeFactors then (1 - 1/(p:ℝ))⁻¹ else 1) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hs : (∑ i ∈ range p, siftAt p i) = (p:ℝ) - 1 := by
    simpa using siftAt_sum hp (fun _ => 1)
  have ht : (∑ i ∈ range p, siftAt p (i+h)) = (p:ℝ) - 1 := by
    simpa only [one_mul, Nat.add_comm h] using
      (Sift.affine_sum hp.pos (Nat.coprime_one_right p) h (siftAt p)
        (fun u v e => by simp only [siftAt, e.dvd_iff (dvd_refl p)])).trans hs
  have hn : 0 ≤ ∑ i ∈ range p, siftPair p h i := by
    refine sum_nonneg fun i _ => ?_
    unfold siftPair siftAt
    split_ifs <;> simp
  have hm : p ∈ h.primeFactors ↔ p ∣ h := by simp [Nat.mem_primeFactors, hp, hh.ne']
  rw [residueAvg, abs_of_nonneg hn, div_le_iff₀' hp']
  unfold siftPair
  rw [siftAt_sum hp (fun i => siftAt p (i+h)), ht, zero_add, siftAt]
  simp only [hm]
  by_cases hd : p ∣ h
  · rw [if_pos hd, if_pos hd, sub_zero, sq, mul_assoc (1 - _),
      mul_inv_cancel₀ (sieve_factor_pos hp).ne', mul_one, mul_sub, mul_one,
      mul_div_cancel₀ _ hp'.ne']
  · rw [if_neg hd, if_neg hd, mul_one]
    calc
      _ = (p:ℝ) * (1 - 2*(1/(p:ℝ))) := by
        rw [mul_sub, mul_one, mul_left_comm (p:ℝ), mul_div_cancel₀ _ hp'.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1/(p:ℝ))]) hp'.le

private lemma siftPair_prod (w : ℕ) (hh : 0 < h) :
    (∏ p ∈ Sift.small w, residueAvg p (siftPair p h)) ≤ (Sift.den w)^2 * sing h := by
  refine (prod_le_prod (fun p _ => residueAvg_nonneg _ _)
    (fun p hs => siftPair_avg (Sift.mem_small.mp hs).1 hh)).trans ?_
  rw [prod_mul_distrib, prod_pow, prod_ite_mem, Sift.den, sing]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine prod_le_prod_of_subset_of_one_le inter_subset_right ?_ ?_
  · intro p hp
    exact (inv_pos.mpr (sieve_factor_pos (Sift.mem_small.mp (mem_inter.mp hp).1).1)).le
  · intro p hp _
    exact (one_le_inv₀ (sieve_factor_pos (Nat.prime_of_mem_primeFactors hp))).mpr
      (sub_le_self _ (by positivity))

private lemma cell_per (x : Chart k) (z t h : ℕ) (r s : Levels k l) (p : ℕ)
    (a b : Label k) (d e : Bool) (u v : ℕ) (huv : u ≡ v [MOD p]) :
    cell x z t h r s p a b d e u = cell x z t h r s p a b d e v := by
  simp only [cell, place, ratio, (ZMod.natCast_eq_natCast_iff _ _ _).mpr huv,
    probe, (huv.add_right h).dvd_iff (dvd_refl p)]

private lemma abs_cell (hp : p.Prime) (hx : Marks p k W (x p))
    (z t h : ℕ) (r s : Levels k l) (a b : Label k) (d e : Bool) (n : ℕ) :
    |cell x z t h r s p a b d e n| ≤ 1 := by
  have hq : 0 < (p:ℝ)-1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht (c : Bool) : |if c then probe p h n else 1| ≤ 1 := by
    unfold probe
    split_ifs <;> simp
    rw [abs_of_pos hq, inv_le_one₀ hq]
    linarith
  rw [cell, abs_mul, abs_mul, abs_mul]
  exact mul_le_one₀ (mul_le_one₀ (abs_place hx z t r a n) (abs_nonneg _) (abs_place hx z t s b n))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_le_one₀ (ht d) (abs_nonneg _) (ht e))

private lemma md_union_le {A B : Finset ℕ} (ha : Primes A) : md (A ∪ B) ≤ md A * md B := by
  have hi : Primes (A ∩ B) := fun p hp => ha p (mem_inter.mp hp).1
  refine (Nat.le_mul_of_pos_right _ hi.pos).trans_eq ?_
  exact prod_union_inter

/-- Only after taking the complete-period sum do we replace each local sum by
its absolute value. This allows signed tests that need not have positive mean. -/
private lemma residue_crt {U : Finset ℕ} (hu : Primes U) (f : ℕ → ℕ → ℝ)
    (hper : ∀ p ∈ U, ∀ u v : ℕ, u ≡ v [MOD p] → f p u = f p v)
    (hb : ∀ p ∈ U, ∀ n, |f p n| ≤ 1) (X : ℕ) :
    (∑ n ∈ Icc 1 X, ∏ p ∈ U, f p n) ≤ X * (∏ p ∈ U, residueAvg p (f p)) + md U := by
  refine period_bound hu.pos _ ?_ ?_ ?_ ?_ X
  · intro u v huv
    exact prod_congr rfl fun p hp => hper p hp u v (huv.of_dvd (dvd_prod_of_mem _ hp))
  · intro n
    refine (le_abs_self _).trans ?_
    rw [abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => hb p hp n)
  · exact prod_nonneg fun p _ => residueAvg_nonneg _ _
  · rw [md, Sift.crt_sum hu f hper]
    refine (le_abs_self _).trans_eq ?_
    rw [abs_prod, Nat.cast_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp => (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hu p hp).ne_zero)).symm

/-- Add both coprimality tests on the small primes to the CRT product. -/
private lemma watch_prod {U : Finset ℕ} (hp : ∀ p ∈ U, p.Prime ∧ w < p)
    (hh : 0 < h) (f : ℕ → ℕ → ℝ)
    (hper : ∀ p ∈ U, ∀ u v : ℕ, u ≡ v [MOD p] → f p u = f p v)
    (hb : ∀ p ∈ U, ∀ n, |f p n| ≤ 1) :
    watch w X h (fun n => ∏ p ∈ U, f p n) ≤
      X * (Sift.den w)^2 * sing h * (∏ p ∈ U, residueAvg p (f p)) + (primorial w:ℝ) * md U := by
  have hd : Disjoint (Sift.small w) U := disjoint_left.mpr fun p hs hu =>
    (hp p hu).2.not_ge (Sift.mem_small.mp hs).2
  have hF : Primes (Sift.small w ∪ U) := by
    intro p hv
    rcases mem_union.mp hv with hs | hu
    · exact (Sift.mem_small.mp hs).1
    · exact (hp p hu).1
  let g (p : ℕ) := if p ∈ Sift.small w then siftPair p h else f p
  have hgs (p) (hs : p ∈ Sift.small w) : g p = siftPair p h := if_pos hs
  have hgu (p) (hu : p ∈ U) : g p = f p := if_neg (disjoint_left.mp hd.symm hu)
  have per (p) (hv : p ∈ Sift.small w ∪ U) (u v : ℕ) (e : u ≡ v [MOD p]) : g p u = g p v := by
    rcases mem_union.mp hv with hs | hu
    · simp only [hgs p hs, siftPair, siftAt, e.dvd_iff (dvd_refl p), (e.add_right h).dvd_iff (dvd_refl p)]
    · rw [hgu p hu]; exact hper p hu u v e
  have bound (p) (hv : p ∈ Sift.small w ∪ U) (n) : |g p n| ≤ 1 := by
    rcases mem_union.mp hv with hs | hu
    · rw [hgs p hs]
      unfold siftPair siftAt
      split_ifs <;> simp
    · rw [hgu p hu]; exact hb p hu n
  have he : watch w X h (fun n => ∏ p ∈ U, f p n) =
      ∑ n ∈ Icc 1 X, ∏ p ∈ Sift.small w ∪ U, g p n := by
    rw [watch, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    have hs : (∏ p ∈ Sift.small w, g p n) = ∏ p ∈ Sift.small w, siftPair p h n :=
      prod_congr rfl fun p hs => congrFun (hgs p hs) n
    have hu : (∏ p ∈ U, g p n) = ∏ p ∈ U, f p n :=
      prod_congr rfl fun p hu => congrFun (hgu p hu) n
    rw [prod_union hd, hs, hu]
    simp only [siftPair, prod_mul_distrib, siftAt_prod, ite_and, ite_mul, one_mul, zero_mul]
  have hm : (∏ p ∈ Sift.small w ∪ U, residueAvg p (g p)) =
      (∏ p ∈ Sift.small w, residueAvg p (siftPair p h)) * ∏ p ∈ U, residueAvg p (f p) := by
    rw [prod_union hd]
    exact congrArg₂ (· * ·) (prod_congr rfl fun p hs => congrArg (residueAvg p) (hgs p hs))
      (prod_congr rfl fun p hu => congrArg (residueAvg p) (hgu p hu))
  have hmd : md (Sift.small w ∪ U) = primorial w * md U := prod_union hd
  rw [he]
  refine (residue_crt hF g per bound X).trans ?_
  rw [hm, hmd, Nat.cast_mul, mul_assoc (X:ℝ) _ (sing h), mul_assoc (X:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (siftPair_prod w hh)
    (prod_nonneg fun p _ => residueAvg_nonneg _ _)) (Nat.cast_nonneg X)) le_rfl

theorem cell_crt {k l w X R z t h : ℕ} {W : ℕ → ℕ} {P F : Finset ℕ} {x : Chart k}
    (hp : ∀ p ∈ P, p.Prime ∧ w < p) (hf : F ⊆ P) (hx : ∀ p ∈ P, Marks p k W (x p))
    (hh : 0 < h) (r s : Levels k l) {a b : Pick k} (ha : a ∈ cut P k R) (hb : b ∈ cut P k R)
    {D E : Finset ℕ} (hd : D ∈ trial F R) (he : E ∈ trial F R) :
    watch w X h (fun n => ∏ p ∈ P, cell x z t h r s p (a p) (b p) (decide (p ∈ D)) (decide (p ∈ E)) n) ≤
      X * (Sift.den w)^2 * sing h * (∏ p ∈ P, cellAvg x z t h r s p (a p) (b p) (decide (p ∈ D)) (decide (p ∈ E))) +
        (primorial w:ℝ) * (R:ℝ)^4 := by
  let U := both P a b ∪ (D ∪ E)
  have hD := (mem_powerset.mp (mem_filter.mp hd).1).trans hf
  have hE := (mem_powerset.mp (mem_filter.mp he).1).trans hf
  have hu : U ⊆ P := union_subset (sub_both P a b) (union_subset hD hE)
  have hP : Primes P := fun p h => (hp p h).1
  have hmd : md U ≤ R^4 := calc
    _ ≤ md (both P a b) * md (D ∪ E) := md_union_le fun p hp => hP p (sub_both P a b hp)
    _ ≤ R^2 * (R*R) := Nat.mul_le_mul (md_both hP ha hb)
      ((md_union_le (fun p hp => hP p (hD hp))).trans
        (Nat.mul_le_mul (mem_filter.mp hd).2 (mem_filter.mp he).2))
    _ = _ := by ring
  let f (p : ℕ) := cell x z t h r s p (a p) (b p) (decide (p ∈ D)) (decide (p ∈ E))
  have off (p) (hP : p ∈ P) (hn : p ∉ U) (n) : f p n = 1 := by
    simp only [U, mem_union, mem_both, hP, true_and, not_or, not_not] at hn
    simp [f, cell, hn.1.1, hn.1.2, hn.2.1, hn.2.2, place, atMark]
  have hf' (n) : (∏ p ∈ P, f p n) = ∏ p ∈ U, f p n :=
    (prod_subset hu fun p hp hn => off p hp hn n).symm
  have hm : (∏ p ∈ U, residueAvg p (f p)) = ∏ p ∈ P, residueAvg p (f p) := by
    refine prod_subset hu fun p hp hn => ?_
    simp [residueAvg, off p hp hn, (hP p hp).ne_zero]
  have H := watch_prod (X := X) (fun p h => hp p (hu h)) hh f
    (fun p _ => cell_per x z t h r s p _ _ _ _)
    (fun p h' => abs_cell (hP p (hu h')) (hx p (hu h')) z t h r s _ _ _ _)
  rw [hm] at H
  change watch w X h (fun n => ∏ p ∈ P, f p n) ≤ _
  simp_rw [hf']
  refine H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  exact_mod_cast hmd

end Erdos5.Av
