import Mathlib

/-!
# A cubic bound for prime support of pairwise sums

If `s` primes occur in sums of distinct elements of `A`, then
`A.card ≤ 3 + 2*s*(8*s^2+1)` (`polynomial_bound`).

* `level_bound`, `prime_budget`, `class_bound`: compare the counts of pairs
  whose sum or difference vanishes modulo each prime power.
* `red a b = (a+b)/gcd(a,b)` is submultiplicative along paths (`red_tri`).
  `exc a b = (a+b)/gcd(2*a,a+b)` selects the positive valuation excesses
  of `a+b` over `2*a` (`exc_fact`).
* `prime_height`: in a primitive set, each prime power in a sum is at most
  the square of the maximum of `red` on pairs. `batch_bound` uses this scale
  to bound a single congruence class. `far_hit` supplies the classes covering
  everything apart from two anchors. `primitive_bound` then counts them.
* `polynomial_bound` removes zero and divides by the common gcd.
-/

namespace Erdos126.PairSum
open Finset

private theorem dvd_dist {h a b : ℕ} : h ∣ Nat.dist a b ↔ a ≡ b [MOD h] := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab, Nat.modEq_iff_dvd' hab]
  · rw [Nat.dist_eq_sub_of_le_right hba, Nat.ModEq.comm, Nat.modEq_iff_dvd' hba]

/-- At one modulus, the excess count for sums over differences is at most the diagonal. -/
private theorem level_bound (B : Finset ℕ) {h : ℕ} (hp : 0 < h) :
    (B.offDiag.filter fun z => h ∣ z.1 + z.2).card ≤
      (B.offDiag.filter fun z => h ∣ Nat.dist z.1 z.2).card + B.card := by
  classical
  let _ : NeZero h := ⟨hp.ne'⟩
  let c (r : ZMod h) := (B.filter fun (x : ℕ) => (x : ZMod h) = r).card
  have formula (f : ZMod h → ZMod h) :
      ((B ×ˢ B).filter fun z => (z.2 : ZMod h) = f z.1).card = ∑ r, c r * c (f r) := by
    rw [Finset.card_filter, Finset.sum_product]
    change (∑ x ∈ B, ∑ y ∈ B, if (y : ZMod h) = f x then 1 else 0) = _
    simp_rw [← Finset.card_filter]
    change B.sum (fun (x : ℕ) => c (f x)) = _
    rw [← Finset.sum_fiberwise B (fun x : ℕ => (x : ZMod h)) (fun x => c (f x))]
    apply Finset.sum_congr rfl; intro r _
    trans ∑ _x ∈ (B.filter fun (x : ℕ) => (x : ZMod h) = r), c (f r)
    · apply Finset.sum_congr rfl; intro x hx; rw [(Finset.mem_filter.1 hx).2]
    · simp [c]
  have squares : (∑ r, c r * c (-r)) ≤ ∑ r, c r * c r := by
    have eq : (∑ r, c (-r) * c (-r)) = ∑ r, c r * c r :=
      Fintype.sum_equiv (Equiv.neg (ZMod h)) _ _ (by simp)
    have H := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod h)))
      (g := fun r => c r * c r + c (-r) * c (-r))
      (f := fun r => 2 * (c r * c (-r))) fun r _ => by nlinarith [sq_nonneg ((c r : ℤ) - c (-r))]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, eq] at H
    omega
  have hneg (z : ℕ × ℕ) : h ∣ z.1+z.2 ↔ (z.2 : ZMod h) = - (z.1 : ZMod h) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]; exact add_eq_zero_iff_neg_eq.trans eq_comm
  have hdist (z : ℕ × ℕ) : h ∣ Nat.dist z.1 z.2 ↔ (z.2 : ZMod h) = (z.1 : ZMod h) := by
    rw [dvd_dist, eq_comm, ZMod.natCast_eq_natCast_iff]
  have hall : ((B ×ˢ B).filter fun z => h ∣ z.1+z.2).card ≤
      ((B ×ˢ B).filter fun z => h ∣ Nat.dist z.1 z.2).card := by
    simp only [hneg, hdist]
    exact (formula (fun r => -r)).le.trans (squares.trans (formula id).ge)
  have hsub : (B.offDiag.filter fun z => h ∣ z.1+z.2) ⊆
      (B ×ˢ B).filter fun z => h ∣ z.1+z.2 := by
    intro z hz; obtain ⟨hx, hy⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1,h2,_⟩ := Finset.mem_offDiag.1 hx
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1,h2⟩,hy⟩
  apply (Finset.card_le_card hsub).trans (hall.trans ?_)
  rw [← Finset.diag_union_offDiag, Finset.filter_union]
  grw [Finset.card_union_le, Finset.card_filter_le, Finset.diag_card, add_comm]

private theorem levels (q n K : ℕ) (hq : Nat.Prime q) (hn : n ≠ 0) :
    (∑ j ∈ range K, if q^(j+1) ∣ n then 1 else 0) = min K (n.factorization q) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]; simp only [hq.pow_dvd_iff_le_factorization hn]
    split <;> omega

/-- Sum-minus-difference valuation budget for one prime on all ordered unequal pairs. -/
private theorem prime_budget (B : Finset ℕ) {q K : ℕ} (hq : Nat.Prime q)
    (hK : ∀ z ∈ B.offDiag, (z.1+z.2).factorization q ≤ K) :
    (∑ z ∈ B.offDiag, (z.1+z.2).factorization q) ≤
      (∑ z ∈ B.offDiag, (Nat.dist z.1 z.2).factorization q) + B.card*K := by
  classical
  calc
    _ = ∑ z ∈ B.offDiag, ∑ j ∈ range K, if q^(j+1) ∣ z.1+z.2 then 1 else 0 := by
      apply sum_congr rfl; intro z hz
      have hne := (mem_offDiag.1 hz).2.2
      rw [levels q _ _ hq (by omega), min_eq_right (hK _ hz)]
    _ = ∑ j ∈ range K, (B.offDiag.filter fun z => q^(j+1) ∣ z.1+z.2).card := by
      rw [sum_comm]; simp only [card_filter]
    _ ≤ ∑ j ∈ range K, ((B.offDiag.filter fun z => q^(j+1) ∣ Nat.dist z.1 z.2).card + B.card) :=
      sum_le_sum fun j _ => level_bound B (pow_pos hq.pos _)
    _ = (∑ z ∈ B.offDiag, ∑ j ∈ range K, if q^(j+1) ∣ Nat.dist z.1 z.2 then 1 else 0) + B.card*K := by
      simp only [card_filter, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]; rw [sum_comm]; congr 1; exact Nat.mul_comm _ _
    _ ≤ _ := by
      gcongr with z hz
      rw [levels q _ _ hq (Nat.dist_pos_of_ne (mem_offDiag.1 hz).2.2).ne']; exact min_le_right _ _

private noncomputable def vLog (q n : ℕ) : ℝ := (n.factorization q : ℝ) * Real.log q

private theorem sum_vLog (S : Finset ℕ) {n : ℕ} (hn : n.primeFactors ⊆ S) :
    ∑ q ∈ S, vLog q n = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm; apply Finset.sum_subset hn
  intro q _ hqn
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hqn
  simp [hqn]

private theorem sum_vLog_le (S : Finset ℕ) (n : ℕ) : ∑ q ∈ S, vLog q n ≤ Real.log n := by
  classical
  rw [← sum_vLog (S ∪ n.primeFactors) (Finset.subset_union_right)]
  apply sum_le_sum_of_subset_of_nonneg subset_union_left
  intro p _ _
  by_cases hp : p = 0
  · simp [vLog, hp]
  · exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp))

private noncomputable def budget (B : Finset ℕ) (q : ℕ) : ℝ :=
    ∑ z ∈ B.offDiag, (vLog q (z.1+z.2) - vLog q (Nat.dist z.1 z.2))

private theorem total_budget (B S : Finset ℕ)
    (hS : ∀ z ∈ B.offDiag, (z.1+z.2).primeFactors ⊆ S) : 0 ≤ ∑ q ∈ S, budget B q := by
  classical
  unfold budget; rw [sum_comm]; apply sum_nonneg; intro z hz
  rw [sum_sub_distrib, sum_vLog _ (hS _ hz)]
  have h0 := Nat.dist_pos_of_ne (mem_offDiag.1 hz).2.2
  have hd : Nat.dist z.1 z.2 ≤ z.1+z.2 := by unfold Nat.dist; omega
  linarith [sum_vLog_le S (Nat.dist z.1 z.2), Real.log_le_log (by exact_mod_cast h0)
    (by exact_mod_cast hd : (Nat.dist z.1 z.2 : ℝ) ≤ (↑(z.1+z.2) : ℝ))]

private theorem budget_le (B : Finset ℕ) {q : ℕ} (hq : Nat.Prime q) {M : ℝ} (hM : 0 ≤ M)
    (hK : ∀ z ∈ B.offDiag, vLog q (z.1+z.2) ≤ M) : budget B q ≤ B.card*M := by
  classical
  rcases B.offDiag.eq_empty_or_nonempty with he | hne
  · simp [budget, he, mul_nonneg (by positivity : (0:ℝ) ≤ B.card) hM]
  obtain ⟨w,hw,hw'⟩ := B.offDiag.exists_max_image (fun z => (z.1+z.2).factorization q) hne
  have h := prime_budget B hq hw'
  have h' : (∑ z ∈ B.offDiag, ((z.1+z.2).factorization q : ℝ)) ≤
      (∑ z ∈ B.offDiag, ((Nat.dist z.1 z.2).factorization q : ℝ)) + B.card*((w.1+w.2).factorization q : ℝ) := by exact_mod_cast h
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_le)
  unfold budget vLog at *
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul]
  linarith [mul_le_mul_of_nonneg_right h' hlog, mul_le_mul_of_nonneg_left (hK w hw) (by positivity : (0:ℝ) ≤ B.card)]

/-- On one congruence class a local excess for differences must be paid for by the other primes. -/
private theorem class_bound {B S : Finset ℕ} (hne : B.Nonempty)
    (hS : ∀ z ∈ B.offDiag, (z.1+z.2).primeFactors ⊆ S) (hpS : ∀ q ∈ S, Nat.Prime q)
    {M δ : ℝ} (hM : 0 ≤ M) (hval : ∀ q ∈ S, ∀ z ∈ B.offDiag, vLog q (z.1+z.2) ≤ M)
    {p : ℕ} (hp : p ∈ S) (hbad : ∀ z ∈ B.offDiag, vLog p (z.1+z.2) + δ ≤ vLog p (Nat.dist z.1 z.2)) :
    ((B.card-1 : ℕ) : ℝ)*δ ≤ S.card*M := by
  classical
  have h1 : budget B p ≤ B.offDiag.card * (-δ) := by
    simpa only [budget, nsmul_eq_mul] using B.offDiag.sum_le_card_nsmul _ (-δ) (fun z hz => by linarith [hbad z hz])
  have h2 : (∑ q ∈ S.erase p, budget B q) ≤ (S.erase p).card*(B.card*M) := by
    simpa only [nsmul_eq_mul] using (S.erase p).sum_le_card_nsmul _ (B.card*M)
      (fun q hq => budget_le B (hpS _ (mem_erase.1 hq).2) hM (hval _ (mem_erase.1 hq).2))
  have h3 : ((S.erase p).card : ℝ)*(B.card*M) ≤ S.card*(B.card*M) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) (by positivity)
  have h4 := total_budget B S hS
  rw [← S.add_sum_erase _ hp] at h4
  rw [offDiag_card, ← Nat.mul_sub_one, Nat.cast_mul] at h1
  have hb : 0 < (B.card : ℝ) := by exact_mod_cast card_pos.2 hne
  apply (le_of_mul_le_mul_left _ hb : _)
  linarith

private def red (a b : ℕ) := (a+b)/Nat.gcd a b
private def exc (a b : ℕ) := (a+b)/Nat.gcd (2*a) (a+b)

private theorem red_mul (a b : ℕ) : red a b * Nat.gcd a b = a+b :=
  Nat.div_mul_cancel (dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))

private theorem exc_mul (a b : ℕ) : exc a b * Nat.gcd (2*a) (a+b) = a+b :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right ..)

private theorem red_comm (a b : ℕ) : red a b = red b a := by simp only [red, Nat.gcd_comm a b, add_comm a b]

private theorem red_large {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : 2 < red a b := by
  have h := red_mul a b
  have h1 := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
  have h2 := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  by_contra! hn
  have := Nat.mul_le_mul_right (Nat.gcd a b) hn
  omega

private theorem red_tri {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) : red a c ≤ red a b * red b c := by
  have hg : Nat.gcd a b * Nat.gcd b c ∣ b * Nat.gcd a c := by
    rw [← Nat.gcd_mul_left b a c]
    apply Nat.dvd_gcd
    · rw [mul_comm b a]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)
    · exact Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
  have hge := Nat.le_of_dvd (Nat.mul_pos hb (Nat.gcd_pos_of_pos_left c ha)) hg
  refine Nat.le_of_mul_le_mul_right (c := b*Nat.gcd a c) ?_ (Nat.mul_pos hb (Nat.gcd_pos_of_pos_left c ha))
  calc
    red a c * (b*Nat.gcd a c) = (a+c)*b := by rw [← red_mul a c]; ring
    _ ≤ (a+b)*(b+c) := by nlinarith
    _ = (red a b * red b c) * (Nat.gcd a b * Nat.gcd b c) := by
      nth_rw 1 [← red_mul a b, ← red_mul b c]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hge

private theorem red_le_exc_sq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) : red a b ≤ (exc a b)^2 := by
  have hg : Nat.gcd (2*a) (a+b) ∣ 2 * Nat.gcd a b := by
    rw [← Nat.gcd_self_add_right a b, ← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) (dvd_mul_of_dvd_right (Nat.gcd_dvd_right ..) _)
  have hge := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2) (Nat.gcd_pos_of_pos_left b ha)) hg
  have H : red a b ≤ 2*exc a b := by
    refine Nat.le_of_mul_le_mul_right (c := Nat.gcd a b) ?_ (Nat.gcd_pos_of_pos_left b ha)
    rw [red_mul, ← exc_mul a b]
    have := Nat.mul_le_mul_left (exc a b) hge
    nlinarith only [this]
  have := red_large ha hb hne
  have h2 : 2 ≤ exc a b := by omega
  exact H.trans (by nlinarith [Nat.mul_le_mul_right (exc a b) h2])

private theorem exc_fact {a b : ℕ} (ha : 0 < a) (p : ℕ) :
    (exc a b).factorization p = (a+b).factorization p - (2*a).factorization p := by
  simp only [exc, Nat.factorization_div (Nat.gcd_dvd_right ..),
    Nat.factorization_gcd (by omega : 2*a ≠ 0) (by omega : a+b ≠ 0), Finsupp.tsub_apply, Finsupp.inf_apply]
  omega

private theorem diff_excess {a x y p e : ℕ} (ha : 0<a) (hxy : x≠y) (hp : Nat.Prime p)
    (h1 : p^e ∣ a+x) (h2 : p^e ∣ a+y) (he : (2*a).factorization p < e) :
    e ≤ (Nat.dist x y).factorization p ∧ (x+y).factorization p ≤ (2*a).factorization p := by
  constructor
  · apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hxy).ne').1
    rw [dvd_dist]; exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl a)
      ((Nat.modEq_zero_iff_dvd.2 h1).trans (Nat.modEq_zero_iff_dvd.2 h2).symm)
  · by_contra! h
    let d := p^((2*a).factorization p + 1)
    have hd : d ∣ p^e := pow_dvd_pow _ he
    have H : d ∣ 2*a+(x+y) := by
      rw [show 2*a+(x+y)=(a+x)+(a+y) by omega]; exact dvd_add (hd.trans h1) (hd.trans h2)
    have H' : d ∣ x+y := (hp.pow_dvd_iff_le_factorization (by omega)).2 h
    exact Nat.pow_succ_factorization_not_dvd (by omega : 2*a ≠ 0) hp ((Nat.dvd_add_iff_left H').2 H)

private theorem vLog_le_log (q n : ℕ) : vLog q n ≤ Real.log n := by
  simpa only [sum_singleton] using sum_vLog_le {q} n

private theorem prime_height {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) (hg : A.gcd id = 1)
    {T : ℕ} (hT : ∀ a ∈ A, ∀ b ∈ A, red a b ≤ T)
    {q : ℕ} (hq : Nat.Prime q) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    vLog q (a+b) ≤ 2 * Real.log T := by
  obtain ⟨c,hc,hnc⟩ : ∃ c ∈ A, ¬ q ∣ c := by
    by_contra! h
    have H : q ∣ A.gcd id := Finset.dvd_gcd h
    exact hq.not_dvd_one (hg ▸ H)
  have h0 := hpos a ha; have hc0 := hpos c hc
  have hg0 : (Nat.gcd a c).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => hnc (h.trans (Nat.gcd_dvd_right ..)))
  have he : vLog q a = vLog q (a / Nat.gcd a c) := by simp [vLog, Nat.factorization_div (Nat.gcd_dvd_left ..), hg0]
  have hav : vLog q a ≤ Real.log T := by
    rw [he]; apply (vLog_le_log ..).trans; apply Real.log_le_log
    · exact_mod_cast Nat.div_pos (Nat.le_of_dvd h0 (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left c h0)
    · exact_mod_cast (Nat.div_le_div_right (show a ≤ a+c by omega)).trans (hT a ha c hc)
  have hgav : vLog q (Nat.gcd a b) ≤ vLog q a := by
    unfold vLog; gcongr
    exact (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left b h0).ne' h0.ne').2 (Nat.gcd_dvd_left ..) q
  have hr : 0 < red a b := Nat.pos_of_ne_zero (fun h => by have := red_mul a b; rw [h,zero_mul] at this; omega)
  have hrv := (vLog_le_log q (red a b)).trans
    (Real.log_le_log (by exact_mod_cast hr) (by exact_mod_cast hT a ha b hb : (red a b : ℝ) ≤ T))
  have eq : vLog q (a+b) = vLog q (red a b) + vLog q (Nat.gcd a b) := by
    unfold vLog; rw [← red_mul a b, Nat.factorization_mul hr.ne' (Nat.gcd_pos_of_pos_left b h0).ne', Finsupp.add_apply, Nat.cast_add, add_mul]
  linarith

private noncomputable def batch (A S : Finset ℕ) (T a p : ℕ) : Finset ℕ := by
  classical exact A.filter (fun x => Real.log T ≤ 4 * S.card * vLog p (exc a x))

private theorem batch_bound {A S : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) (hg : A.gcd id = 1)
    (hS : ∀ z ∈ A.offDiag, (z.1+z.2).primeFactors ⊆ S) (hpS : ∀ q ∈ S, Nat.Prime q)
    {T : ℕ} (hT0 : 1 < T) (hT : ∀ a ∈ A, ∀ b ∈ A, red a b ≤ T)
    {a p : ℕ} (ha : a ∈ A) (hp : p ∈ S) : (batch A S T a p).card ≤ 8*S.card^2 + 1 := by
  classical
  let B := batch A S T a p
  change B.card ≤ _
  rcases B.eq_empty_or_nonempty with he | hne
  · simp [he]
  have hB : B ⊆ A := filter_subset _ _
  have hB' := offDiag_mono hB
  have hpr := hpS p hp
  have hlog := Real.log_pos (by exact_mod_cast hT0 : (1:ℝ)<T)
  have hlogp := Real.log_nonneg (by exact_mod_cast hpr.one_le : (1:ℝ)≤p)
  obtain ⟨w,hw,hwmin⟩ := B.exists_min_image (fun x => (a+x).factorization p) hne
  let e := (a+w).factorization p
  let k := (2*a).factorization p
  let δ := vLog p (exc a w)
  have hw' : Real.log T ≤ 4*S.card*δ := (mem_filter.1 hw).2
  have he : k < e := by
    by_contra! ht
    have H : δ = 0 := by
      unfold δ vLog; rw [exc_fact (hpos a ha)]; change ((e-k : ℕ):ℝ)*_ = 0
      rw [Nat.sub_eq_zero_of_le ht, Nat.cast_zero, zero_mul]
    rw [H, mul_zero] at hw'; linarith
  have hd : δ = ((e : ℝ)-k)*Real.log p := by
    simp [δ, vLog, exc_fact (hpos a ha), Nat.cast_sub he.le, e, k]
  have H := class_bound (B := B) hne (fun z hz => hS z (hB' hz)) hpS
    (M := 2*Real.log T) (by positivity) (fun q hq z hz =>
      prime_height hpos hg hT (hpS q hq) (mem_offDiag.1 (hB' hz)).1 (mem_offDiag.1 (hB' hz)).2.1)
    hp (δ := δ) (by
      intro z hz
      obtain ⟨h1,h2,hne'⟩ := mem_offDiag.1 hz
      have hdiv {x : ℕ} (hx : x ∈ B) : p^e ∣ a+x :=
        (hpr.pow_dvd_iff_le_factorization (by have := hpos a ha; omega)).2 (hwmin x hx)
      obtain ⟨hde,hsu⟩ := diff_excess (hpos a ha) hne' hpr (hdiv h1) (hdiv h2) he
      unfold vLog; rw [hd]
      linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hde : (e:ℝ) ≤ (Nat.dist z.1 z.2).factorization p) hlogp,
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsu : ((z.1+z.2).factorization p : ℝ) ≤ k) hlogp])
  have H' : ((B.card-1 : ℕ):ℝ) * Real.log T ≤ (8*(S.card:ℝ)^2)*Real.log T := by
    calc
      _ ≤ ((B.card-1 : ℕ) : ℝ) * (4*S.card*δ) := mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = (4*S.card)*(((B.card-1:ℕ):ℝ)*δ) := by ring
      _ ≤ (4*S.card)*(S.card*(2*Real.log T)) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by ring
  have H'' : B.card - 1 ≤ 8*S.card^2 := by exact_mod_cast le_of_mul_le_mul_right H' hlog
  omega

private theorem far_hit {S : Finset ℕ} (hs : S.Nonempty) {T a b : ℕ}
    (ha : 0<a) (hb : 0<b) (hne : a≠b) (hS : (a+b).primeFactors ⊆ S) (hfar : T ≤ (red a b)^2) :
    ∃ p ∈ S, Real.log T ≤ 4*S.card*vLog p (exc a b) := by
  have he := red_le_exc_sq ha hb hne
  have H : T ≤ (exc a b)^4 := by nlinarith only [hfar, Nat.pow_le_pow_left he 2]
  have hT : Real.log T ≤ 4*Real.log (exc a b) := by
    by_cases ht : T = 0
    · have h1 : 0 < exc a b := by have := exc_mul a b; by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at this; omega
      simp [ht, Real.log_nonneg (by exact_mod_cast h1 : (1:ℝ) ≤ exc a b)]
    · have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ht)
        (by exact_mod_cast H : (T:ℝ) ≤ (exc a b:ℝ)^4)
      simpa only [Real.log_pow, Nat.cast_ofNat] using this
  obtain ⟨p,hp,hmax⟩ := S.exists_max_image (fun q => vLog q (exc a b)) hs
  have hsub := Nat.primeFactors_mono (show exc a b ∣ a+b from ⟨_,(exc_mul a b).symm⟩) (by omega : a+b ≠ 0)
  have h2 := S.sum_le_card_nsmul _ _ hmax
  rw [sum_vLog S (hsub.trans hS), nsmul_eq_mul] at h2
  exact ⟨p,hp,by linarith⟩

/-- Finite height-free bound, for a primitive set of positive integers. -/
theorem primitive_bound {A S : Finset ℕ} (hpos : ∀ a ∈ A, 0<a) (hg : A.gcd id = 1)
    (hS : ∀ z ∈ A.offDiag, (z.1+z.2).primeFactors ⊆ S) (hpS : ∀ q ∈ S, Nat.Prime q) :
    A.card ≤ 2 + 2*S.card*(8*S.card^2+1) := by
  classical
  by_cases hn : 1 < A.card; swap
  · omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.1 hn
  have hne : A.offDiag.Nonempty := ⟨(x,y),mem_offDiag.2 ⟨hx,hy,hxy⟩⟩
  obtain ⟨⟨u,v⟩,huv,hmax⟩ := A.offDiag.exists_max_image (fun z => red z.1 z.2) hne
  obtain ⟨hu,hv,hne'⟩ := mem_offDiag.1 huv
  change u ∈ A at hu; change v ∈ A at hv; change u ≠ v at hne'
  let T := red u v
  have hT0 : 2 < T := red_large (hpos u hu) (hpos v hv) hne'
  have hT {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) : red a b ≤ T := by
    rcases eq_or_ne a b with rfl | H
    · have : red a a = 2 := by rw [red, Nat.gcd_self, ← two_mul, Nat.mul_div_cancel _ (hpos a ha)]
      omega
    · exact hmax (a,b) (mem_offDiag.2 ⟨ha,hb,H⟩)
  have hs : S.Nonempty := by
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by have := hpos u hu; have := hpos v hv; omega : u+v ≠ 1)
    exact ⟨p,hS (u,v) huv (Nat.mem_primeFactors.2 ⟨hp,hpd,by have := hpos u hu; dsimp; omega⟩)⟩
  let F (a : ℕ) := S.biUnion (batch A S T a)
  have hF {a : ℕ} (ha : a ∈ A) : (F a).card ≤ S.card*(8*S.card^2+1) := by
    exact Finset.card_biUnion_le.trans ((S.sum_le_card_nsmul _ _ fun p hp =>
      batch_bound hpos hg hS hpS (by omega : 1<T) (fun _ ha _ hb => hT ha hb) ha hp))
  have hit {a b : ℕ} (ha : a∈A) (hb : b∈A) (hne : a≠b) (H : T ≤ (red a b)^2) : b ∈ F a := by
    obtain ⟨p,hp,hw⟩ := far_hit hs (hpos a ha) (hpos b hb) hne (hS (a,b) (mem_offDiag.2 ⟨ha,hb,hne⟩)) H
    exact mem_biUnion.2 ⟨p,hp,mem_filter.2 ⟨hb,hw⟩⟩
  have hcover : A ⊆ insert u (insert v (F u ∪ F v)) := by
    intro z hz
    simp only [mem_insert, mem_union]
    by_cases hu' : z=u; · exact Or.inl hu'
    by_cases hv' : z=v; · exact Or.inr (Or.inl hv')
    right; right
    have ht := red_tri (c := v) (hpos u hu) (hpos z hz)
    rw [red_comm z v] at ht; change T ≤ _ at ht
    rcases le_total (red u z) (red v z) with h | h
    · right; apply hit hv hz (Ne.symm hv'); rw [sq]; exact ht.trans (Nat.mul_le_mul_right _ h)
    · left; apply hit hu hz (Ne.symm hu'); rw [sq]; exact ht.trans (Nat.mul_le_mul_left _ h)
  have H := card_le_card hcover
  have h1 := card_insert_le u (insert v (F u ∪ F v)); have h2 := card_insert_le v (F u ∪ F v)
  have h3 := card_union_le (s:=F u) (t:=F v); have h4 := hF hu; have h5 := hF hv
  nlinarith only [H,h1,h2,h3,h4,h5]

/-- Ordered off-diagonal product as in the problem. -/
def prodSum (A : Finset ℕ) := ∏ z ∈ A.offDiag, (z.1+z.2)

/-- An explicit unconditional cubic bound, including sets containing zero. -/
theorem polynomial_bound (A : Finset ℕ) :
    A.card ≤ 3 + 2*(prodSum A).primeFactors.card*(8*(prodSum A).primeFactors.card^2+1) := by
  classical
  let S := (prodSum A).primeFactors
  change _ ≤ 3 + 2*S.card*(8*S.card^2+1)
  have h0 : prodSum A ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2; intro z hz; have := (mem_offDiag.1 hz).2.2; omega
  have hS {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) : (a+b).primeFactors ⊆ S :=
    Nat.primeFactors_mono (Finset.dvd_prod_of_mem (fun z : ℕ×ℕ => z.1+z.2)
      (mem_offDiag.2 (show (a,b).1 ∈ A ∧ (a,b).2 ∈ A ∧ (a,b).1 ≠ (a,b).2 from ⟨ha,hb,hab⟩))) h0
  let P := A.erase 0
  have hpa : A.card ≤ P.card+1 := by
    by_cases hz : 0 ∈ A
    · exact (card_erase_add_one hz).ge
    · simp [P,erase_eq_of_notMem hz]
  rcases P.eq_empty_or_nonempty with he | hne
  · simp only [he,card_empty] at hpa; omega
  obtain ⟨g,he,hg⟩ := Finset.extract_gcd (s := P) id hne
  let C := P.image g
  have hc : C.card = P.card := Finset.card_image_iff.2 (by
    intro a ha b hb h
    calc a = P.gcd id * g a := he a ha
         _ = P.gcd id * g b := by rw [h]
         _ = b := (he b hb).symm)
  have H := primitive_bound (A := C) (S := S) (by
    intro a ha; obtain ⟨x,hx,rfl⟩ := mem_image.1 ha
    have hx0 := (mem_erase.1 hx).1; have he' : x = _ := he x hx
    by_contra! h; have : g x = 0 := by omega
    simp [this] at he'; contradiction)
    (by simpa only [C, gcd_image, Function.id_comp] using hg)
    (by
      intro ⟨u,v⟩ hz; obtain ⟨hu,hv,hne⟩ := mem_offDiag.1 hz
      obtain ⟨x,hx,rfl⟩ := mem_image.1 hu; obtain ⟨y,hy,rfl⟩ := mem_image.1 hv
      have Hx : x = _ := he x hx; have Hy : y = _ := he y hy
      have hd : g x + g y ∣ x+y := ⟨P.gcd id,by nth_rw 1 [Hx,Hy]; ring⟩
      have hn : x≠y := by intro h; subst y; exact hne rfl
      exact (Nat.primeFactors_mono hd (by omega)).trans (hS (mem_erase.1 hx).2 (mem_erase.1 hy).2 hn))
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  rw [hc] at H; omega

end Erdos126.PairSum
