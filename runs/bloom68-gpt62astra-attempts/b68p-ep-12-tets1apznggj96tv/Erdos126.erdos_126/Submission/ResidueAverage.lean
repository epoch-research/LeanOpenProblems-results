import Submission.HeightBase

/-! A local bound for the total prime weight, obtained by counting residue collisions. -/

namespace Erdos126Aux

open Finset

noncomputable section

-- At level k we compare the p-free parts modulo p^(k+1), but only within
-- the same valuation class.
private def color (p k x : ℕ) : ℕ × ZMod (p ^ (k + 1)) :=
  (x.factorization p, (ordCompl[p] x : ℕ))

private def reflectColor {q : ℕ} (c : ℕ × ZMod q) : ℕ × ZMod q := (c.1, -c.2)

-- The last term pays for the omitted diagonal in `weight`.
private def levelScore (p k x y : ℕ) : ℝ :=
  (if color p k x = reflectColor (color p k y) then 1 else 0) -
  (if color p k x = color p k y then 1 else 0) + (if x = y then 1 else 0)

private lemma cast_eq_iff_dvd_dist (a b q : ℕ) :
    (a : ZMod q) = (b : ZMod q) ↔ q ∣ Nat.dist a b := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total a b with h | h
  · rw [Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le h]
  · rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' h, Nat.dist_eq_sub_of_le_right h]

private lemma cast_eq_neg_iff_dvd_add (a b q : ℕ) :
    (a : ZMod q) = -(b : ZMod q) ↔ q ∣ a + b := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private lemma sum_levels {p n K : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hK : n.factorization p ≤ K) :
    (∑ k ∈ range K, if p ^ (k + 1) ∣ n then (1 : ℝ) else 0) = n.factorization p := by
  have hf : (range K).filter (fun k => p ^ (k + 1) ∣ n) = range (n.factorization p) := by
    ext k
    simp only [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hn]
    omega
  rw [sum_boole, hf, card_range]

private lemma gcd_dvd_dist (x y : ℕ) : Nat.gcd x y ∣ Nat.dist x y := by
  have hx := Nat.gcd_dvd_left x y
  have hy := Nat.gcd_dvd_right x y
  exact Nat.dvd_add (Nat.dvd_sub hx hy) (Nat.dvd_sub hy hx)

-- After removal of the gcd, both the sum and the distance are at most 2H.
private lemma excess_le_log {p x y H n : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hh : height x y ≤ H) (hn : 0 < n) (hd : Nat.gcd x y ∣ n) (hs : n ≤ 2 * max x y) :
    n.factorization p - (Nat.gcd x y).factorization p ≤ Nat.log p (2 * H) := by
  have hm : Nat.gcd x y ∣ max x y := by
    rcases le_total x y with h | h
    · simpa only [max_eq_right h] using Nat.gcd_dvd_right x y
    · simpa only [max_eq_left h] using Nat.gcd_dvd_left x y
  have hdiv := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.gcd_pos_of_pos_left y hx)
  rw [← Finsupp.tsub_apply, ← Nat.factorization_div hd]
  apply Nat.le_log_of_pow_le hp.one_lt
  calc
    _ ≤ n / Nat.gcd x y := Nat.ordProj_le p hdiv.ne'
    _ ≤ 2 * max x y / Nat.gcd x y := Nat.div_le_div_right hs
    _ = 2 * height x y := Nat.mul_div_assoc 2 hm
    _ ≤ 2 * H := Nat.mul_le_mul_left 2 hh

private lemma val_add_le_of_lt {p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (h : x.factorization p < y.factorization p) : (x + y).factorization p ≤ x.factorization p := by
  by_contra! hlt
  apply Nat.pow_succ_factorization_not_dvd hx.ne' hp
  exact (Nat.dvd_add_iff_left ((hp.pow_dvd_iff_le_factorization hy.ne').2 h)).2
    ((hp.pow_dvd_iff_le_factorization (by omega : x + y ≠ 0)).2 hlt)

private lemma val_add_le_dist_of_ne {p x y : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (he : x.factorization p ≠ y.factorization p) :
    (x + y).factorization p ≤ (Nat.dist x y).factorization p := by
  calc
    _ ≤ (Nat.gcd x y).factorization p := by
      rw [Nat.factorization_gcd hx.ne' hy.ne', Finsupp.inf_apply]
      rcases lt_or_gt_of_ne he with h | h
      · simpa only [inf_eq_left.mpr h.le] using val_add_le_of_lt hp hx hy h
      · simpa only [inf_eq_right.mpr h.le, add_comm y x] using val_add_le_of_lt hp hy hx h
    _ ≤ _ := (Nat.factorization_le_iff_dvd (Nat.gcd_pos_of_pos_left y hx).ne'
      (Nat.dist_pos_of_ne hxy).ne').2 (gcd_dvd_dist x y) p

-- For a distinct pair in one valuation class, the bounded sum of scores is
-- exactly the difference of the valuations.
private lemma sum_levels_of_same_val {p x y H : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hh : height x y ≤ H) (hxy : x ≠ y) (he : x.factorization p = y.factorization p) :
    (∑ k ∈ range (Nat.log p (2 * H)), levelScore p k x y) =
      ((x + y).factorization p : ℝ) - (Nat.dist x y).factorization p := by
  let a := ordCompl[p] x
  let b := ordCompl[p] y
  let d := ordProj[p] x
  have hd : 0 < d := Nat.ordProj_pos x p
  have hxa : d * a = x := Nat.ordProj_mul_ordCompl_eq_self x p
  have hyb : d * b = y := by
    simpa only [d, he] using Nat.ordProj_mul_ordCompl_eq_self y p
  have hs : x + y = d * (a + b) := by rw [mul_add, hxa, hyb]
  have ht : Nat.dist x y = d * Nat.dist a b := by rw [← Nat.dist_mul_left, hxa, hyb]
  have hab : a ≠ b := fun h => hxy (by rw [← hxa, ← hyb, h])
  have hspos : 0 < a + b := Nat.add_pos_left (Nat.ordCompl_pos p hx.ne') _
  have htpos := Nat.dist_pos_of_ne hab
  have hval (m : ℕ) (hm : m ≠ 0) : (d * m).factorization p = x.factorization p + m.factorization p := by
    rw [Nat.factorization_mul hd.ne' hm, Finsupp.add_apply, Nat.factorization_pow_self hp]
  have hvg : (Nat.gcd x y).factorization p = x.factorization p := by
    simp [Nat.factorization_gcd hx.ne' hy.ne', Finsupp.inf_apply, he]
  have hsK := excess_le_log hp hx hh (Nat.add_pos_left hx y)
    (Nat.dvd_add (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))
    (show x + y ≤ 2 * max x y by omega)
  have htK := excess_le_log hp hx hh (Nat.dist_pos_of_ne hxy) (gcd_dvd_dist x y)
    (show Nat.dist x y ≤ 2 * max x y by rw [Nat.dist_eq_max_sub_min]; omega)
  rw [hs, hval _ hspos.ne', hvg, Nat.add_sub_cancel_left] at hsK
  rw [ht, hval _ htpos.ne', hvg, Nat.add_sub_cancel_left] at htK
  have score (k : ℕ) : levelScore p k x y =
      (if p ^ (k + 1) ∣ a + b then (1 : ℝ) else 0) -
      (if p ^ (k + 1) ∣ Nat.dist a b then 1 else 0) := by
    simp only [levelScore, color, reflectColor, Prod.mk.injEq, he, true_and, hxy, if_false, add_zero,
      cast_eq_iff_dvd_dist, cast_eq_neg_iff_dvd_add, a, b]
  simp_rw [score]
  rw [sum_sub_distrib, sum_levels hp hspos.ne' hsK, sum_levels hp htpos.ne' htK,
    hs, ht, hval _ hspos.ne', hval _ htpos.ne', Nat.cast_add, Nat.cast_add]
  ring

private lemma weight_le_levels {p x y H : ℕ} (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hh : height x y ≤ H) : weight p x y ≤
    (∑ k ∈ range (Nat.log p (2 * H)), levelScore p k x y) * Real.log p := by
  rcases eq_or_ne x y with rfl | hxy
  · rw [weight_self]
    apply mul_nonneg _ (Real.log_natCast_nonneg _)
    apply sum_nonneg
    intro k _
    simp only [levelScore, if_true, sub_add_cancel]
    split <;> norm_num
  rw [weight, if_neg hxy]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  by_cases he : x.factorization p = y.factorization p
  · rw [sum_levels_of_same_val hp hx hy hh hxy he]
  · have hz (k : ℕ) : levelScore p k x y = 0 := by
      simp [levelScore, color, reflectColor, he, hxy]
    simp_rw [hz, sum_const_zero, sub_nonpos]
    exact_mod_cast val_add_le_dist_of_ne hp hx hy hxy he

private def freq {C : Type*} [DecidableEq C] (B : Finset ℕ) (f : ℕ → C) (r : C) : ℝ :=
  ((B.filter fun x => f x = r).card : ℝ)

-- Group the ordered pairs with f x = g y by their common color.
private lemma count_collisions {C : Type*} [DecidableEq C] (B : Finset ℕ) (U : Finset C)
    (f g : ℕ → C) (hf : ∀ x ∈ B, f x ∈ U) :
    (∑ x ∈ B, ∑ y ∈ B, if f x = g y then (1 : ℝ) else 0) =
      ∑ r ∈ U, freq B f r * freq B g r := by
  have inner (x : ℕ) : (∑ y ∈ B, if f x = g y then (1 : ℝ) else 0) = freq B g (f x) := by
    simp only [sum_boole, freq, eq_comm]
  simp_rw [inner]
  rw [← sum_fiberwise_of_maps_to' hf (freq B g)]
  simp only [sum_const, nsmul_eq_mul, freq]

private lemma reflected_collisions_le {C : Type*} [DecidableEq C] (B : Finset ℕ) (f : ℕ → C)
    (s : C → C) (hs : Function.Injective s) :
    (∑ x ∈ B, ∑ y ∈ B, if f x = s (f y) then (1 : ℝ) else 0) ≤
      ∑ x ∈ B, ∑ y ∈ B, if f x = f y then 1 else 0 := by
  let g := s ∘ f
  let U := B.image f ∪ B.image g
  have hf (x) (hx : x ∈ B) : f x ∈ U := mem_union_left _ (mem_image_of_mem f hx)
  have hg (x) (hx : x ∈ B) : g x ∈ U := mem_union_right _ (mem_image_of_mem g hx)
  have heq : (∑ r ∈ U, freq B g r * freq B g r) = ∑ r ∈ U, freq B f r * freq B f r := by
    rw [← count_collisions B U g g hg, ← count_collisions B U f f hf]
    simp only [g, Function.comp_apply, hs.eq_iff]
  have h (r : C) : 2 * (freq B f r * freq B g r) ≤
      freq B f r * freq B f r + freq B g r * freq B g r := by
    nlinarith [sq_nonneg (freq B f r - freq B g r)]
  have hsum := sum_le_sum (s := U) (fun r _ => h r)
  rw [← mul_sum, sum_add_distrib, heq] at hsum
  change (∑ x ∈ B, ∑ y ∈ B, if f x = g y then (1 : ℝ) else 0) ≤ _
  rw [count_collisions B U f g hf, count_collisions B U f f hf]
  linarith

private lemma level_sum_le (B : Finset ℕ) (p k : ℕ) :
    (∑ x ∈ B, ∑ y ∈ B, levelScore p k x y) ≤ B.card := by
  have hinj : Function.Injective (@reflectColor (p ^ (k + 1))) := by
    intro a b hab
    simpa [reflectColor, Prod.ext_iff] using hab
  have h := reflected_collisions_le B (color p k) reflectColor hinj
  have hd : (∑ x ∈ B, ∑ y ∈ B, if x = y then (1 : ℝ) else 0) = B.card := by
    calc
      _ = ∑ x ∈ B, (1 : ℝ) := sum_congr rfl fun x hx => by rw [sum_ite_eq, if_pos hx]
      _ = _ := by simp
  simp only [levelScore, sum_add_distrib, sum_sub_distrib, hd]
  linarith

/-- A uniform height bound controls the sum of weights at any single prime. -/
theorem local_sum_le {B : Finset ℕ} {p H : ℕ} (hp : Nat.Prime p)
    (hpos : ∀ x ∈ B, 0 < x) (hh : ∀ x ∈ B, ∀ y ∈ B, height x y ≤ H) (hH : 1 ≤ H) :
    (∑ x ∈ B, ∑ y ∈ B, weight p x y) ≤ (B.card : ℝ) * Real.log (2 * (H : ℝ)) := by
  let K := Nat.log p (2 * H)
  have hlog : (K : ℝ) * Real.log p ≤ Real.log (2 * (H : ℝ)) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp.pos) _)
    exact_mod_cast Nat.pow_log_le_self p (x := 2 * H) (by omega)
  have hsum : (∑ x ∈ B, ∑ y ∈ B, ∑ k ∈ range K, levelScore p k x y) ≤ (B.card : ℝ) * K := by
    calc
      _ = ∑ x ∈ B, ∑ k ∈ range K, ∑ y ∈ B, levelScore p k x y :=
        sum_congr rfl fun _ _ => sum_comm
      _ = ∑ k ∈ range K, ∑ x ∈ B, ∑ y ∈ B, levelScore p k x y := sum_comm
      _ ≤ ∑ _k ∈ range K, (B.card : ℝ) := sum_le_sum fun k _ => level_sum_le B p k
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ ∑ x ∈ B, ∑ y ∈ B, (∑ k ∈ range K, levelScore p k x y) * Real.log p :=
      sum_le_sum fun x hx => sum_le_sum fun y hy =>
        weight_le_levels hp (hpos x hx) (hpos y hy) (hh x hx y hy)
    _ = (∑ x ∈ B, ∑ y ∈ B, ∑ k ∈ range K, levelScore p k x y) * Real.log p := by
      simp only [sum_mul]
    _ ≤ (B.card : ℝ) * K * Real.log p := mul_le_mul_of_nonneg_right hsum (Real.log_natCast_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

end

end Erdos126Aux
