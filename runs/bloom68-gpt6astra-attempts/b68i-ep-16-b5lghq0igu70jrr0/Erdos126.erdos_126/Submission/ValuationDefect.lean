import Submission.Base

/-!
# A lower bound for an ordered valuation defect

At each level we count congruent and opposite unit parts, keeping the original
prime valuation as a separate finite color.  The color is unchanged by negation,
so `ordered_level_bound` applies simultaneously to all valuation classes.
-/

open scoped BigOperators

namespace Erdos126Proof

private lemma vd_gcd_dvd_dist (a b : ℕ) : Nat.gcd a b ∣ Nat.dist a b := by
  exact dvd_add (Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
    (Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b))

private lemma vd_normalized_bounds {a b : ℕ} {R : ℝ}
    (ha : 0 < a) (hab : a ≠ b) (hheight : height a b ≤ R) :
    0 < normDist a b ∧ (normDist a b : ℝ) ≤ 2 * R ∧
      0 < normSum a b ∧ (normSum a b : ℝ) ≤ 2 * R := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have hgr : (0 : ℝ) < Nat.gcd a b := by exact_mod_cast hg
  have hs : 0 < a + b := by omega
  have hd : 0 < Nat.dist a b := Nat.dist_pos_of_ne hab
  have hgs : Nat.gcd a b ∣ a + b :=
    dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  have hgd := vd_gcd_dvd_dist a b
  have hns : 0 < normSum a b := Nat.div_pos (Nat.le_of_dvd hs hgs) hg
  have hnd : 0 < normDist a b := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hsmax : (a : ℝ) + b ≤ 2 * (max a b : ℕ) := by
    exact_mod_cast (show a + b ≤ 2 * max a b by omega)
  have hnsR : (normSum a b : ℝ) ≤ 2 * R := by
    rw [normSum, Nat.cast_div hgs hgr.ne', Nat.cast_add]
    calc
      ((a : ℝ) + b) / Nat.gcd a b ≤
          (2 * (max a b : ℕ)) / Nat.gcd a b :=
        div_le_div_of_nonneg_right hsmax hgr.le
      _ = 2 * height a b := by unfold height; ring
      _ ≤ 2 * R := mul_le_mul_of_nonneg_left hheight (by norm_num)
  refine ⟨hnd, ?_, hns, hnsR⟩
  apply le_trans _ hnsR
  exact_mod_cast Nat.div_le_div_right
    (show Nat.dist a b ≤ a + b by unfold Nat.dist; omega)

private lemma vd_zmod_dist (a b m : ℕ) :
    (a : ZMod m) = (b : ZMod m) ↔ m ∣ Nat.dist a b := by
  rw [ZMod.natCast_eq_natCast_iff]
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

private lemma vd_zmod_sum (a b m : ℕ) :
    (a : ZMod m) = -(b : ZMod m) ↔ m ∣ a + b := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private lemma vd_valuation_levels {q n T : ℕ} (hq : q.Prime)
    (hn : n ≠ 0) (hT : n.factorization q ≤ T) :
    (n.factorization q : ℝ) =
      ∑ l ∈ Finset.range T, if q ^ (l + 1) ∣ n then (1 : ℝ) else 0 := by
  simp_rw [hq.pow_dvd_iff_le_factorization hn]
  rw [Finset.sum_boole]
  have hf : (Finset.range T).filter (fun l => l + 1 ≤ n.factorization q) =
      Finset.range (n.factorization q) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

private lemma vd_unequal_valuations {q a b : ℕ} (hq : q.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hv : a.factorization q ≠ b.factorization q) :
    (Nat.dist a b).factorization q = (a + b).factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have habq : (a : ℚ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
  have hvq : padicValRat q (a : ℚ) ≠ padicValRat q (b : ℚ) := by
    simp only [padicValRat.of_nat, ← Nat.factorization_def _ hq]
    exact_mod_cast hv
  have hs := padicValRat.add_eq_min (p := q) (q := (a : ℚ)) (r := (b : ℚ))
    (by positivity) haq hbq hvq
  have hd := padicValRat.add_eq_min (p := q) (q := (a : ℚ)) (r := -(b : ℚ))
    (by simpa only [sub_eq_add_neg] using habq) haq (neg_ne_zero.mpr hbq)
    (by simpa only [padicValRat.neg] using hvq)
  have hdval : padicValRat q (Nat.dist a b : ℚ) =
      padicValRat q ((a : ℚ) - b) := by
    rcases le_total a b with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
      have heq : (b : ℚ) - a = -((a : ℚ) - b) := by ring
      rw [heq, padicValRat.neg]
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
  have heq : padicValRat q (Nat.dist a b : ℚ) = padicValRat q ((a + b : ℕ) : ℚ) := by
    rw [hdval, sub_eq_add_neg, hd, padicValRat.neg, Nat.cast_add, hs]
  simpa only [padicValRat.of_nat, ← Nat.factorization_def _ hq,
    Nat.cast_inj] using heq

private lemma vd_equal_valuations {q a b : ℕ} (hq : q.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hv : a.factorization q = b.factorization q) :
    Nat.dist (ordCompl[q] a) (ordCompl[q] b) ≠ 0 ∧
      ordCompl[q] a + ordCompl[q] b ≠ 0 ∧
      (Nat.dist (ordCompl[q] a) (ordCompl[q] b)).factorization q =
        (normDist a b).factorization q ∧
      (ordCompl[q] a + ordCompl[q] b).factorization q =
        (normSum a b).factorization q ∧
      ((Nat.dist a b).factorization q : ℝ) - ((a + b).factorization q : ℝ) =
        ((Nat.dist (ordCompl[q] a) (ordCompl[q] b)).factorization q : ℝ) -
          ((ordCompl[q] a + ordCompl[q] b).factorization q : ℝ) := by
  have hau : 0 < ordCompl[q] a := Nat.ordCompl_pos q ha.ne'
  have hbu : 0 < ordCompl[q] b := Nat.ordCompl_pos q hb.ne'
  have hAu := Nat.ordProj_mul_ordCompl_eq_self a q
  have hBu : q ^ a.factorization q * ordCompl[q] b = b := by
    rw [hv]
    exact Nat.ordProj_mul_ordCompl_eq_self b q
  have huv : ordCompl[q] a ≠ ordCompl[q] b := by
    intro h
    exact hab (hAu.symm.trans ((congrArg (fun x => q ^ a.factorization q * x) h).trans hBu))
  have hud : Nat.dist (ordCompl[q] a) (ordCompl[q] b) ≠ 0 :=
    (Nat.dist_pos_of_ne huv).ne'
  have hus : ordCompl[q] a + ordCompl[q] b ≠ 0 := by omega
  have hpow : q ^ a.factorization q ≠ 0 := pow_ne_zero _ hq.ne_zero
  have hs : a + b = q ^ a.factorization q * (ordCompl[q] a + ordCompl[q] b) := by
    rw [mul_add, hAu, hBu]
  have hd : Nat.dist a b =
      q ^ a.factorization q * Nat.dist (ordCompl[q] a) (ordCompl[q] b) := by
    rw [← Nat.dist_mul_left, hAu, hBu]
  have hvs : (a + b).factorization q = a.factorization q +
      (ordCompl[q] a + ordCompl[q] b).factorization q := by
    rw [hs, Nat.factorization_mul hpow hus, Finsupp.add_apply,
      Nat.factorization_pow_self hq]
  have hvd : (Nat.dist a b).factorization q = a.factorization q +
      (Nat.dist (ordCompl[q] a) (ordCompl[q] b)).factorization q := by
    rw [hd, Nat.factorization_mul hpow hud, Finsupp.add_apply,
      Nat.factorization_pow_self hq]
  have hvg : (Nat.gcd a b).factorization q = a.factorization q := by
    rw [Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply, hv, inf_idem]
  have hgs : Nat.gcd a b ∣ a + b :=
    dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  refine ⟨hud, hus, ?_, ?_, ?_⟩
  · rw [normDist, Nat.factorization_div (vd_gcd_dvd_dist a b),
      Finsupp.tsub_apply, hvd, hvg, Nat.add_sub_cancel_left]
  · rw [normSum, Nat.factorization_div hgs,
      Finsupp.tsub_apply, hvs, hvg, Nat.add_sub_cancel_left]
  · rw [hvd, hvs, Nat.cast_add, Nat.cast_add]
    ring

/-- The color condition discards all pairs of different original valuations. -/
private noncomputable def vd_level (q l a b : ℕ) : ℝ :=
  (if a.factorization q = b.factorization q ∧
      q ^ (l + 1) ∣ Nat.dist (ordCompl[q] a) (ordCompl[q] b) then 1 else 0) -
    (if a.factorization q = b.factorization q ∧
      q ^ (l + 1) ∣ ordCompl[q] a + ordCompl[q] b then 1 else 0)

private lemma vd_level_lower (B : Finset ℕ) {q : ℕ} (hq : q.Prime) (l : ℕ) :
    -(B.card : ℝ) ≤ ∑ z ∈ B.offDiag, vd_level q l z.1 z.2 := by
  classical
  let K := B.sup (fun a => a.factorization q)
  let color : ℕ → Fin (K + 1) := fun a =>
    ⟨a.factorization q % (K + 1), Nat.mod_lt _ (Nat.succ_pos K)⟩
  have hcolor (a : ℕ) (ha : a ∈ B) (b : ℕ) (hb : b ∈ B) :
      color a = color b ↔ a.factorization q = b.factorization q := by
    have hva : a.factorization q ≤ K := Finset.le_sup (f := fun a => a.factorization q) ha
    have hvb : b.factorization q ≤ K := Finset.le_sup (f := fun a => a.factorization q) hb
    rw [Fin.ext_iff]
    change a.factorization q % (K + 1) = b.factorization q % (K + 1) ↔ _
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hva),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hvb)]
  let : NeZero (q ^ (l + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  let f : ℕ → Fin (K + 1) × ZMod (q ^ (l + 1)) :=
    fun a => (color a, (ordCompl[q] a : ZMod (q ^ (l + 1))))
  have hlevel := ordered_level_bound B f
    (Equiv.prodCongr (Equiv.refl (Fin (K + 1))) (Equiv.neg (ZMod (q ^ (l + 1)))))
  refine hlevel.trans_eq ?_
  apply Finset.sum_congr rfl
  rintro ⟨a, b⟩ hz
  rcases Finset.mem_offDiag.mp hz with ⟨ha, hb, _⟩
  simp only [f, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    Equiv.neg_apply, Prod.mk.injEq, hcolor a ha b hb, vd_zmod_dist, vd_zmod_sum,
    vd_level]

private lemma vd_pair_levels {q a b T : ℕ} (hq : q.Prime)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hTd : (normDist a b).factorization q ≤ T)
    (hTs : (normSum a b).factorization q ≤ T) :
    ((Nat.dist a b).factorization q : ℝ) - ((a + b).factorization q : ℝ) =
      ∑ l ∈ Finset.range T, vd_level q l a b := by
  by_cases hv : a.factorization q = b.factorization q
  · obtain ⟨hd, hs, hvd, hvs, heq⟩ := vd_equal_valuations hq ha hb hab hv
    have hdT := hvd.trans_le hTd
    have hsT := hvs.trans_le hTs
    rw [heq, vd_valuation_levels hq hd hdT, vd_valuation_levels hq hs hsT,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    simp [vd_level, hv]
  · simp [vd_level, hv, vd_unequal_valuations hq ha hb hab hv]

private lemma vd_defect_lower_of_depth (B : Finset ℕ)
    (hpos : ∀ b ∈ B, 0 < b) {q T : ℕ} (hq : q.Prime)
    (hdepth : ∀ z ∈ B.offDiag,
      (normDist z.1 z.2).factorization q ≤ T ∧
        (normSum z.1 z.2).factorization q ≤ T) :
    -(B.card : ℝ) * (T : ℝ) ≤ defect q B := by
  calc
    -(B.card : ℝ) * (T : ℝ) = ∑ l ∈ Finset.range T, -(B.card : ℝ) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ ∑ l ∈ Finset.range T, ∑ z ∈ B.offDiag, vd_level q l z.1 z.2 :=
      Finset.sum_le_sum (fun l _ => vd_level_lower B hq l)
    _ = defect q B := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hz
      exact (vd_pair_levels hq (hpos z.1 ha) (hpos z.2 hb) hab
        (hdepth z hz).1 (hdepth z hz).2).symm

/-- A positive finite set of pairwise height at most `R` has prime-valuation
    defect at least `-card(B) * log(2R) / log(q)`, in weighted form. -/
theorem defect_weight_lower (B : Finset ℕ) (R : ℝ) (q : ℕ)
    (hpos : ∀ b ∈ B, 0 < b) (hR : 1 ≤ R)
    (hheight : ∀ b ∈ B, ∀ c ∈ B, height b c ≤ R) (hq : q.Prime) :
    -(B.card : ℝ) * Real.log (2 * R) ≤ defect q B * Real.log q := by
  classical
  let depth : ℕ × ℕ → ℕ := fun z =>
    max ((normDist z.1 z.2).factorization q) ((normSum z.1 z.2).factorization q)
  let T := B.offDiag.sup depth
  have hdepth (z : ℕ × ℕ) (hz : z ∈ B.offDiag) :
      (normDist z.1 z.2).factorization q ≤ T ∧
        (normSum z.1 z.2).factorization q ≤ T := by
    have hzT : depth z ≤ T := Finset.le_sup (f := depth) hz
    exact ⟨(le_max_left _ _).trans hzT, (le_max_right _ _).trans hzT⟩
  have hlogR : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have hpairs (z : ℕ × ℕ) (hz : z ∈ B.offDiag) :
      (depth z : ℝ) * Real.log q ≤ Real.log (2 * R) := by
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hz
    obtain ⟨hd, hdR, hs, hsR⟩ :=
      vd_normalized_bounds (hpos z.1 ha) hab (hheight z.1 ha z.2 hb)
    have hwd := factorization_weight_le_log_bound q hd hdR
    have hws := factorization_weight_le_log_bound q hs hsR
    dsimp only [depth]
    rcases le_total ((normDist z.1 z.2).factorization q)
      ((normSum z.1 z.2).factorization q) with h | h
    · simpa only [max_eq_right h] using hws
    · simpa only [max_eq_left h] using hwd
  have hTlog : (T : ℝ) * Real.log q ≤ Real.log (2 * R) := by
    apply Finset.sup_induction
      (p := fun t : ℕ => (t : ℝ) * Real.log q ≤ Real.log (2 * R))
    · simpa using hlogR
    · intro a ha b hb
      rcases le_total a b with h | h
      · simpa only [sup_eq_right.mpr h] using hb
      · simpa only [sup_eq_left.mpr h] using ha
    · exact hpairs
  have hdefect := vd_defect_lower_of_depth B hpos hq hdepth
  have hmul := mul_le_mul_of_nonneg_left hTlog (Nat.cast_nonneg B.card : (0 : ℝ) ≤ _)
  calc
    -(B.card : ℝ) * Real.log (2 * R) ≤
        -((B.card : ℝ) * ((T : ℝ) * Real.log q)) := by linarith
    _ = (-(B.card : ℝ) * (T : ℝ)) * Real.log q := by ring
    _ ≤ defect q B * Real.log q :=
      mul_le_mul_of_nonneg_right hdefect (Real.log_natCast_nonneg q)

end Erdos126Proof
