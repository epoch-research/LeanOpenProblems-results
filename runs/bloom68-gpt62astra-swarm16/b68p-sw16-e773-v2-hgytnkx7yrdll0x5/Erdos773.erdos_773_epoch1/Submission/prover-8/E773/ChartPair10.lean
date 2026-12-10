import Submission.E773.ChartData10
import Submission.E773.GuardSumSquare10

/-! # Two-slot marginal of the primitive signed chart

The arithmetic count is for actual four-root supports, without a host. To
pass back to records we use primitivity exactly once, to recover a record
from its ordered signed output. -/

namespace Erdos773.SignedChart
open Finset Filter

/-- The full ordered signed tuple determines the primitive parameters. -/
theorem eq_of_out_eq {N : ℕ} {p q : Record} (hp : Primitive p) (hq : Primitive q)
    (hs : Star N p) (h : out p = out q) : p = q := by
  have hu0 : p.u ≠ 0 := by
    intro hz
    apply (by decide : (0 : Fin 4) ≠ 1)
    apply hs.2
    simp [out, hz]
  have h₀ : (p.m:ℤ)*p.u + p.n*p.v = (q.m:ℤ)*q.u + q.n*q.v := congrFun h 0
  have h₁ : (p.m:ℤ)*p.u - p.n*p.v = (q.m:ℤ)*q.u - q.n*q.v := congrFun h 1
  have h₂ : (p.n:ℤ)*p.u + p.m*p.v = (q.n:ℤ)*q.u + q.m*q.v := congrFun h 2
  have h₃ : (p.n:ℤ)*p.u - p.m*p.v = (q.n:ℤ)*q.u - q.m*q.v := congrFun h 3
  have hm' : (p.m:ℤ)*p.u = q.m*q.u := by linarith only [h₀, h₁]
  have hn' : (p.n:ℤ)*p.u = q.n*q.u := by linarith only [h₂, h₃]
  have hn'' : (p.n:ℤ)*p.v = q.n*q.v := by linarith only [h₀, h₁]
  have hmU : p.m*p.u.natAbs = q.m*q.u.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hm'
  have hnU : p.n*p.u.natAbs = q.n*q.u.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hn'
  have hU : p.u.natAbs = q.u.natAbs := by
    simpa [Nat.gcd_mul_right, hp.2.2.gcd_eq_one, hq.2.2.gcd_eq_one] using
      congrArg₂ Nat.gcd hmU hnU
  rw [← hU] at hmU hnU
  have hU0 := mt Int.natAbs_eq_zero.mp hu0
  have hm := mul_right_cancel₀ hU0 hmU
  have hn := mul_right_cancel₀ hU0 hnU
  rw [← hm] at hm'
  rw [← hn] at hn''
  have hu := mul_left_cancel₀ (show (p.m : ℤ) ≠ 0 by exact_mod_cast hp.1.ne') hm'
  have hv := mul_left_cancel₀ (show (p.n : ℤ) ≠ 0 by exact_mod_cast hp.2.1.ne') hn''
  cases p; cases q
  exact (Record.mk.injEq ..).mpr ⟨hm, hn, hu, hv⟩

private lemma root_mem_support (p : Record) (i : Fin 4) : (out p i).natAbs ∈ support p :=
  mem_image_of_mem _ (mem_univ i)

/-- Each support supplies at most eight allowed signed entries per slot. -/
lemma card_le_mul_card_support {N : ℕ} (P : Finset Record)
    (hP : ∀ p ∈ P, Primitive p ∧ Star N p) : P.card ≤ 4096 * (P.image support).card := by
  classical
  apply card_le_mul_card_image
  intro e he
  obtain ⟨w, _, rfl⟩ := mem_image.mp he
  let plus := (support w).image (fun n : ℕ ↦ (n : ℤ))
  let minus := (support w).image (fun n : ℕ ↦ -(n : ℤ))
  let A := plus ∪ minus
  have h4 : (support w).card ≤ 4 := calc
    _ ≤ (univ : Finset (Fin 4)).card := card_image_le (s := univ) (f := fun i ↦ (out w i).natAbs)
    _ = 4 := by simp
  have hplus : plus.card ≤ (support w).card := card_image_le
  have hminus : minus.card ≤ (support w).card := card_image_le
  have h8 : A.card ≤ 8 := (card_union_le plus minus).trans
    (Nat.add_le_add (hplus.trans h4) (hminus.trans h4))
  calc
    _ ≤ (Fintype.piFinset fun _ : Fin 4 ↦ A).card := by
      apply card_le_card_of_injOn out
      · intro p hp
        apply Fintype.mem_piFinset.mpr
        intro i
        have hi : (out p i).natAbs ∈ support w := (mem_filter.mp hp).2 ▸ root_mem_support p i
        rcases Int.natAbs_eq (out p i) with h | h
        · exact mem_union_left _ (mem_image.mpr ⟨_, hi, h.symm⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨_, hi, h.symm⟩)
      · intro p hp q hq h
        have hp' := hP p (mem_filter.mp hp).1
        exact eq_of_out_eq hp'.1 (hP q (mem_filter.mp hq).1).1 hp'.2 h
    _ = A.card ^ 4 := Fintype.card_piFinset_const _ _
    _ ≤ 8 ^ 4 := Nat.pow_le_pow_left h8 4

-- The sum/difference cover is adapted from GuardCodeg10; it uses no host.
private def sumPairs (N s : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun p ↦ p.1 ^ 2 + p.2 ^ 2 = s

private def diffPairs (N d : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun p ↦ p.1 ^ 2 + d = p.2 ^ 2

/-- The sum of the two roots determines the complementary factor (their
positive difference) and hence determines the ordered pair. -/
private lemma card_diffPairs_le (N d : ℕ) (hd : 0 < d) :
    (diffPairs N d).card ≤ d.divisors.card := by
  have factor {p : ℕ × ℕ} (hp : p ∈ diffPairs N d) :
      (p.2 + p.1) * (p.2 - p.1) = d := by
    rw [← sq_tsub_sq, ← (mem_filter.mp hp).2, Nat.add_sub_cancel_left]
  have pos {p : ℕ × ℕ} (hp : p ∈ diffPairs N d) :
      0 < p.2 + p.1 ∧ 0 < p.2 - p.1 := by
    have hprod : 0 < (p.2 + p.1) * (p.2 - p.1) := (factor hp).symm ▸ hd
    exact ⟨pos_of_mul_pos_left hprod (Nat.zero_le _), pos_of_mul_pos_right hprod (Nat.zero_le _)⟩
  apply card_le_card_of_injOn (fun p : ℕ × ℕ ↦ p.2 + p.1)
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2 - p.1, (factor hp).symm⟩, hd.ne'⟩
  · intro p hp q hq heq
    change p.2 + p.1 = q.2 + q.1 at heq
    have hf := factor hp
    rw [heq] at hf
    have hdiff := Nat.eq_of_mul_eq_mul_left (pos hq).1 (hf.trans (factor hq).symm)
    have hp' := (pos hp).2
    have hq' := (pos hq).2
    exact Prod.ext (by omega) (by omega)

/-- Uniform in the box and in both targets: the two fibers together still have
subpower size in the larger target. -/
private lemma pair_count_bound (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ N s d : ℕ, s ≠ 0 → 0 < d → d ≤ s →
      ((sumPairs N s).card : ℝ) + (diffPairs N d).card ≤ C * (s : ℝ) ^ r := by
  obtain ⟨Cs, hCs, hsums⟩ := LongRows.RepBound.sum_squares_rep_bound r hr
  obtain ⟨Cd, hCd, hdiv⟩ := LongRows.RepBound.divisor_bound r hr
  refine ⟨Cs + Cd, add_pos hCs hCd, fun N s d hs hd hds ↦ ?_⟩
  have hdiff : ((diffPairs N d).card : ℝ) ≤ Cd * (s : ℝ) ^ r := calc
    _ ≤ (d.divisors.card : ℝ) := by exact_mod_cast card_diffPairs_le N d hd
    _ ≤ Cd * (d : ℝ) ^ r := hdiv d
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg d) (Nat.cast_le.mpr hds) hr.le) hCd.le
  rw [add_mul]
  exact add_le_add (hsums N s hs) hdiff

private def Trade (e : Finset ℕ) : Prop :=
  ∃ a b c d : ℕ, e = {a, b, c, d} ∧ a^2 + b^2 = c^2 + d^2

private lemma support_trade (p : Record) : Trade (support p) := by
  let f (i : Fin 4) := (out p i).natAbs
  refine ⟨f 0, f 3, f 1, f 2, ?_, ?_⟩
  · rw [support, show (univ : Finset (Fin 4)) = {0, 3, 1, 2} by decide]
    simp [f]
  · apply Int.ofNat_inj.mp
    push_cast
    simp only [f, Int.natAbs_pow_two]
    dsimp [out]
    ring

private lemma support_subset {p : Record} {N : ℕ} (hp : Star N p) : support p ⊆ Icc 1 N := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  exact hp.1 i

private lemma present_at {e : Finset ℕ} {a : ℕ} (he : Trade e) (ha : a ∈ e) :
    ∃ t c d : ℕ, e = {a, t, c, d} ∧ a^2 + t^2 = c^2 + d^2 := by
  obtain ⟨w, x, y, z, rfl, h⟩ := he
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with ha | ha | ha | ha <;> subst a
  · exact ⟨x, y, z, rfl, h⟩
  · exact ⟨w, y, z, insert_comm .., by omega⟩
  · refine ⟨z, w, x, ?_, h.symm⟩
    ext n; simp [or_comm, or_left_comm]
  · refine ⟨y, w, x, ?_, by omega⟩
    ext n; simp [or_comm, or_left_comm]

private def quartet (a b : ℕ) (p : ℕ × ℕ) : Finset ℕ := {a, b, p.1, p.2}

/-- Place `a` first in the trade. If `b` is its partner, the remaining pair
has a prescribed sum of squares; on the opposite side it gives the prescribed
positive difference, in the suitable order. No canonical ordering of an edge
is needed, since we cover by an image. -/
private lemma mem_support_cover {e : Finset ℕ} {N a b : ℕ} (hab : a < b)
    (hbox : e ⊆ Icc 1 N) (he : Trade e) (ha : a ∈ e) (hb : b ∈ e) :
    e ∈ (sumPairs N (a^2 + b^2) ∪ diffPairs N (b^2 - a^2)).image (quartet a b) := by
  obtain ⟨t, c, d, rfl, htrade⟩ := present_at he ha
  have ht := hbox (show t ∈ ({a, t, c, d} : Finset ℕ) by simp)
  have hc := hbox (show c ∈ ({a, t, c, d} : Finset ℕ) by simp)
  have hd := hbox (show d ∈ ({a, t, c, d} : Finset ℕ) by simp)
  have hsq := Nat.pow_le_pow_left hab.le 2
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with hb | hb | hb | hb
  · omega
  · subst t
    exact mem_image.mpr ⟨(c, d), mem_union_left _ (mem_filter.mpr
      ⟨mk_mem_product hc hd, htrade.symm⟩), rfl⟩
  · subst c
    refine mem_image.mpr ⟨(d, t), mem_union_right _ (mem_filter.mpr ⟨mk_mem_product hd ht, ?_⟩), ?_⟩
    · change d^2 + (b^2 - a^2) = t^2
      omega
    · ext n; simp [quartet, or_comm, or_left_comm]
  · subst d
    refine mem_image.mpr ⟨(c, t), mem_union_right _ (mem_filter.mpr ⟨mk_mem_product hc ht, ?_⟩), ?_⟩
    · change c^2 + (b^2 - a^2) = t^2
      omega
    · ext n; simp [quartet, or_comm, or_left_comm]

private lemma card_le_pairs {N a b : ℕ} (hab : a < b) (P : Finset Record)
    (hP : ∀ p ∈ P, Primitive p ∧ Star N p) (hmem : ∀ p ∈ P, a ∈ support p ∧ b ∈ support p) :
    P.card ≤ 4096 * ((sumPairs N (a^2 + b^2)).card + (diffPairs N (b^2 - a^2)).card) := by
  refine (card_le_mul_card_support P hP).trans (Nat.mul_le_mul_left _ ?_)
  have hsub : P.image support ⊆
      (sumPairs N (a^2 + b^2) ∪ diffPairs N (b^2 - a^2)).image (quartet a b) := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact mem_support_cover hab (support_subset (hP p hp).2) (support_trade p) (hmem p hp).1 (hmem p hp).2
  exact (card_le_card hsub).trans (card_image_le.trans (card_union_le ..))

private lemma eventually_targets (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s d : ℕ, s ≠ 0 → 0 < d → d ≤ s → s ≤ 2*N^2 →
      4096 * (((sumPairs N s).card : ℝ) + (diffPairs N d).card) ≤ (N : ℝ)^ε := by
  obtain ⟨C, hC, hbound⟩ := pair_count_bound (ε/4) (by positivity)
  have htop : Tendsto (fun N : ℕ ↦ (N : ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ), htop.eventually_ge_atTop (4096*C*(2:ℝ)^(ε/4))]
    with N hN hlarge
  intro s d hs hd hds hsq
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hscale : (2*(N : ℝ)^2)^(ε/4) = (2 : ℝ)^(ε/4) * (N : ℝ)^(ε/2) := by
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast_mul hN0.le 2]
    congr 2; push_cast; ring
  calc
    _ ≤ 4096 * (C * (s : ℝ)^(ε/4)) := mul_le_mul_of_nonneg_left (hbound N s d hs hd hds) (by norm_num)
    _ ≤ 4096 * (C * (2*(N : ℝ)^2)^(ε/4)) := by
      gcongr
      exact_mod_cast hsq
    _ = (4096*C*(2 : ℝ)^(ε/4)) * (N : ℝ)^(ε/2) := by rw [hscale]; ring
    _ ≤ (N : ℝ)^(ε/2) * (N : ℝ)^(ε/2) := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

/-- Uniform subpower bound for two distinct slots and any two prescribed signed values. -/
theorem pair_marginal (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in Filter.atTop,
    ∀ (P : Finset Record), (∀ p ∈ P, Primitive p ∧ Star N p) →
    ∀ i j : Fin 4, i ≠ j → ∀ a b : ℤ,
      (((P.filter (fun p ↦ out p i = a ∧ out p j = b)).card : ℝ) ≤ (N : ℝ)^ε) := by
  filter_upwards [eventually_targets ε hε] with N hN
  intro P hP i j hij a b
  let Q := P.filter (fun p ↦ out p i = a ∧ out p j = b)
  change (Q.card : ℝ) ≤ _
  rcases Q.eq_empty_or_nonempty with h0 | ⟨w, hw⟩
  · rw [h0, card_empty, Nat.cast_zero]; positivity
  have hQ (p) (hp : p ∈ Q) := hP p (mem_filter.mp hp).1
  have hvals (p) (hp : p ∈ Q) : out p i = a ∧ out p j = b := (mem_filter.mp hp).2
  have hmem (p) (hp : p ∈ Q) : a.natAbs ∈ support p ∧ b.natAbs ∈ support p := by
    rw [← (hvals p hp).1, ← (hvals p hp).2]
    exact ⟨root_mem_support .., root_mem_support ..⟩
  have hne : a.natAbs ≠ b.natAbs := fun he ↦ hij ((hQ w hw).2.2
    (by simpa only [(hvals w hw).1, (hvals w hw).2] using he))
  have ordered {x y : ℕ} (hxy : x < y) (hmem' : ∀ p ∈ Q, x ∈ support p ∧ y ∈ support p) :
      (Q.card : ℝ) ≤ (N : ℝ)^ε := by
    have hyN := (mem_Icc.mp (support_subset (hQ w hw).2 (hmem' w hw).2)).2
    have hy2 := Nat.pow_le_pow_left hyN 2
    have hxy2 := Nat.pow_lt_pow_left hxy (by decide : 2 ≠ 0)
    refine le_trans ?_ (hN (x^2 + y^2) (y^2 - x^2) (by omega) (by omega) (by omega) (by omega))
    exact_mod_cast card_le_pairs hxy Q hQ hmem'
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered h hmem
  · exact ordered h (fun p hp ↦ (hmem p hp).symm)

end Erdos773.SignedChart
