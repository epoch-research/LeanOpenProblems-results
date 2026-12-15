import Submission.AvBase

/-!
# Averaging a product test over short dilations

Division by a fixed unit permutes the residue classes. With the numerator fixed
and invertible, division as a function of the denominator is an involution if
we send zero to zero. This gives cancellation in both variables.
-/

open Finset Real
noncomputable section

namespace Erdos5.Av

/-- The least nonnegative residue of `m / t` at a prime `p`, taking `1 / 0 = 0`. -/
def ratio (p t m : ℕ) : ℕ := ((m : ZMod p) * (t : ZMod p)⁻¹).val

theorem ratio_spec {p t : ℕ} (hp : p.Prime) (ht : ¬p∣t) (m : ℕ) :
    t * ratio p t m ≡ m [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (t : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp ht
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ratio, ZMod.natCast_zmod_val,
    mul_left_comm, mul_inv_cancel₀ h, mul_one]

def timed (U D : Finset ℕ) (T : ℕ) (z : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
    (∑ t ∈ Icc 1 T, if (md U).Coprime t then ∏ p ∈ D, z p (ratio p t m) else 0) / T

private lemma ratio_num_per (p t x y : ℕ) (h : x ≡ y [MOD p]) :
    ratio p t x = ratio p t y := by
  rw [ratio, ratio, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]

private lemma ratio_num_zero (p t x : ℕ) (h : p ∣ x) : ratio p t x = 0 := by
  rw [ratio, (ZMod.natCast_eq_zero_iff _ _).mpr h, zero_mul, ZMod.val_zero]

private lemma ratio_den_per (p m x y : ℕ) (h : x ≡ y [MOD p]) :
    ratio p x m = ratio p y m := by
  rw [ratio, ratio, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]

private lemma ratio_den_zero (p m x : ℕ) (h : p ∣ x) : ratio p x m = 0 := by
  rw [ratio, (ZMod.natCast_eq_zero_iff _ _).mpr h, ZMod.inv_zero, mul_zero, ZMod.val_zero]

private lemma ratio_num_sum {p t : ℕ} (hp : p.Prime) (ht : ¬p∣t) (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, x ≡ y [MOD p] → f x = f y) :
    ∑ x ∈ range p, f (ratio p t x) = ∑ x ∈ range p, f x := by
  have hc := hp.coprime_iff_not_dvd.mpr ht
  rw [← Sift.affine_sum hp.pos hc 0 (fun x => f (ratio p t x))
    (fun x y h => congrArg f (ratio_num_per p t x y h))]
  refine sum_congr rfl fun i _ => hf _ _ ?_
  rw [zero_add]
  exact Nat.ModEq.cancel_left_of_coprime hc (ratio_spec hp ht _)

private lemma ratio_den_sum {p m : ℕ} (hp : p.Prime) (hm : ¬p∣m) (f : ℕ → ℝ) :
    ∑ t ∈ range p, f (ratio p t m) = ∑ t ∈ range p, f t := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (m : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hm
  have hr (t) (_ : t ∈ range p) : ratio p t m ∈ range p := mem_range.mpr (ZMod.val_lt _)
  have hinv (t) (ht : t ∈ range p) : ratio p (ratio p t m) m = t := by
    rw [ratio, ratio, ZMod.natCast_zmod_val, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_div_cancel₀ h, ZMod.val_natCast_of_lt (mem_range.mp ht)]
  exact sum_nbij' (fun t => ratio p t m) (fun t => ratio p t m) hr hr hinv hinv (fun _ _ => rfl)

private lemma cop_md {D : Finset ℕ} (hd : Primes D) (x : ℕ) :
    (md D).Coprime x ↔ ∀ p ∈ D, ¬p ∣ x := by
  rw [md, Nat.coprime_prod_left_iff]
  exact ⟨fun h p hp => (hd p hp).coprime_iff_not_dvd.mp (h p hp),
    fun h p hp => (hd p hp).coprime_iff_not_dvd.mpr (h p hp)⟩

/-- Transport the local tests by zero-preserving permutations, then apply CRT. -/
private lemma profile {D : Finset ℕ} {z : ℕ → ℕ → ℝ} {C : ℝ} (hd : Primes D)
    (hper : ∀ p ∈ D, ∀ a b : ℕ, a ≡ b [MOD p] → z p a = z p b)
    (hzero : ∀ p ∈ D, ∀ a, p ∣ a → z p a = 0)
    (hmean : ∀ p ∈ D, ∑ x ∈ range p, z p x = 0)
    (hmass : ∀ p ∈ D, ∑ x ∈ range p, |z p x| ≤ C)
    (r : ℕ → ℕ → ℕ)
    (hr : ∀ p ∈ D, ∀ x y : ℕ, x ≡ y [MOD p] → r p x = r p y)
    (hr0 : ∀ p ∈ D, ∀ x, p ∣ x → r p x = 0)
    (hsum : ∀ p ∈ D, ∀ f : ℕ → ℝ, (∀ x y : ℕ, x ≡ y [MOD p] → f x = f y) →
      ∑ x ∈ range p, f (r p x) = ∑ x ∈ range p, f x) :
    Test D (fun x => ∏ p ∈ D, z p (r p x)) ∧
      ∑ x ∈ range (md D), |∏ p ∈ D, z p (r p x)| ≤ C^D.card := by
  constructor
  · constructor
    · exact Centered.base (fun p x => z p (r p x))
        (fun p hp x y h => congrArg (z p) (hr p hp x y h))
        (fun p hp => (hsum p hp _ (hper p hp)).trans (hmean p hp))
    · intro x hx
      rw [cop_md hd] at hx
      push Not at hx
      obtain ⟨p,hp,h⟩ := hx
      exact prod_eq_zero hp (by rw [hr0 p hp x h, hzero p hp 0 (dvd_zero _)])
  · simp_rw [abs_prod]
    rw [md, Sift.crt_sum hd (fun p x => |z p (r p x)|)
      (fun p hp x y h => by rw [hr p hp x y h]), ← prod_const]
    refine prod_le_prod (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) ?_
    intro p hp
    exact (hsum p hp (fun x => |z p x|) (fun x y h => congrArg abs (hper p hp x y h))).trans_le
      (hmass p hp)

private lemma average_test {D : Finset ℕ} {T : ℕ} {W : ℝ} (ht : 0 < T) (f : ℕ → ℕ → ℝ)
    (hf : ∀ t, Test D (f t) ∧ ∑ x ∈ range (md D), |f t x| ≤ W) :
    Test D (fun x => (∑ t ∈ Icc 1 T, f t x) / T) ∧
      ∑ x ∈ range (md D), |(∑ t ∈ Icc 1 T, f t x) / (T:ℝ)| ≤ W := by
  have ht' : (0 : ℝ) < T := by exact_mod_cast ht
  constructor
  · constructor
    · simp_rw [div_eq_inv_mul]
      exact (Centered.sum (Icc 1 T) (g := f) fun t _ => (hf t).1.center).scale _
    · intro x hx
      simp [(hf _).1.unit x hx]
  · simp only [abs_div, abs_of_pos ht', ← sum_div]
    apply (div_le_iff₀ ht').mpr
    refine (sum_le_sum (fun x _ => abs_sum_le_sum_abs (fun t => f t x) _)).trans ?_
    rw [sum_comm]
    refine (sum_le_sum (fun t _ => (hf t).2)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]

/-- Complete periods vanish, so only the mass of one period is needed. -/
private lemma affine_partial {q s : ℕ} (hq : 0 < q) (hs : q.Coprime s) (f : ℕ → ℝ)
    (hf : ∀ x y : ℕ, x ≡ y [MOD q] → f x = f y) (hz : ∑ i ∈ range q, f i = 0)
    {W : ℝ} (ha : ∑ i ∈ range q, |f i| ≤ W) (N : ℕ) :
    |∑ i ∈ range N, f (s + s*i)| ≤ W := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N ≤ q
    · refine (abs_sum_le_sum_abs ..).trans
        ((sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)).trans ?_)
      exact (Sift.affine_sum hq hs s (fun i => |f i|)
        (fun x y he => congrArg abs (hf x y he))).trans_le ha
    · have he : ∑ i ∈ range q, f (s + s*(N-q+i)) = 0 := by
        simp only [mul_add, ← add_assoc]
        exact (Sift.affine_sum hq hs (s + s*(N-q)) f hf).trans hz
      rw [← Nat.sub_add_cancel (le_of_not_ge h), sum_range_add, he, add_zero]
      exact ih (N-q) (by omega)

private lemma sum_multiples {s : ℕ} (hs : 0 < s) (T : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ Icc 1 T, if s ∣ t then f t else 0) = ∑ i ∈ range (T/s), f (s + s*i) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun i _ => s*(i+1)) ?_ ?_ ?_ ?_
  · intro i hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hs (Nat.succ_pos _), ?_⟩, dvd_mul_right ..⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hs).mp (mem_range.mp hi)
  · exact fun _ _ _ _ h => Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hs h)
  · intro t ht
    obtain ⟨h, i, rfl⟩ := mem_filter.mp ht
    cases i with
    | zero => simp at h
    | succ i =>
      refine ⟨i, mem_range.mpr ?_, rfl⟩
      exact (Nat.le_div_iff_mul_le hs).mpr (by rw [mul_comm]; exact (mem_Icc.mp h).2)
  · intro i _
    rw [Nat.mul_succ, add_comm]

private lemma multiple_bound {D V B : Finset ℕ} (hd : Primes D) (hne : D.Nonempty)
    (hv : Primes V) (hdis : Disjoint D V) (hb : B ∈ V.powerset) {W : ℝ} (hw : 0 ≤ W)
    (f : ℕ → ℝ) (hf : Centered D f) (ha : ∑ i ∈ range (md D), |f i| ≤ W) (T : ℕ) :
    |∑ t ∈ Icc 1 T, if md B ∣ t then f t else 0| ≤
      W * (∏ p ∈ B, 1 / Real.sqrt p) * Real.sqrt T := by
  have hB : Primes B := fun p hp => hv p (mem_powerset.mp hb hp)
  have hs : (md D).Coprime (md B) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
    refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    exact (Nat.coprime_primes (hd p hp) (hB q hq)).mpr
      (by rintro rfl; exact disjoint_left.mp hdis hp (mem_powerset.mp hb hq))
  have hpos := hB.pos
  rw [sum_multiples hpos]
  by_cases h : md B ≤ T
  · refine (affine_partial hd.pos hs f hf.per (hf.mean hd hne) ha _).trans ?_
    have he : (∏ p ∈ B, 1 / Real.sqrt p) = 1 / Real.sqrt (md B) := by
      rw [prod_div_distrib, prod_const_one, md, Nat.cast_prod,
        Real.sqrt_prod B (fun _ _ => Nat.cast_nonneg _)]
    rw [he, mul_assoc, one_div, ← div_eq_inv_mul]
    apply le_mul_of_one_le_right hw
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt (md B)), one_mul]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr h)
  · rw [Nat.div_eq_of_lt (not_le.mp h), range_zero, sum_empty, abs_zero]
    positivity

private lemma cop_expand {V : Finset ℕ} (hv : Primes V) (t : ℕ) (x : ℝ) :
    (if (md V).Coprime t then x else 0) =
      ∑ B ∈ V.powerset, (-1:ℝ)^B.card * (if md B ∣ t then x else 0) := by
  let g (p : ℕ) : ℝ := if p ∣ t then -1 else 0
  have hg (p) : 1 + g p = if ¬p ∣ t then 1 else 0 := by
    by_cases h : p ∣ t <;> simp [g, h]
  calc
    _ = (∏ p ∈ V, (1 + g p)) * x := by
      simp only [hg, prod_ite_zero, prod_const_one, cop_md hv, ite_mul, one_mul, zero_mul]
    _ = _ := by
      rw [prod_one_add, sum_mul]
      refine sum_congr rfl fun B hb => ?_
      have he : (∀ p ∈ B, p ∣ t) ↔ md B ∣ t :=
        ⟨prod_primes_dvd _ (fun p hp => (hv p (mem_powerset.mp hb hp)).prime),
          fun h _ hp => (dvd_prod_of_mem _ hp).trans h⟩
      simp only [g, prod_ite_zero, he, prod_const, ite_mul, mul_ite, mul_zero, zero_mul]

private lemma unit_reduce {D U : Finset ℕ} (hu : Primes U) (hd : D ⊆ U)
    {f : ℕ → ℝ} (hf : Test D f) (t : ℕ) :
    (if (md U).Coprime t then f t else 0) = (if (md (U \ D)).Coprime t then f t else 0) := by
  have hD : Primes D := fun p hp => hu p (hd hp)
  have hv : Primes (U \ D) := fun p hp => hu p (mem_sdiff.mp hp).1
  by_cases hU : (md U).Coprime t
  · have hV := (cop_md hv t).mpr (fun p hp => (cop_md hu t).mp hU p (mem_sdiff.mp hp).1)
    rw [if_pos hU, if_pos hV]
  · rw [if_neg hU]
    split
    · rename_i hV
      refine (hf.unit t fun h => hU ((cop_md hu t).mpr ?_)).symm
      intro p hp
      by_cases h' : p ∈ D
      · exact (cop_md hD t).mp h p h'
      · exact (cop_md hv t).mp hV p (mem_sdiff.mpr ⟨hp,h'⟩)
    · rfl

private lemma sieve_bound {V : Finset ℕ} (hv : Primes V) {T : ℕ} (ht : 0 < T)
    {W : ℝ} (f : ℕ → ℝ)
    (h : ∀ B ∈ V.powerset, |∑ t ∈ Icc 1 T, if md B ∣ t then f t else 0| ≤
      W * (∏ p ∈ B, 1 / Real.sqrt p) * Real.sqrt T) :
    |(∑ t ∈ Icc 1 T, if (md V).Coprime t then f t else 0) / (T:ℝ)| * Real.sqrt T ≤
      W * ∏ p ∈ V, (1 + 1 / Real.sqrt p) := by
  have ht' : (0:ℝ) < T := by exact_mod_cast ht
  rw [← mul_le_mul_iff_left₀ (Real.sqrt_pos.2 ht'), mul_assoc, Real.mul_self_sqrt ht'.le,
    abs_div, abs_of_pos ht', div_mul_cancel₀ _ ht'.ne', prod_one_add, mul_sum, sum_mul]
  simp_rw [cop_expand hv]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun B hb => ?_)
  rw [← mul_sum, abs_mul, abs_neg_one_pow, one_mul]
  exact h B hb

/-- The average is still a test, with a bound on both its total mass and
its maximum size. Each prime in `U` outside `D` costs a sieve factor. -/
theorem time_bounds {U D : Finset ℕ} {T : ℕ} {z : ℕ → ℕ → ℝ} {C : ℝ} (ht : 0 < T) (hc : 0 ≤ C)
    (hu : Primes U) (hd : D ⊆ U) (hne : D.Nonempty)
    (hper : ∀ p ∈ D, ∀ a b : ℕ, a ≡ b [MOD p] → z p a = z p b)
    (hzero : ∀ p ∈ D, ∀ a, p ∣ a → z p a = 0)
    (hmean : ∀ p ∈ D, ∑ x ∈ range p, z p x = 0)
    (hmass : ∀ p ∈ D, ∑ x ∈ range p, |z p x| ≤ C) :
    Test D (timed U D T z) ∧ (∑ m ∈ range (md D), |timed U D T z m|) ≤ C^D.card ∧
      ∀ m, |timed U D T z m| * Real.sqrt T ≤ C^D.card * ∏ p ∈ U \ D, (1 + 1 / Real.sqrt p) := by
  have hD : Primes D := fun p hp => hu p (hd hp)
  have hw := pow_nonneg hc D.card
  have prof := profile hD hper hzero hmean hmass
  -- For each allowed time, division acts on the numerator by a permutation.
  let F (t m : ℕ) := if (md U).Coprime t then ∏ p ∈ D, z p (ratio p t m) else 0
  have hslices (t : ℕ) : Test D (F t) ∧ ∑ x ∈ range (md D), |F t x| ≤ C^D.card := by
    by_cases h : (md U).Coprime t
    · simp only [F, if_pos h]
      exact prof (fun p x => ratio p t x) (fun p _ => ratio_num_per p t)
        (fun p _ => ratio_num_zero p t)
        (fun p hp => ratio_num_sum (hD p hp) ((cop_md hu t).mp h p (hd hp)))
    · simp only [F, if_neg h, abs_zero, sum_const_zero]
      exact ⟨⟨Centered.zero, fun _ _ => rfl⟩, hw⟩
  obtain ⟨hTest, hL⟩ := average_test ht F hslices
  refine ⟨hTest, hL, fun m => ?_⟩
  by_cases hm : (md D).Coprime m
  · -- With a unit numerator fixed, the denominator profile is itself a test.
    let f (t : ℕ) := ∏ p ∈ D, z p (ratio p t m)
    obtain ⟨hf, ha⟩ : Test D f ∧ ∑ t ∈ range (md D), |f t| ≤ C^D.card :=
      prof (fun p t => ratio p t m) (fun p _ => ratio_den_per p m)
        (fun p _ => ratio_den_zero p m)
        (fun p hp g _ => ratio_den_sum (hD p hp) ((cop_md hD m).mp hm p hp) g)
    have hv : Primes (U \ D) := fun p hp => hu p (mem_sdiff.mp hp).1
    change |(∑ t ∈ Icc 1 T, if (md U).Coprime t then f t else 0) / (T:ℝ)| * _ ≤ _
    simp_rw [unit_reduce hu hd hf]
    exact sieve_bound hv ht f fun _ hb => multiple_bound hD hne hv disjoint_sdiff hb hw f hf.center ha T
  · have hz : timed U D T z m = 0 := hTest.unit m hm
    rw [hz, abs_zero, zero_mul]
    positivity

end Erdos5.Av
