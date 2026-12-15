import Submission.FIInterfaces
import Submission.PairCountSoft

/-! # Arithmetic of the Pythagorean coefficients in Fourier extraction -/
noncomputable section
open Filter Finset
namespace E773.FI

/-! ## Sizes and common divisors -/

private theorem shell_sizes {r : ℕ} {p : ZZ} (hp : p ∈ shell r) :
    r^2 ≤ (pyU p).natAbs ∧ (pyU p).natAbs ≤ 8*r^2 ∧
    (pyV p).natAbs ≤ 8*r^2 ∧ (pyW p).natAbs ≤ 8*r^2 := by
  obtain ⟨hl, hh⟩ := mem_shell.mp hp
  obtain ⟨hc, hd⟩ := max_le_iff.mp hh.le
  have he : (pyU p).natAbs = p.1.natAbs^2 + p.2.natAbs^2 := by
    rw [pyU, Int.natAbs_add_of_nonneg (sq_nonneg _) (sq_nonneg _),
      Int.natAbs_pow, Int.natAbs_pow]
  have hub : p.1.natAbs^2 + p.2.natAbs^2 ≤ 8*r^2 := by
    exact (Nat.add_le_add (Nat.pow_le_pow_left hc 2) (Nat.pow_le_pow_left hd 2)).trans_eq
      (by ring)
  rw [he]
  refine ⟨?_, hub, ?_, ?_⟩
  · rcases le_max_iff.mp hl with h | h
    · exact (Nat.pow_le_pow_left h 2).trans (Nat.le_add_right _ _)
    · exact (Nat.pow_le_pow_left h 2).trans (Nat.le_add_left _ _)
  · apply (Int.natAbs_sub_le _ _).trans
    rwa [Int.natAbs_pow, Int.natAbs_pow]
  · rw [pyW, Int.natAbs_mul, Int.natAbs_mul]
    change 2 * p.1.natAbs * p.2.natAbs ≤ _
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) hd).trans_eq (by ring)

/-- A divisor of two coefficients divides the third by the Pythagorean
identity. The sum and difference of the first two then control the divisor. -/
private theorem pair_gcd {p : ZZ} {K : ℕ} (hg : p.1.gcd p.2 ≤ K) (hw : pyW p ≠ 0) :
    (pyU p).gcd (pyV p) ≤ 2*K^2 ∧ (pyU p).gcd (pyW p) ≤ 2*K^2 ∧
    (pyV p).gcd (pyW p) ≤ 2*K^2 := by
  have hg₀ : 0 < p.1.gcd p.2 :=
    Int.gcd_pos_of_ne_zero_right p.1 (right_ne_zero_of_mul hw)
  have bound (d : ℕ) (hu : (d:ℤ) ∣ pyU p) (hv : (d:ℤ) ∣ pyV p) : d ≤ 2*K^2 := by
    have hd := Int.dvd_gcd (dvd_add hu hv) (dvd_sub hu hv)
    rw [show pyU p + pyV p = 2 * p.1^2 by unfold pyU pyV; ring,
      show pyU p - pyV p = 2 * p.2^2 by unfold pyU pyV; ring,
      Int.gcd_mul_left, Int.pow_gcd_pow] at hd
    exact (Nat.le_of_dvd (by positivity : 0 < 2*(p.1.gcd p.2)^2) hd).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hg 2))
  refine ⟨bound _ (Int.gcd_dvd_left ..) (Int.gcd_dvd_right ..),
    bound _ (Int.gcd_dvd_left ..) ?_, bound _ ?_ (Int.gcd_dvd_left ..)⟩
  · apply (Int.pow_dvd_pow_iff (n := 2) (by decide)).mp
    rw [show pyV p ^ 2 = pyU p ^ 2 - pyW p ^ 2 by unfold pyU pyV pyW; ring]
    exact dvd_sub (pow_dvd_pow_of_dvd (Int.gcd_dvd_left ..) _)
      (pow_dvd_pow_of_dvd (Int.gcd_dvd_right ..) _)
  · apply (Int.pow_dvd_pow_iff (n := 2) (by decide)).mp
    rw [show pyU p ^ 2 = pyV p ^ 2 + pyW p ^ 2 by unfold pyU pyV pyW; ring]
    exact dvd_add (pow_dvd_pow_of_dvd (Int.gcd_dvd_left ..) _)
      (pow_dvd_pow_of_dvd (Int.gcd_dvd_right ..) _)

/-- Uniform sizes of the three coefficients, periods and pairwise gcds. -/
theorem good_sizes : GoodSizes := by
  rintro r K p hr ⟨hp, hg, hv, hw⟩
  obtain ⟨hu, hub, hvb, hwb⟩ := shell_sizes hp
  rw [← Int.natCast_natAbs] at hv hw
  have hv' : r^2 ≤ K * (pyV p).natAbs := by exact_mod_cast hv
  have hw' : r^2 ≤ K * (pyW p).natAbs := by exact_mod_cast hw
  have hr₂ : 0 < r^2 := pow_pos (by omega) _
  have hk : 0 < K := Nat.pos_of_mul_pos_right (hr₂.trans_le hv')
  have hv₀ : pyV p ≠ 0 := Int.natAbs_pos.mp (Nat.pos_of_mul_pos_left (hr₂.trans_le hv'))
  have hw₀ : pyW p ≠ 0 := Int.natAbs_pos.mp (Nat.pos_of_mul_pos_left (hr₂.trans_le hw'))
  obtain ⟨huv, huw, hvw⟩ := pair_gcd hg hw₀
  have hm {a b : ℕ} (ha : a ≤ 8*r^2) (hb : b ≤ 8*r^2) : a*b ≤ 64*(r^2)^2 :=
    (Nat.mul_le_mul ha hb).trans_eq (by ring)
  refine ⟨hk, Int.natAbs_pos.mp (hr₂.trans_le hu), hv₀, hw₀,
    hu.trans (Nat.le_mul_of_pos_left _ hk), hv', hw', ?_, huv, huw, hvw,
    hm hvb hwb, hm hub hwb, hm hub hvb⟩
  calc
    scaleLen p ≤ 64*(r^2)^2 * (8*r^2) := Nat.mul_le_mul (hm hub hvb) hwb
    _ = 512 * r^6 := by ring
    _ ≤ r * r^6 := Nat.mul_le_mul_right _ (by omega)
    _ = r^7 := by ring

/-! ## Counting a denominator by a large divisor of one coefficient -/

private theorem count_cover {ι : Type} (s : Finset ι) (f : ι → Finset ZZ)
    {t : Finset ZZ} {B : ℝ} (ht : ∀ p ∈ t, ∃ i ∈ s, p ∈ f i)
    (hf : ∀ i ∈ s, ((f i).card : ℝ) ≤ B) : (t.card : ℝ) ≤ s.card * B := by
  have hs : t ⊆ s.biUnion f := fun p hp => mem_biUnion.mpr (ht p hp)
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul s (fun i => ((f i).card : ℝ)) B hf

private def atValue (r : ℕ) (n : ℤ) : Finset ZZ :=
  ((shell r).filter fun p => pyU p = n) ∪
    (((shell r).filter fun p => pyV p = n) ∪ ((shell r).filter fun p => pyW p = n))

/-- For the product coefficient, use the injection `(c,d) ↦ (c,2d)`
to reduce to the ordinary product representation bound. -/
private theorem value_count (r : ℕ) (n : ℤ) {A : ℝ}
    (hrep : ∀ S : Finset ZZ,
      ((∀ p ∈ S, p.1 * p.2 = n) ∨ (∀ p ∈ S, p.1^2 + p.2^2 = n) ∨
        (∀ p ∈ S, p.1^2 - p.2^2 = n)) → (S.card : ℝ) ≤ A) :
    ((atValue r n).card : ℝ) ≤ 3 * A := by
  let F (f : ZZ → ℤ) := (shell r).filter fun p => f p = n
  have hu : ((F pyU).card : ℝ) ≤ A := hrep _ (.inr (.inl fun _ h => (mem_filter.mp h).2))
  have hv : ((F pyV).card : ℝ) ≤ A := hrep _ (.inr (.inr fun _ h => (mem_filter.mp h).2))
  have hw : ((F pyW).card : ℝ) ≤ A := by
    let e : ZZ → ZZ := fun p => (p.1, 2 * p.2)
    have he : Function.Injective e := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      simp only [e, Prod.mk.injEq] at h ⊢
      exact ⟨h.1, mul_left_cancel₀ (by norm_num) h.2⟩
    rw [← card_image_of_injective _ he]
    apply hrep
    left
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    rw [← (mem_filter.mp hx).2]
    dsimp only [e, pyW]; ring
  have h : (atValue r n).card ≤ (F pyU).card + ((F pyV).card + (F pyW).card) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_add, Nat.cast_add]
  exact (add_le_add hu (add_le_add hv hw)).trans_eq (by ring)

private def atMultiple (r K k : ℕ) : Finset ZZ :=
  (shell r).filter fun p => Good r K p ∧
    (k ∣ (pyU p).natAbs ∨ k ∣ (pyV p).natAbs ∨ k ∣ (pyW p).natAbs)

/-- Enumerate signed, nonzero quotients. This saves a full factor `k`
even when `k` is comparable to, or larger than, the coefficient range. -/
private theorem multiple_count {r K k : ℕ} {A : ℝ} (hr : 1024 ≤ r) (hk : 0 < k)
    (hA : 0 ≤ A) (hval : ∀ n : ℤ, n ≠ 0 → n.natAbs ≤ r^3 → ((atValue r n).card : ℝ) ≤ 3*A) :
    ((atMultiple r K k).card : ℝ) ≤ 48*A * (k:ℝ)⁻¹ * (r^2 : ℕ) := by
  let Z := (bs (8*r^2/k)).erase 0
  have hcover : ∀ p ∈ atMultiple r K k, ∃ z ∈ Z, p ∈ atValue r (k*z) := by
    intro p hp
    obtain ⟨hs, hg, hd⟩ := mem_filter.mp hp
    obtain ⟨-, hu, hv, hw, -⟩ := good_sizes r K p hr hg
    obtain ⟨-, hu', hv', hw'⟩ := shell_sizes hs
    have step (n : ℤ) (hn : n ≠ 0) (hb : n.natAbs ≤ 8*r^2) (hd : k ∣ n.natAbs)
        (he : pyU p = n ∨ pyV p = n ∨ pyW p = n) :
        ∃ z ∈ Z, p ∈ atValue r (k*z) := by
      obtain ⟨z, rfl⟩ := Int.natCast_dvd.mpr hd
      refine ⟨z, mem_erase.mpr ⟨right_ne_zero_of_mul hn, mem_bs.mpr ?_⟩, ?_⟩
      · rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at hb
        exact (Nat.le_div_iff_mul_le hk).mpr hb
      · simpa only [atValue, mem_union, mem_filter, hs, true_and] using he
    rcases hd with hd | hd | hd
    · exact step _ hu hu' hd (.inl rfl)
    · exact step _ hv hv' hd (.inr (.inl rfl))
    · exact step _ hw hw' hd (.inr (.inr rfl))
  have hbound (z : ℤ) (hz : z ∈ Z) : ((atValue r (k*z)).card : ℝ) ≤ 3*A := by
    obtain ⟨hz₀, hz'⟩ := mem_erase.mp hz
    apply hval _ (mul_ne_zero (Int.natCast_ne_zero.mpr hk.ne') hz₀)
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    exact ((Nat.le_div_iff_mul_le hk).mp (mem_bs.mp hz')).trans
      ((Nat.mul_le_mul_right (r^2) (by omega : 8 ≤ r)).trans_eq (by ring))
  have hz : Z.card = 2 * (8*r^2/k) := by
    rw [card_erase_of_mem (zero_mem_bs _), card_bs, Nat.add_sub_cancel]
  calc
    ((atMultiple r K k).card : ℝ) ≤ Z.card * (3*A) :=
      count_cover Z (fun z => atValue r (k*z)) hcover hbound
    _ = 2 * ((8*r^2/k : ℕ) : ℝ) * (3*A) := by rw [hz, Nat.cast_mul, Nat.cast_ofNat]
    _ ≤ 2 * (((8*r^2 : ℕ) : ℝ) / k) * (3*A) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)) (by positivity)
    _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]; ring

private def bigDivs (q : ℕ) : Finset ℕ := q.divisors.filter fun k => q ≤ k^3

/-- Split `q` into three divisors and take the largest. -/
private theorem large_divisor {q u v w : ℕ} (hq : q ≠ 0) (hd : q ∣ u*v*w) :
    ∃ k ∈ bigDivs q, k ∣ u ∨ k ∣ v ∨ k ∣ w := by
  obtain ⟨t, c, ht, hc, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp ht
  let k := max (max a b) c
  have hm : k ∣ a*b*c ∧ (k ∣ u ∨ k ∣ v ∨ k ∣ w) := by
    rcases (show k = a ∨ k = b ∨ k = c by omega) with h | h | h <;> rw [h]
    · exact ⟨dvd_mul_of_dvd_left (dvd_mul_right ..) _, .inl ha⟩
    · exact ⟨dvd_mul_of_dvd_left (dvd_mul_left ..) _, .inr (.inl hb)⟩
    · exact ⟨dvd_mul_left .., .inr (.inr hc)⟩
  refine ⟨k, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm.1, hq⟩, ?_⟩, hm.2⟩
  rw [pow_succ, sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

private def atDenom (r K q : ℕ) : Finset ZZ :=
  (shell r).filter fun p => Good r K p ∧ q ∣ scaleLen p

private theorem denom_count {r K q k : ℕ} {C : ℝ} (hq : q ≠ 0)
    (hd : (q.divisors.card : ℝ) ≤ C)
    (hmax : ∀ j ∈ bigDivs q, (atMultiple r K j).card ≤ (atMultiple r K k).card) :
    ((atDenom r K q).card : ℝ) ≤ C * (atMultiple r K k).card := by
  have hcover : ∀ p ∈ atDenom r K q, ∃ j ∈ bigDivs q, p ∈ atMultiple r K j := by
    intro p hp
    obtain ⟨hs, hg, hp'⟩ := mem_filter.mp hp
    obtain ⟨j, hj, hj'⟩ := large_divisor hq hp'
    exact ⟨j, hj, mem_filter.mpr ⟨hs, hg, hj'⟩⟩
  have hle : ((bigDivs q).card : ℝ) ≤ C :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans hd
  exact (count_cover (bigDivs q) (atMultiple r K) hcover
    (fun j hj => Nat.cast_le.mpr (hmax j hj))).trans
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

/-- The proportion of good points contributing any one admissible denominator
is uniformly tiny. Maximize the count first over denominators, then over the
large divisors of the chosen denominator. -/
theorem good_count [Scale] : GoodCount := by
  intro T K hT hK
  let I (i : ℕ) := (range (R i ^ 7 + 1)).filter fun q => T i < q * (4 * K i ^ 4)
  by_cases hI : ∀ᶠ i in U, (I i).Nonempty
  case neg =>
    refine ⟨fun _ => 0, tiny_zero.div not_tiny_qH, ?_⟩
    filter_upwards [ev_false hI] with i hi
    refine ⟨le_rfl, fun q hq ht => ?_⟩
    exact (hi ⟨q, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hq), ht⟩⟩).elim
  obtain ⟨q, hq, hmax⟩ := ev_max hI (fun i q => (atDenom (R i) (K i) q).card)
  have hq₀ : ∀ᶠ i in U, q i ≠ 0 := by
    filter_upwards [hq] with i hi
    exact (Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt (mem_filter.mp hi).2)).ne'
  have hD : ∀ᶠ i in U, (bigDivs (q i)).Nonempty := by
    filter_upwards [hq₀] with i hi
    exact ⟨q i, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hi⟩,
      Nat.le_self_pow (by decide) _⟩⟩
  obtain ⟨k, hk, hbest⟩ := ev_max hD (fun i k => (atMultiple (R i) (K i) k).card)
  -- T < q * 4K⁴ and q ≤ k³ force both q and k to be nonmoderate.
  have hqbig : ¬Mild (vn q) := by
    intro hm
    apply hT
    refine (hm.mul ((mild_num 4).mul (hK.pow 4))).mono (vn_nonneg T) ?_
    to_ev
    filter_upwards [hq] with i hi
    exact_mod_cast (mem_filter.mp hi).2.le
  have hkbig : ¬Mild (vn k) := by
    intro hm
    apply hqbig
    refine (hm.pow 3).mono (vn_nonneg _) ?_
    rw [← vn_pow, vn_le]
    exact hk.mono fun i hi => (mem_filter.mp hi).2
  refine ⟨fun i => ((atDenom (R i) (K i) (q i)).card : ℝ), ?_, ?_⟩
  · obtain ⟨A, hA, hrep⟩ := reps_mild 3
    obtain ⟨C, hC, hdiv⟩ := divisors_mild 7
    have htiny := hC.mul_tiny (((mild_num 48).mul hA).mul_tiny (Tiny.of_big hkbig))
    refine htiny.mono (div_nonneg (vn_nonneg _) qH_pos.le) ((div_le_iff₀ qH_pos).mpr ?_)
    to_ev
    filter_upwards [R_atTop 1024, hq, hq₀, hk, hbest, hrep, hdiv] with i hr hqi hn hki hm ha hc
    have hqr : q i ≤ R i ^ 7 := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hqi).1)
    have hden := denom_count hn (hc.2 _ hqr) hm
    have hmul := multiple_count (K := K i) hr (Nat.pos_of_mem_divisors (mem_filter.mp hki).1)
      (zero_le_one.trans ha.1) (fun n hn hb => value_count _ _ (ha.2 n hn hb))
    exact hden.trans ((mul_le_mul_of_nonneg_left hmul (zero_le_one.trans hc.1)).trans_eq
      (mul_assoc ..).symm)
  · filter_upwards [hmax] with i hi
    exact ⟨Nat.cast_nonneg _, fun d hd ht => Nat.cast_le.mpr
      (hi d (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hd), ht⟩))⟩

end E773.FI
