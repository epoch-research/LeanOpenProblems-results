import Submission.ListDef

/-!
# The diagonal: following denominator primes

For a partial sum `x` keep track of the large primes dividing its reduced
denominator. Each new large prime decreases the potential `rho` by a factor
of `T`. A step by `h/m` can miss this saving when the prime is already in
`x.den`, or when it divides `h`. We charge both kinds of overlaps at the
much higher rate `T^10` per prime, which our two weight estimates can afford.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Zip.ZDiag
open Finset

variable {T : ℝ} {c k m : ℕ} {h : ℤ} {U : Finset ℕ}

/-- Product of any subset of the large primes divides the original integer. -/
lemma prod_dvd (hU : U ⊆ big T m) : (∏ p ∈ U, p) ∣ m :=
  (prod_dvd_prod_of_subset _ _ (fun p ↦ p) (hU.trans (filter_subset _ _))).trans
    (Nat.prod_primeFactors_dvd m)

lemma pow_le_prod (hU : U ⊆ big T m) : T^(10 * U.card) ≤ ((∏ p ∈ U, p : ℕ) : ℝ) := by
  rw [pow_mul, ← prod_const, Nat.cast_prod]
  exact prod_le_prod (fun _ _ ↦ by positivity) fun p hp ↦ (mem_filter.mp (hU hp)).2.le

lemma card_big_le (hT : 1 < T) (hm : m ∈ seg (T^c)) : (big T m).card ≤ c := by
  obtain ⟨hm, hm'⟩ := mem_seg.mp hm
  have hs : big T m ⊆ big T m := Subset.rfl
  have hpow := (pow_le_prod hs).trans ((Nat.cast_le.mpr (Nat.le_of_dvd hm (prod_dvd hs))).trans hm')
  have := (pow_le_pow_iff_right₀ hT).mp hpow
  omega

private lemma big_mul {d a b : ℕ} (hd : d ∣ a * b) (ha : a ≠ 0) (hb : b ≠ 0) :
    big T d ⊆ big T a ∪ big T b := by
  intro p hp
  obtain ⟨hp, ht⟩ := mem_filter.mp hp
  obtain ⟨hpr, hpd, -⟩ := Nat.mem_primeFactors.mp hp
  apply mem_union.mpr
  rcases hpr.dvd_mul.mp (hpd.trans hd) with h | h
  · exact .inl (mem_filter.mpr ⟨hpr.mem_primeFactors h ha, ht⟩)
  · exact .inr (mem_filter.mpr ⟨hpr.mem_primeFactors h hb, ht⟩)

private lemma freq_den (m : ℕ) (h : ℤ) : (freq (m,h)).den ∣ m := by
  have hd := Int.natCast_dvd_natCast.mp (Rat.den_dvd h m)
  simpa only [freq, Rat.divInt_eq_div, Int.cast_natCast] using hd

private lemma dvd_freq (hm : m ≠ 0) (h : ℤ) : m ∣ h.natAbs * (freq (m,h)).den := by
  let y := freq (m,h)
  have he : Rat.divInt h m = Rat.divInt y.num y.den := by
    rw [Rat.num_divInt_den, Rat.divInt_eq_div, Int.cast_natCast]; rfl
  have hcross := (Rat.divInt_eq_divInt_iff (Int.ofNat_ne_zero.mpr hm)
    (Int.ofNat_ne_zero.mpr y.den_ne_zero)).mp he
  have hd : (m : ℤ) ∣ h * y.den := ⟨y.num, hcross.trans (mul_comm _ _)⟩
  simpa only [Int.natAbs_mul, Int.natAbs_natCast, y] using Int.natCast_dvd.mp hd

/-- A step never adds more primes than those of the new denominator. -/
lemma card_step_le (hT : 1 < T) (hm : m ∈ seg (T^c)) (x : ℚ) (h : ℤ) :
    (big T (x + freq (m,h)).den).card ≤ (big T x.den).card + c := by
  have hd := (Rat.add_den_dvd x (freq (m,h))).trans (mul_dvd_mul_left _ (freq_den m h))
  refine (card_le_card (big_mul (T := T) hd x.den_ne_zero (mem_seg.mp hm).1.ne')).trans ?_
  exact (card_union_le _ _).trans (Nat.add_le_add_left (card_big_le hT hm) _)

/-- If `A` is the old support, `B` the primes of `m`, `C` those of `|h|`,
and `D` the new support, then outside `D` only the two overlaps can occur. -/
private lemma card_loss {A B C D : Finset ℕ} (ha : A ⊆ D ∪ B) (hb : B ⊆ C ∪ (D ∪ A)) :
    A.card + B.card ≤ D.card + 2 * (A ∩ B).card + (B ∩ C).card := by
  have hs : A ∪ B ⊆ D ∪ (A ∩ B) ∪ (B ∩ C) := by
    intro p hp
    simp only [mem_union, mem_inter]
    rcases mem_union.mp hp with h | h
    · rcases mem_union.mp (ha h) with hd | hb
      · exact .inl (.inl hd)
      · exact .inl (.inr ⟨h, hb⟩)
    · rcases mem_union.mp (hb h) with hc | h'
      · exact .inr ⟨h, hc⟩
      · rcases mem_union.mp h' with hd | ha
        · exact .inl (.inl hd)
        · exact .inl (.inr ⟨ha, h⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := card_union_le D (A ∩ B)
  have h3 := card_union_add_card_inter A B
  omega

private lemma step_support (hm : m ≠ 0) (hh : h ≠ 0) (x : ℚ) :
    (big T x.den).card + (big T m).card ≤
      (big T (x + freq (m,h)).den).card + 2 * (big T x.den ∩ big T m).card +
        (big T m ∩ big T h.natAbs).card := by
  let y := freq (m,h)
  apply card_loss
  · have hd := (Rat.sub_den_dvd (x+y) y).trans (mul_dvd_mul_left _ (freq_den m h))
    rw [add_sub_cancel_right] at hd
    exact big_mul hd (x+y).den_ne_zero hm
  · have hd := Rat.sub_den_dvd (x+y) x
    rw [add_sub_cancel_left] at hd
    exact (big_mul (dvd_freq hm h) (Int.natAbs_ne_zero.mpr hh) y.den_ne_zero).trans
      (union_subset_union Subset.rfl (big_mul hd (x+y).den_ne_zero x.den_ne_zero))

/-- Potential of a partial sum. It majorizes the indicator of `x = 0`. -/
def rho (T : ℝ) (x : ℚ) : ℝ := 1 / T^(big T x.den).card

@[simp] lemma rho_zero (T : ℝ) : rho T 0 = 1 := by simp [rho, big]

/-- Charge for shared large primes. -/
def cost (T : ℝ) (A B : Finset ℕ) : ℝ := T^(10 * (A ∩ B).card)

lemma rho_add (hT : 1 < T) (hm : m ≠ 0) (hh : h ≠ 0) (hk : k ≤ (big T m).card) (x : ℚ) :
    rho T (x + freq (m,h)) ≤ rho T x / T^k * cost T (big T x.den) (big T m) *
      cost T (big T m) (big T h.natAbs) := by
  have ht : 0 < T := zero_lt_one.trans hT
  unfold rho cost
  rw [div_div, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    ← pow_add, ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ hT.le
  have := step_support (T := T) hm hh x
  omega

end E970.Zip.ZDiag
