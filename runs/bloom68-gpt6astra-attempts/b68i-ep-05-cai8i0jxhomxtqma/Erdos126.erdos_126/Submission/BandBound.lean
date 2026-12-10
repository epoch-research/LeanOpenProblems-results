import Submission.ValuationEnergy
import Submission.GcdControl

/-!
# Cardinality of a narrow logarithmic band

A low-energy row gives both a lower bound on the height and, by a finite
Markov argument, a large subset with uniformly large pairwise gcds with its
pivot. The two gcd-control estimates then contradict primitivity if the
band has more than `128 * |S|^5` elements.
-/

namespace SumSupport

open scoped BigOperators

private lemma band_row_lower (C : Finset ℕ) (hpos : Positive C) {a : ℕ}
    (ha : a ∈ C) :
    ((C.card : ℝ) - 1) * Real.log 2 ≤ ∑ b ∈ C, cost a b := by
  have hcard : ((C.erase a).card : ℝ) = (C.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem ha,
      Nat.cast_sub (Finset.one_le_card.mpr ⟨a, ha⟩)]
    norm_num
  calc
    _ = ∑ _b ∈ C.erase a, Real.log 2 := by simp [hcard]
    _ ≤ ∑ b ∈ C.erase a, cost a b := by
      apply Finset.sum_le_sum
      intro b hb
      exact log_two_le_cost (hpos a ha) (hpos b (Finset.mem_erase.mp hb).2)
        (Finset.mem_erase.mp hb).1.symm
    _ = ∑ b ∈ C, cost a b := by
      simpa only [cost_self, add_zero] using Finset.sum_erase_add C (cost a) ha

/-- A finite Markov estimate, in a form avoiding division in the cardinality. -/
private lemma band_half_card (C : Finset ℕ) (f : ℕ → ℝ) (E δ : ℝ)
    (hδ : 0 < δ) (hscale : (C.card : ℝ) * δ = 2 * E)
    (hnonneg : ∀ b ∈ C, 0 ≤ f b) (hsum : (∑ b ∈ C, f b) ≤ E) :
    C.card ≤ 2 * (C.filter (fun b => f b ≤ δ)).card := by
  classical
  let B := C.filter (fun b => f b ≤ δ)
  let D := C \ B
  have hBC : B ⊆ C := Finset.filter_subset _ _
  have hDC : D ⊆ C := Finset.sdiff_subset
  have hcard : (D.card : ℝ) + (B.card : ℝ) = (C.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hBC
  have hbad : (D.card : ℝ) * δ ≤ E := by
    calc
      _ = ∑ _b ∈ D, δ := by simp
      _ ≤ ∑ b ∈ D, f b := by
        apply Finset.sum_le_sum
        intro b hb
        have hbC := hDC hb
        have hbB : b ∉ B := (Finset.mem_sdiff.mp hb).2
        have hnot : ¬ f b ≤ δ := fun h => hbB (Finset.mem_filter.mpr ⟨hbC, h⟩)
        exact (lt_of_not_ge hnot).le
      _ ≤ ∑ b ∈ C, f b :=
        Finset.sum_le_sum_of_subset_of_nonneg hDC (fun b hb _ => hnonneg b hb)
      _ ≤ E := hsum
  have hreal : (C.card : ℝ) ≤ 2 * (B.card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hδ).mp
    have hc := congrArg (fun x : ℝ => x * δ) hcard
    nlinarith only [hbad, hscale, hc]
  exact_mod_cast hreal

/-- Numerical estimates from the energy of the chosen row. -/
private lemma band_parameters {s m L q : ℝ} (hs : 2 ≤ s)
    (hm : 128 * s ^ 5 < m) (hL : 0 ≤ L) (hq : 0 < q)
    (hrow : (m - 1) * q ≤ s ^ 2 * (L + q)) :
    2 * s < m ∧ 0 < L ∧ 0 < 2 * s ^ 2 * (L + q) / m ∧
      16 * s ^ 3 * (2 * s ^ 2 * (L + q) / m + q) ≤ L := by
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
  have hs3 : 1 ≤ s ^ 3 := one_le_pow₀ hs1
  have h25 : s ^ 2 ≤ s ^ 5 := by
    calc
      _ = s ^ 2 * 1 := by ring
      _ ≤ s ^ 2 * s ^ 3 := mul_le_mul_of_nonneg_left hs3 (sq_nonneg s)
      _ = _ := by ring
  have hm0 : 0 < m := lt_trans (by positivity : 0 < 128 * s ^ 5) hm
  have hm2 : 2 * s ^ 2 + 2 ≤ m := by nlinarith only [hm, h25, hs2]
  have hms : 2 * s < m := by nlinarith [sq_nonneg (s - 1)]
  have hmq : m * q ≤ 2 * s ^ 2 * L := by
    have h := mul_nonneg (by linarith : 0 ≤ m - 2 * s ^ 2 - 2) hq.le
    nlinarith only [hrow, h]
  have hLpos : 0 < L := by
    have hprod : 0 < (2 * s ^ 2) * L := (mul_pos hm0 hq).trans_le hmq
    exact pos_of_mul_pos_right hprod (by positivity)
  have hqL : q ≤ L := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * s ^ 2)).mp
    exact (mul_le_mul_of_nonneg_right (by linarith : 2 * s ^ 2 ≤ m) hq.le).trans hmq
  let δ := 2 * s ^ 2 * (L + q) / m
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd : m * δ = 2 * s ^ 2 * (L + q) := mul_div_cancel₀ _ hm0.ne'
  have hmd : m * δ ≤ 4 * s ^ 2 * L := by
    have h := mul_le_mul_of_nonneg_left hqL (by positivity : 0 ≤ 2 * s ^ 2)
    nlinarith only [hd, h]
  have hmK : m * (δ + q) ≤ 6 * s ^ 2 * L := by
    nlinarith only [hmd, hmq]
  have hbig : 128 * s ^ 5 * (δ + q) ≤ 6 * s ^ 2 * L :=
    (mul_le_mul_of_nonneg_right hm.le (add_nonneg hδ.le hq.le)).trans hmK
  have hcancel : 128 * s ^ 3 * (δ + q) ≤ 6 * L := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs0)).mp
    nlinarith only [hbig]
  refine ⟨hms, hLpos, hδ, ?_⟩
  change 16 * s ^ 3 * (δ + q) ≤ L
  nlinarith only [hcancel, hL]

/-- The upper and lower gcd estimates are incompatible in a sufficiently large band. -/
private lemma band_numeric_contradiction {s L K d : ℝ} (hs : 2 ≤ s)
    (hL : 0 < L) (hK : 0 ≤ K) (hsmall : 16 * s ^ 3 * K ≤ L)
    (hg : d ≤ 1 / (8 * s ^ 2) * L + (s + 1) * K)
    (hp : L ≤ (s ^ 2 - s + 1) * d + s * (L - (1 - 1 / (8 * s ^ 2)) * L)) :
    False := by
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < 8 * s ^ 2 := by positivity
  let η := 1 / (8 * s ^ 2)
  have hη : (8 * s ^ 2) * η = 1 := by
    dsimp [η]
    field_simp
  have hηL : 8 * s ^ 2 * (η * L) = L := by
    rw [← mul_assoc, hη, one_mul]
  have hwidth : 8 * s ^ 2 * (L - (1 - η) * L) = L := by
    calc
      _ = (8 * s ^ 2 * η) * L := by ring
      _ = L := by rw [hη, one_mul]
  have hKloss : 8 * s ^ 2 * ((s + 1) * K) ≤ L := by
    calc
      _ ≤ 16 * s ^ 3 * K := by
        have h := mul_nonneg (by linarith : 0 ≤ s - 1)
          (mul_nonneg (sq_nonneg s) hK)
        nlinarith only [h]
      _ ≤ L := hsmall
  change d ≤ η * L + (s + 1) * K at hg
  have hd : 8 * s ^ 2 * d ≤ 2 * L := by
    have h := mul_le_mul_of_nonneg_left hg hs2.le
    nlinarith only [h, hηL, hKloss]
  have hcoef : 0 ≤ s ^ 2 - s + 1 := by nlinarith [sq_nonneg (s - 1)]
  change L ≤ (s ^ 2 - s + 1) * d + s * (L - (1 - η) * L) at hp
  have hp' := mul_le_mul_of_nonneg_left hp hs2.le
  have hd' := mul_le_mul_of_nonneg_left hd hcoef
  have hw := congrArg (fun x : ℝ => s * x) hwidth
  have hfinal : 8 * s ^ 2 * L ≤ (s ^ 2 - s + 1) * (2 * L) + s * L := by
    nlinarith only [hp', hd', hw]
  have hpos : 0 < 6 * s ^ 2 + s - 2 := by nlinarith [sq_pos_of_pos hs0]
  nlinarith only [hfinal, mul_pos hpos hL]

/-- A narrow logarithmic band in a primitive supported-sum set has polynomially
bounded cardinality. No positivity assumption on `X` is needed: a nonempty
band inherits it from `Positive A`. -/
theorem card_band_le (A C S : Finset ℕ) (X : ℕ)
    (hpos : Positive A) (hS : PrimeSet S) (hsup : SumSupported A S)
    (hprim : Primitive A) (hCA : C ⊆ A) (hs : 2 ≤ S.card)
    (hX : ∀ a ∈ C, a ≤ X)
    (hband : ∀ a ∈ C,
      (1 - 1 / (8 * (S.card : ℝ) ^ 2)) * Real.log (X : ℝ) ≤ Real.log (a : ℝ)) :
    C.card ≤ 128 * S.card ^ 5 := by
  classical
  by_contra hcard
  have hlarge : 128 * S.card ^ 5 < C.card := Nat.lt_of_not_ge hcard
  have hC : C.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlarge)
  have hposC : Positive C := hpos.mono hCA
  have hsupC : SumSupported C S := hsup.mono hCA
  have hXpos : 0 < X := by
    obtain ⟨b, hb⟩ := hC
    exact (hposC b hb).trans_le (hX b hb)
  let s : ℝ := S.card
  let m : ℝ := C.card
  let L := Real.log (X : ℝ)
  let q := Real.log 2
  let E := s ^ 2 * (L + q)
  have hsR : 2 ≤ s := by dsimp [s]; exact_mod_cast hs
  have hm : 128 * s ^ 5 < m := by dsimp [s, m]; exact_mod_cast hlarge
  have hm0 : 0 < m := by dsimp [m]; exact_mod_cast hC.card_pos
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg X
  have hq : 0 < q := Real.log_pos (by norm_num)
  have hlog : Real.log (2 * (X : ℝ)) = L + q := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    exact add_comm _ _
  have henergy := energy_le C S X hposC hS hsupC hXpos hX
  rw [hlog] at henergy
  have hsum : (∑ a ∈ C, ∑ b ∈ C, cost a b) ≤ ∑ _a ∈ C, E := by
    simpa [E, s, mul_assoc] using henergy
  obtain ⟨a, ha, hrow⟩ := Finset.exists_le_of_sum_le hC hsum
  have hlow : (m - 1) * q ≤ s ^ 2 * (L + q) :=
    (band_row_lower C hposC ha).trans hrow
  obtain ⟨hms, hL, hδ, hsmall⟩ := band_parameters hsR hm hL0 hq hlow
  let δ := 2 * s ^ 2 * (L + q) / m
  let K := δ + q
  let B := C.filter (fun b => cost a b ≤ δ)
  have hscale : (C.card : ℝ) * δ = 2 * E := by
    change m * (2 * s ^ 2 * (L + q) / m) = 2 * E
    rw [mul_div_cancel₀ _ hm0.ne']
    dsimp [E]
    ring
  have hhalf : C.card ≤ 2 * B.card :=
    band_half_card C (cost a) E δ hδ hscale
      (fun b hb => cost_nonneg (hposC a ha) (hposC b hb)) hrow
  have hBc : S.card < B.card := by
    have hmsN : 2 * S.card < C.card := by
      change 2 * (S.card : ℝ) < (C.card : ℝ) at hms
      exact_mod_cast hms
    omega
  have hBtwo : 2 ≤ B.card := by omega
  have hBC : B ⊆ C := Finset.filter_subset _ _
  have hBA : B ⊆ A := hBC.trans hCA
  have hposB : Positive B := hpos.mono hBA
  have haB : a ∈ B := Finset.mem_filter.mpr ⟨ha, by simpa using hδ.le⟩
  have hK : 0 ≤ K := add_nonneg hδ.le hq.le
  have hpair : ∀ b ∈ B,
      Real.log (a : ℝ) - K ≤ Real.log (Nat.gcd a b : ℝ) := by
    intro b hb
    have hbC := hBC hb
    have hbδ : cost a b ≤ δ := (Finset.mem_filter.mp hb).2
    have h := log_sub_gcd_le_cost (hposC a ha) (hposC b hbC)
    dsimp [K, q]
    linarith
  let G := B.gcd id
  have hG : 0 < G := Nat.pos_of_ne_zero
    (Finset.gcd_ne_zero_iff.mpr ⟨a, haB, (hposB a haB).ne'⟩)
  have hglower := log_gcd_lower B S a K hposB hS (hsup.mono hBA) haB hBtwo hK hpair
  let d := L - Real.log (G : ℝ)
  have hd : d ≤ 1 / (8 * s ^ 2) * L + (s + 1) * K := by
    have hmin := hband a ha
    change (1 - 1 / (8 * s ^ 2)) * L ≤ Real.log (a : ℝ) at hmin
    change Real.log (a : ℝ) - (s + 1) * K ≤ Real.log (G : ℝ) at hglower
    dsimp [d]
    nlinarith only [hmin, hglower]
  have hprimitive := primitive_common_divisor_log_bound A B S G X
    ((1 - 1 / (8 * s ^ 2)) * L) hpos hS hsup hprim hBA hBc (by omega) hG
    (fun b hb => Finset.gcd_dvd hb) (fun b hb => hX b (hBC hb))
    (fun b hb => hband b (hBC hb))
  exact band_numeric_contradiction hsR hL hK hsmall hd hprimitive

end SumSupport
