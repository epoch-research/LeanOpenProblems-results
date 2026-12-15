import Submission.Charge

/-! The main charge (`I = ∅`). The shift depends only on the unchanged slots,
so the pin can be averaged over the new labels. Genericity bounds the number
of slot sets for which an inactive prime can be consumed. -/

noncomputable section
namespace E821.Band
open Finset
open scoped BigOperators Classical

/-- Use Bernoulli on blocks of `l` zeros. -/
private lemma mainZeroLoss {l : ℕ} (hl : 0 < l) (z : ℕ) :
    (1 + (z : ℝ))^l / (33/32:ℝ)^z ≤ (100 * (l : ℝ))^l := by
  have hm : 1 + (z : ℝ) ≤ l * (((z/l : ℕ) : ℝ) + 1) := by
    rw [add_comm]
    exact_mod_cast (show z + 1 ≤ l * (z/l + 1) from Nat.lt_mul_div_succ z hl)
  have hp : ((z/l : ℕ) : ℝ) + 1 ≤ 100 * (33/32:ℝ)^(z/l) := by
    have h := one_add_mul_le_pow (show -(2:ℝ) ≤ 1/32 by norm_num) (z/l)
    rw [show (1:ℝ) + 1/32 = 33/32 by norm_num] at h
    linarith [Nat.cast_nonneg (α := ℝ) (z/l)]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ((l:ℝ) * (100 * (33/32:ℝ)^(z/l)))^l :=
      pow_le_pow_left₀ (by positivity) (hm.trans (mul_le_mul_of_nonneg_left hp (by positivity))) _
    _ = (100 * (l:ℝ))^l * (33/32:ℝ)^(z/l*l) := by
      rw [← mul_assoc, mul_comm (l:ℝ) 100, mul_pow, ← pow_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.div_mul_le_self z l)) (by positivity)

private lemma mainCardLoss {J : ℝ} (hJ : 0 < J) (n : ℕ) :
    (n : ℝ) / (1 + 1/J)^n ≤ J := by
  rw [div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ hJ, ← mul_one_div]
  exact (le_add_of_nonneg_left zero_le_one).trans
    (one_add_mul_le_pow ((show -(2:ℝ) ≤ 0 by norm_num).trans (by positivity)) n)

variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma mainDelta_eq (back : Bool) (h : ℕ) {T : Finset ι} {s z : b.Labels ι}
    (hs : b.same T s z) :
    b.delta back h T ∅ s z 0 = b.delta back h T ∅ s s 0 := by
  have he : b.prod Tᶜ s = b.prod Tᶜ z := b.prod_congr fun i hi => hs i (mem_compl.mp hi)
  simp only [delta, move, he, zero_mul, add_zero]

/-- At an inactive prime a zero fixes the product in the slots being changed. -/
private lemma mainHitsAt_le (back : Bool) {l h : ℕ} {s : b.Labels ι} (hs : b.generic l s)
    (hh : 0 < h) (x : b.Res) {p : b.Pr} (hp : p ∉ b.active s) (hhp : h < p.val) :
    #{T ∈ slots ι l | (x + b.delta back h T ∅ s s 0) p = 0} ≤ 4^l := by
  let : Fact (Nat.Prime p.val) := ⟨b.pr p⟩
  let y : ZMod p.val := if back then x p else -x p
  refine le_trans (card_le_card ?_) (hs.2 p hp (((h : ZMod p.val) * b.prod univ s) / y))
  intro T hT
  obtain ⟨hm, hz⟩ := mem_filter.mp hT
  refine mem_filter.mpr ⟨hm, ?_⟩
  have he : y = (h : ZMod p.val) * b.prod Tᶜ s := by
    cases back
    · exact neg_eq_of_add_eq_zero_right (by simpa [delta, move] using hz)
    · apply sub_eq_zero.mp
      simpa [y, delta, move, sub_eq_add_neg] using hz
  have hn : (h : ZMod p.val) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hh hhp
  have hc : (b.prod Tᶜ s : ZMod p.val) ≠ 0 := by
    rw [prod, Nat.cast_prod]
    refine prod_ne_zero_iff.mpr fun i _ hi => hp ?_
    rw [ZMod.natCast_eq_zero_iff, (b.pr (s i)).dvd_iff_eq (b.pr p).ne_one] at hi
    exact mem_image.mpr ⟨i, mem_univ i, Subtype.ext hi⟩
  rw [he, eq_div_iff (mul_ne_zero hn hc), mul_left_comm, ← Nat.cast_mul, b.prod_union_comp]

/-- Slot sets that could consume a prime in `E` on an admissible edge. -/
private def mainHits (back : Bool) (l h : ℕ) (s : b.Labels ι) (E : Finset b.Pr) (x : b.Res) :=
  if b.generic l s then
    (E \ b.active s).biUnion fun p => (slots ι l).filter fun T =>
      (x + b.delta back h T ∅ s s 0) p = 0
  else ∅

private lemma card_mainHits (back : Bool) (l h : ℕ) (s : b.Labels ι) (E : Finset b.Pr)
    (x : b.Res) (hh : 0 < h) (hhp : ∀ p ∈ b.P, h < p) :
    #(b.mainHits back l h s E x) ≤ E.card * 4^l := by
  unfold mainHits
  split
  · rename_i hs
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _p ∈ E \ b.active s, 4^l := sum_le_sum fun p hp =>
        b.mainHitsAt_le back hs hh x (mem_sdiff.mp hp).2 (hhp _ p.property)
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  · simp

/-- A nontrivial tilt with a nonzero pin requires a zero at a new prime in `E`. -/
private lemma mainTilt_le (back : Bool) {l : ℕ} (h : ℕ) {K : ℝ} (hK : 0 ≤ K)
    {s z : b.Labels ι} (E : Finset b.Pr) (x : b.Res) {T : Finset ι}
    (hT : T ∈ slots ι l) (hc : b.cool l T s z) :
    let y := x + b.delta back h T ∅ s s 0
    b.tilt K E (b.primes z T) * b.pin (b.primes z T ∩ E) y ≤
      b.pin (b.primes z T ∩ E) y *
        (K⁻¹ + K * if T ∈ b.mainHits back l h s E x then 1 else 0) := by
  intro y
  by_cases hz : b.hit (b.primes z T ∩ E) y
  · rw [mul_comm (b.tilt _ _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (b.pin_nn _ _)
    unfold tilt
    split
    · exact le_add_of_nonneg_right (by split <;> positivity)
    · rename_i hd
      obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp hd
      have hm : T ∈ b.mainHits back l h s E x := by
        rw [mainHits, if_pos hc.1]
        exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨hp, disjoint_left.mp hc.2.2.2 hp'⟩,
          mem_filter.mpr ⟨hT, hz p (mem_inter.mpr ⟨hp', hp⟩)⟩⟩
      rw [if_pos hm, mul_one]
      exact le_add_of_nonneg_left (by positivity)
  · simp [pin, hz]

/-- With the shift fixed, integrate out the pin before paying for the zeros. -/
private lemma mainSlot_le (back : Bool) (l B h : ℕ) {v K : ℝ} (s : b.Labels ι)
    (E : Finset b.Pr) (x : b.Res) (hv : 0 ≤ v) (hK : 0 ≤ K) (hl : 0 < l)
    {T : Finset ι} (hT : T ∈ slots ι l) :
    b.charge back l B h v K T ∅ s E x ≤ (100 * (l:ℝ))^l *
      ((K⁻¹ + K * (if T ∈ b.mainHits back l h s E x then 1 else 0)) / v^E.card) := by
  let y := x + b.delta back h T ∅ s s 0
  let n := Law.zeros (0:b.Res) E y
  let A := K⁻¹ + K * (if T ∈ b.mainHits back l h s E x then 1 else 0)
  have hA : 0 ≤ A := by unfold A; split <;> positivity
  have hp := Links.r_link_pin_le b s T E y
  rw [mem_slots.mp hT] at hp
  calc
    _ ≤ (b.labels ι).r (fun z => b.link T s z * b.pin (b.primes z T ∩ E) y *
          (A / (v^E.card * (33/32:ℝ)^n))) := by
      simp only [charge, union_empty, shifts, coeff, if_true, sum_singleton, norm_one, one_mul]
      refine (b.labels ι).mono fun z => ?_
      by_cases hc : b.cool l T s z
      · rw [join, if_pos hc]
        by_cases hs : b.same T s z
        · rw [b.mainDelta_eq back h hs, tax, ← mul_div_assoc, ← mul_div_assoc,
            mul_assoc (b.link T s z) (b.pin _ y)]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (b.mainTilt_le back h hK E x hT hc) (b.link_nn _ _ _))
            (by positivity)
        · simp [link, hs]
      · rw [join, if_neg hc, zero_mul]
        have h1 := b.link_nn T s z
        have h2 := b.pin_nn (b.primes z T ∩ E) y
        positivity
    _ = _ := Law.r_mul' _ _ _
    _ ≤ (1 + (n:ℝ))^l * (A / (v^E.card * (33/32:ℝ)^n)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = ((1 + (n:ℝ))^l / (33/32:ℝ)^n) * (A / v^E.card) := by
      rw [div_mul_div_comm, mul_comm ((33/32:ℝ)^n), mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mainZeroLoss hl n) (by positivity)

/-- Average main charge in either direction. Only the interacting contribution
pays `K`, and its slot density gains the inverse binomial coefficient. -/
theorem mainCharge (back : Bool) (l B h : ℕ) (J K : ℝ) (s : b.Labels ι) (E : Finset b.Pr)
    (x : b.Res) (hJ : 1 ≤ J) (hK : 1 ≤ K) (hl : 0 < l) (hl' : l ≤ Fintype.card ι)
    (hh : 0 < h) (hhp : ∀ p ∈ b.P, h < p) :
    (𝔼 T ∈ slots ι l, b.charge back l B h (1+1/J) K T ∅ s E x) ≤
      (100 * (l:ℝ))^l * (K⁻¹ + K * 4^l * J / ((Fintype.card ι).choose l:ℝ)) := by
  have hJ₀ := zero_lt_one.trans_le hJ
  have hK₀ := zero_le_one.trans hK
  let v := 1 + 1/J
  have hv : 1 ≤ v := le_add_of_nonneg_right (by positivity)
  have hslots : #(slots ι l) = (Fintype.card ι).choose l := by
    rw [slots, card_powersetCard, card_univ]
  let M := b.mainHits back l h s E x
  have hc : M.card ≤ E.card * 4^l := b.card_mainHits back l h s E x hh hhp
  have hc' : (#(slots ι l ∩ M) : ℝ) ≤ (E.card : ℝ) * 4^l := by
    exact_mod_cast (card_le_card inter_subset_right).trans hc
  calc
    _ ≤ 𝔼 T ∈ slots ι l, (100 * (l:ℝ))^l *
          ((K⁻¹ + K * (if T ∈ M then 1 else 0)) / v^E.card) :=
      expect_le_expect fun T hT =>
        b.mainSlot_le back l B h s E x (zero_le_one.trans hv) hK₀ hl hT
    _ = (100 * (l:ℝ))^l * ((K⁻¹ + K * ((#(slots ι l ∩ M) : ℝ) /
          ((Fintype.card ι).choose l : ℝ))) / v^E.card) := by
      rw [← mul_expect, ← expect_div, expect_add_distrib, expect_const (slots_ne ι hl'),
        ← mul_expect, expect_eq_sum_div_card, sum_boole, filter_mem_eq_inter, hslots]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [add_div]
      refine add_le_add (div_le_self (by positivity) (one_le_pow₀ hv)) ?_
      calc
        _ ≤ K * ((E.card:ℝ) * 4^l / ((Fintype.card ι).choose l:ℝ)) / v^E.card := by gcongr
        _ = K * 4^l * ((E.card:ℝ)/v^E.card) / ((Fintype.card ι).choose l:ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mainCardLoss hJ₀ E.card) (by positivity)) (by positivity)

end E821.Band
