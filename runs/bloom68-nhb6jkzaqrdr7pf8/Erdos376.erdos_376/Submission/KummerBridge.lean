import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace Erdos376

open Nat

/-- General `p`-adic formula for central binomial coefficients:
`(p - 1) * ν_p(C(2n,n)) = 2 * S_p(n) - S_p(2n)`. -/
theorem sub_one_mul_padicValNat_centralBinom (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p (Nat.centralBinom n) =
      2 * (Nat.digits p n).sum - (Nat.digits p (2 * n)).sum := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hk : n ≤ 2 * n := Nat.le_mul_of_pos_left n (by decide)
  have hkummer :
      (p - 1) * padicValNat p ((2 * n).choose n) =
        (Nat.digits p n).sum + (Nat.digits p (2 * n - n)).sum -
          (Nat.digits p (2 * n)).sum :=
    sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := n)
      (n := 2 * n) hk
  have h2n : 2 * n - n = n := by omega
  rw [h2n] at hkummer
  rw [hkummer]
  ring_nf

/-- `LowDoubleDigits p n`: every base-`p` digit `d` of `n` satisfies `2*d < p`. -/
def LowDoubleDigits (p n : ℕ) : Prop := ∀ d ∈ Nat.digits p n, 2 * d < p

/-- `LowDigits p n`: every base-`p` digit `d` of `n` satisfies `d ≤ (p - 1) / 2`. -/
def LowDigits (p n : ℕ) : Prop := ∀ d ∈ Nat.digits p n, d ≤ (p - 1) / 2

lemma digit_le_half_iff_two_mul_lt {p d : ℕ} (_hp2 : 2 ≤ p) (hpodd : Odd p) :
    d ≤ (p - 1) / 2 ↔ 2 * d < p := by
  obtain ⟨k, hk⟩ := hpodd
  subst hk
  have hhalf : (2 * k + 1 - 1) / 2 = k := by
    have : 2 * k + 1 - 1 = 2 * k := by omega
    rw [this]; exact Nat.mul_div_cancel_left k (by decide)
  rw [hhalf]; omega

theorem lowDigits_iff_lowDoubleDigits {p n : ℕ} (hp2 : 2 ≤ p) (hpodd : Odd p) :
    LowDigits p n ↔ LowDoubleDigits p n := by
  unfold LowDigits LowDoubleDigits
  constructor
  · intro h d hd; exact (digit_le_half_iff_two_mul_lt hp2 hpodd).mp (h d hd)
  · intro h d hd; exact (digit_le_half_iff_two_mul_lt hp2 hpodd).mpr (h d hd)

/-- One step of the base-`b` doubling transducer. -/
def doubleCarryStep (b carry d : ℕ) : ℕ := if b ≤ 2 * d + carry then 1 else 0

/-- The little-endian digit list produced by doubling `ds` (base `b`) with an incoming carry. -/
def doubleDigitsAux (b : ℕ) : List ℕ → ℕ → List ℕ
  | [], carry => [carry]
  | d :: ds, carry =>
      (2 * d + carry) % b :: doubleDigitsAux b ds (doubleCarryStep b carry d)

/-- Number of outgoing carries when doubling `ds` (base `b`) with an incoming carry. -/
def doubleCarryCountAux (b : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: ds, carry =>
      let next := doubleCarryStep b carry d
      next + doubleCarryCountAux b ds next

/-- Carries when doubling `n` in base `b`, given the little-endian digit list. -/
def doubleCarryCount (b : ℕ) (ds : List ℕ) : ℕ := doubleCarryCountAux b ds 0

lemma doubleCarryStep_le_one (b carry d : ℕ) : doubleCarryStep b carry d ≤ 1 := by
  unfold doubleCarryStep; split <;> simp

lemma doubleDigitsAux_length (b : ℕ) :
    ∀ (ds : List ℕ) (carry : ℕ),
      (doubleDigitsAux b ds carry).length = ds.length + 1 := by
  intro ds
  induction ds with
  | nil => intro carry; simp [doubleDigitsAux]
  | cons d ds ih => intro carry; simp [doubleDigitsAux, ih, Nat.add_comm]

lemma doubleCarryStep_eq_div {b carry d : ℕ} (_hb : 2 ≤ b)
    (hcarry : carry ≤ 1) (hd : d < b) :
    doubleCarryStep b carry d = (2 * d + carry) / b := by
  unfold doubleCarryStep
  have hlt : 2 * d + carry < 2 * b := by omega
  by_cases h : b ≤ 2 * d + carry
  · simp only [h, ite_true]
    have h1 : (2 * d + carry) / b = 1 := by
      rw [Nat.div_eq_of_lt_le] <;> omega
    omega
  · simp only [h, ite_false]
    have : (2 * d + carry) / b = 0 := Nat.div_eq_of_lt (by omega)
    omega

lemma doubleCarryStep_local {b carry d : ℕ} (hb : 2 ≤ b)
    (hcarry : carry ≤ 1) (hd : d < b) :
    (2 * d + carry) % b + b * doubleCarryStep b carry d = 2 * d + carry := by
  rw [doubleCarryStep_eq_div hb hcarry hd]
  exact Nat.mod_add_div (2 * d + carry) b

lemma doubleDigitsAux_lt_base {b : ℕ} (hb : 2 ≤ b) :
    ∀ {ds : List ℕ} {carry : ℕ}, carry < b → (∀ d ∈ ds, d < b) →
      ∀ x ∈ doubleDigitsAux b ds carry, x < b := by
  intro ds
  induction ds with
  | nil =>
      intro carry hcarry _ x hx
      have : x = carry := by simpa [doubleDigitsAux] using hx
      simpa [this] using hcarry
  | cons d ds ih =>
      intro carry hcarry hds x hx
      have hd : d < b := hds d List.mem_cons_self
      have htail : ∀ e ∈ ds, e < b := fun e he => hds e (List.mem_cons_of_mem d he)
      have hx' : x = (2 * d + carry) % b ∨
          x ∈ doubleDigitsAux b ds (doubleCarryStep b carry d) := by
        simpa [doubleDigitsAux] using hx
      rcases hx' with hx | hx
      · rw [hx]; exact Nat.mod_lt _ (by omega)
      · have hnext : doubleCarryStep b carry d < b := by
          have := doubleCarryStep_le_one b carry d; omega
        exact ih hnext htail x hx

lemma doubleDigitsAux_ofDigits {b : ℕ} (hb : 2 ≤ b) :
    ∀ {ds : List ℕ} {carry : ℕ}, carry ≤ 1 → (∀ d ∈ ds, d < b) →
      Nat.ofDigits b (doubleDigitsAux b ds carry) =
        2 * Nat.ofDigits b ds + carry := by
  intro ds
  induction ds with
  | nil => intro carry _ _; simp [doubleDigitsAux, Nat.ofDigits]
  | cons d ds ih =>
      intro carry hcarry hds
      have hd : d < b := hds d List.mem_cons_self
      have htail : ∀ e ∈ ds, e < b := fun e he => hds e (List.mem_cons_of_mem d he)
      have hnext : doubleCarryStep b carry d ≤ 1 := doubleCarryStep_le_one b carry d
      have hlocal := doubleCarryStep_local hb hcarry hd
      rw [doubleDigitsAux, Nat.ofDigits_cons, ih hnext htail, Nat.ofDigits_cons]
      have : (2 * d + carry) % b =
          2 * d + carry - b * doubleCarryStep b carry d := by omega
      rw [this]
      have hge : b * doubleCarryStep b carry d ≤ 2 * d + carry := by omega
      zify [hge]
      ring

lemma doubleDigitsAux_sum {b : ℕ} (hb : 2 ≤ b) :
    ∀ {ds : List ℕ} {carry : ℕ}, carry ≤ 1 → (∀ d ∈ ds, d < b) →
      (doubleDigitsAux b ds carry).sum + (b - 1) * doubleCarryCountAux b ds carry =
        2 * ds.sum + carry := by
  intro ds
  induction ds with
  | nil => intro carry _ _; simp [doubleDigitsAux, doubleCarryCountAux]
  | cons d ds ih =>
      intro carry hcarry hds
      have hd : d < b := hds d List.mem_cons_self
      have htail : ∀ e ∈ ds, e < b := fun e he => hds e (List.mem_cons_of_mem d he)
      have hnext : doubleCarryStep b carry d ≤ 1 := doubleCarryStep_le_one b carry d
      have hlocal := doubleCarryStep_local hb hcarry hd
      have hih := ih hnext htail
      simp only [doubleDigitsAux, doubleCarryCountAux, List.sum_cons]
      rw [Nat.mul_add]
      have hb1 : 1 ≤ b := by omega
      cases hcs : doubleCarryStep b carry d with
      | zero =>
          simp only [hcs, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at *
          omega
      | succ k =>
          have : k = 0 := by omega
          subst this
          simp only [hcs] at hih ⊢
          have hloc1 : (2 * d + carry) % b + b = 2 * d + carry := by
            simpa [hcs] using hlocal
          omega

theorem digitExcess_eq {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    2 * (Nat.digits b n).sum - (Nat.digits b (2 * n)).sum =
      (b - 1) * doubleCarryCount b (Nat.digits b n) := by
  set ds := Nat.digits b n with hds_def
  set out := doubleDigitsAux b ds 0 with hout_def
  have hdigits : ∀ d ∈ ds, d < b :=
    fun d hd => Nat.digits_lt_base (by omega) hd
  have hout_lt : ∀ x ∈ out, x < b := by
    have := doubleDigitsAux_lt_base hb (ds := ds) (carry := 0) (by omega) hdigits
    simpa [hout_def] using this
  have hout_val : Nat.ofDigits b out = 2 * n := by
    have h := doubleDigitsAux_ofDigits hb (ds := ds) (carry := 0) (by omega) hdigits
    rw [hout_def, h, Nat.add_zero, hds_def, Nat.ofDigits_digits]
  have hout_sum : (Nat.digits b (2 * n)).sum = out.sum := by
    have hmem : out ∈ {L : List ℕ | L.length = out.length ∧ ∀ x ∈ L, x < b} :=
      ⟨rfl, hout_lt⟩
    calc (Nat.digits b (2 * n)).sum
        = (Nat.digits b (Nat.ofDigits b out)).sum := by rw [hout_val]
      _ = out.sum := Nat.sum_digits_ofDigits_eq_sum (by omega) hmem
  have hconserve :
      out.sum + (b - 1) * doubleCarryCountAux b ds 0 = 2 * ds.sum + 0 := by
    have := doubleDigitsAux_sum hb (ds := ds) (carry := 0) (by omega) hdigits
    simpa [hout_def] using this
  rw [hout_sum]
  simp only [doubleCarryCount]
  omega

theorem carryCount_eq_zero_iff {b : ℕ} (_hb : 2 ≤ b) (ds : List ℕ) :
    doubleCarryCountAux b ds 0 = 0 ↔ ∀ d ∈ ds, 2 * d < b := by
  induction ds with
  | nil => simp [doubleCarryCountAux]
  | cons d ds ih =>
      constructor
      · intro h
        have hstep : doubleCarryStep b 0 d = 0 := by
          have : doubleCarryStep b 0 d + doubleCarryCountAux b ds
              (doubleCarryStep b 0 d) = 0 := by
            simpa [doubleCarryCountAux] using h
          omega
        have hhead : 2 * d < b := by
          by_contra hc
          have : doubleCarryStep b 0 d = 1 := by
            unfold doubleCarryStep; simp only [Nat.add_zero]; rw [ite_eq_left_iff.mpr (fun hlt => by omega)]
          omega
        have htail0 : doubleCarryCountAux b ds 0 = 0 := by
          have : doubleCarryCountAux b ds (doubleCarryStep b 0 d) = 0 := by
            have : doubleCarryStep b 0 d + doubleCarryCountAux b ds
                (doubleCarryStep b 0 d) = 0 := by
              simpa [doubleCarryCountAux] using h
            omega
          rwa [hstep] at this
        simp_all
      · intro h
        have hhead : 2 * d < b := h d List.mem_cons_self
        have htail : ∀ e ∈ ds, 2 * e < b := fun e he => h e (List.mem_cons_of_mem d he)
        have hstep : doubleCarryStep b 0 d = 0 := by
          unfold doubleCarryStep; simp only [Nat.add_zero]; rw [ite_eq_right_iff.mpr (fun hge => by omega)]
        simpa only [doubleCarryCountAux, hstep, Nat.zero_add] using ih.mpr htail

theorem coprime_centralBinom_prime_iff {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    Nat.Coprime (Nat.centralBinom n) p ↔ LowDoubleDigits p n := by
  have hpprime : Nat.Prime p := hp.out
  have hp2 : 2 ≤ p := hpprime.two_le
  have hform := sub_one_mul_padicValNat_centralBinom p n
  have hexcess := digitExcess_eq hp2 n
  have hval_eq : padicValNat p (Nat.centralBinom n) =
      doubleCarryCount p (Nat.digits p n) := by
    have hp1pos : 0 < p - 1 := by omega
    have : (p - 1) * padicValNat p (Nat.centralBinom n) =
        (p - 1) * doubleCarryCount p (Nat.digits p n) := by
      rw [hform, hexcess]
    exact Nat.eq_of_mul_eq_mul_left hp1pos this
  have hcop : Nat.Coprime (Nat.centralBinom n) p ↔ ¬ p ∣ Nat.centralBinom n := by
    rw [Nat.coprime_comm]; exact hpprime.coprime_iff_not_dvd
  have hdvd : p ∣ Nat.centralBinom n ↔ padicValNat p (Nat.centralBinom n) ≠ 0 :=
    dvd_iff_padicValNat_ne_zero (Nat.centralBinom_ne_zero n)
  rw [hcop, hdvd, not_not, hval_eq, doubleCarryCount]
  exact carryCount_eq_zero_iff hp2 (Nat.digits p n)

theorem centralBinom_coprime_105_iff (n : ℕ) :
    Nat.Coprime (Nat.centralBinom n) 105 ↔
      LowDigits 3 n ∧ LowDigits 5 n ∧ LowDigits 7 n := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h105 : (105 : ℕ) = 3 * (5 * 7) := by norm_num
  rw [h105, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
    coprime_centralBinom_prime_iff (p := 3),
    coprime_centralBinom_prime_iff (p := 5),
    coprime_centralBinom_prime_iff (p := 7),
    ← lowDigits_iff_lowDoubleDigits (p := 3) (by decide) ⟨1, by decide⟩,
    ← lowDigits_iff_lowDoubleDigits (p := 5) (by decide) ⟨2, by decide⟩,
    ← lowDigits_iff_lowDoubleDigits (p := 7) (by decide) ⟨3, by decide⟩]

end Erdos376
