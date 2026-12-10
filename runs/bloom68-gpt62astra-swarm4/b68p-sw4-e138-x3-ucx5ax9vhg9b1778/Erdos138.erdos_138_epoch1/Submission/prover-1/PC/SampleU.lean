import Mathlib

/-! A fair bit per key gives simultaneous two-shade quotas on all sufficiently
large short traces. We weight a key by its number of occurrences: bits are
independent between keys, not between sites having the same key. -/

namespace PC

open Finset

/-- The centered exponential score of one fair bit has mean at most one,
provided its normalized multiplicity is between zero and one. -/
private lemma sampleU_one_bit (z : ℝ) (h₀ : 0 ≤ z) (h₁ : z ≤ 1) (s : Bool) :
    (∑ b : Bool, Real.exp (z / 4 - (if b = s then z else 0))) ≤ 2 := by
  have he : Real.exp (-z) ≤ 1 - z / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    calc
      1 ≤ (1 - z / 2) * (z + 1) := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
      _ ≤ (1 - z / 2) * Real.exp z :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)
  have h : Real.exp (z / 4 - z) + Real.exp (z / 4) ≤ 2 := calc
    _ = Real.exp (z / 4) * (Real.exp (-z) + 1) := by rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ Real.exp (z / 4) * (2 * Real.exp (-(z / 4))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (-(z / 4))]
    _ = 2 := by rw [Real.exp_neg]; field_simp
  cases s <;> simpa [Fintype.sum_bool, add_comm] using h

/-- Summing the exponential score over the full truth table space costs no
more than its cardinality. Factorization happens on keys `h`, after grouping
all sites carrying `h` into one weight. -/
private lemma sampleU_moment {J H : Type*} [Fintype H] [DecidableEq H]
    (w : J → H) (T : Finset J) (s : Bool) {L : ℕ} (hL : 0 < L)
    (hmul : ∀ h : H, (T.filter fun j => w j = h).card ≤ L) :
    (∑ U : H → Bool, Real.exp (((T.card : ℝ) / 4 - ((T.filter fun j => U (w j) = s).card : ℝ)) / L))
      ≤ (Fintype.card (H → Bool) : ℝ) := by
  classical
  let m (h : H) := (T.filter fun j => w j = h).card
  let z (h : H) : ℝ := (m h : ℝ) / L
  let f (h : H) (b : Bool) := Real.exp (z h / 4 - (if b = s then z h else 0))
  have hm : ∑ h, m h = T.card := by
    simpa [m] using sum_card_fiberwise_eq_card_filter T (univ : Finset H) w
  have hsum : ∑ h, z h = (T.card : ℝ) / L := by simp only [z, ← sum_div, ← Nat.cast_sum, hm]
  have hbit (U : H → Bool) : (∑ h, if U h = s then z h else 0) =
      ((T.filter fun j => U (w j) = s).card : ℝ) / L := by
    rw [← sum_filter]
    simp only [z, ← sum_div, ← Nat.cast_sum]
    have h : (∑ h ∈ univ.filter (fun h : H => U h = s), m h) = (T.filter fun j => U (w j) = s).card := by
      simpa [m] using sum_card_fiberwise_eq_card_filter T (univ.filter fun h => U h = s) w
    rw [h]
  have hfactor (U : H → Bool) : Real.exp (((T.card : ℝ) / 4 - ((T.filter fun j => U (w j) = s).card : ℝ)) / L) =
      ∏ h, f h (U h) := by
    simp only [f, ← Real.exp_sum, sum_sub_distrib, ← sum_div, hsum, hbit]
    congr 1
    ring
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  calc
    _ = ∏ h, ∑ b, f h b := by simp_rw [hfactor]; rw [Fintype.prod_sum]
    _ ≤ ∏ _h : H, (2 : ℝ) := by
      apply prod_le_prod
      · exact fun h _ => sum_nonneg fun b _ => (Real.exp_pos _).le
      · intro h _
        apply sampleU_one_bit
        · dsimp [z]; positivity
        · exact (div_le_one hL').mpr (by exact_mod_cast hmul h)
    _ = _ := by simp

/-- One table simultaneously splits every large short trace. Only its per-key
multiplicity bound enters the exponent; the ambient number of keys does not. -/
theorem sampleU {I H : Type*} [Fintype I] [Fintype H] [DecidableEq H]
    {k L : ℕ} (w : I → Fin k → H) (short : I → Finset (Fin k))
    (hL : 0 < L)
    (hmul : ∀ (i : I) (h : H), ((short i).filter fun j => w i j = h).card ≤ L)
    (hbudget : 2 * Fintype.card I < 2 ^ (k / (128 * L))) :
    ∃ U : H → Bool, ∀ (i : I), k ≤ 3 * (short i).card → ∀ shade : Bool,
      k ≤ 64 * ((short i).filter fun j => U (w i j) = shade).card := by
  classical
  let P (U : H → Bool) (e : I × Bool) : ℝ := Real.exp
    ((((short e.1).card : ℝ) / 4 - (((short e.1).filter fun j => U (w e.1 j) = e.2).card : ℝ)) / L)
  have havg : (∑ U : H → Bool, ∑ e : I × Bool, P U e) ≤ ∑ _U : H → Bool, (Fintype.card (I × Bool) : ℝ) := calc
    _ = ∑ e, ∑ U, P U e := sum_comm
    _ ≤ ∑ _e : I × Bool, (Fintype.card (H → Bool) : ℝ) :=
      sum_le_sum fun e _ => sampleU_moment (w e.1) (short e.1) e.2 hL (hmul e.1)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  obtain ⟨U, _, hU⟩ := exists_le_of_sum_le univ_nonempty havg
  refine ⟨U, fun i hlarge shade => ?_⟩
  by_contra! hsmall
  let hits := ((short i).filter fun j => U (w i j) = shade).card
  let t := k / (128 * L)
  have ht : (t : ℝ) * (128 * (L : ℝ)) ≤ k := by exact_mod_cast Nat.div_mul_le_self k (128 * L)
  have hi : (k : ℝ) ≤ 3 * ((short i).card : ℝ) := by exact_mod_cast hlarge
  have hs : 64 * (hits : ℝ) < k := by exact_mod_cast hsmall
  have hexp : (t : ℝ) ≤ (((short i).card : ℝ) / 4 - hits) / L := by
    apply (le_div_iff₀ (show (0 : ℝ) < L by exact_mod_cast hL)).2
    linarith [show (0 : ℝ) ≤ k by positivity]
  have htwo : (2 : ℝ) ^ t ≤ Real.exp t := calc
    _ ≤ (Real.exp 1) ^ t := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ = Real.exp t := by rw [← Real.exp_nat_mul, mul_one]
  have hb : (Fintype.card (I × Bool) : ℝ) < (2 : ℝ) ^ t := by
    exact_mod_cast (show Fintype.card (I × Bool) < 2 ^ t by simpa [t, Nat.mul_comm] using hbudget)
  have hP : P U (i, shade) ≤ Fintype.card (I × Bool) :=
    (single_le_sum (f := P U) (fun e _ => (Real.exp_pos _).le) (mem_univ (i, shade))).trans hU
  exact (not_lt_of_ge hP) (hb.trans_le (htwo.trans (Real.exp_le_exp.mpr hexp)))

end PC

#print axioms PC.sampleU
