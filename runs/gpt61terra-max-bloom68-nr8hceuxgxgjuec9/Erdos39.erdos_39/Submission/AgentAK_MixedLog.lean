import Submission.AgentAK_Coherence

/-!
# Mixed-stage real-logarithm arithmetic

These deterministic estimates turn a lower-prefix collision into a sharp
near-equality of integer prime products.  They do not count the possible
quadruples or prove the random suffix estimate.
-/

namespace AgentAK

/-- Real logarithms separate positive integers proportionally to their
integer difference, with an arbitrary upper bound for the larger input. -/
theorem log_nat_separation_difference {a b R : ℕ} (ha : 0 < a)
    (hab : a < b) (hbR : b ≤ R) :
    (((b : ℝ) - (a : ℝ)) / R) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  have hb : 0 < b := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR' : (0 : ℝ) < b := by exact_mod_cast hb
  have hR : (b : ℝ) ≤ R := by exact_mod_cast hbR
  have habR : (a : ℝ) ≤ b := by exact_mod_cast (le_of_lt hab)
  have hlog := Real.log_le_sub_one_of_pos (div_pos haR hbR')
  rw [Real.log_div haR.ne' hbR'.ne'] at hlog
  have hfrac : ((b : ℝ)-(a : ℝ)) / b = 1-(a : ℝ)/b := by
    field_simp
  have hdiv : ((b : ℝ)-(a : ℝ)) / R ≤ ((b : ℝ)-(a : ℝ)) / b :=
    div_le_div_of_nonneg_left (by linarith) hbR' hR
  rw [hfrac] at hdiv
  linarith

/-- If four lower-resolution circular prefixes match, their mixed
logarithmic product discrepancy is less than `128/T`.  The high and low
pairs may lie in entirely different fixed-ratio bands. -/
theorem circular_mixed_log_gap
    (Qh Ql T p q r s : ℕ) (α : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hpQ : p ≤ Qh) (hqQ : q ≤ Qh) (hrQ : r ≤ Ql) (hsQ : s ≤ Ql)
    (hpLow : Qh ≤ 64*p) (hqLow : Qh ≤ 64*q)
    (hrLow : Ql ≤ 64*r) (hsLow : Ql ≤ 64*s)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32)
    (hT : 128 ≤ T)
    (heq : circularLogPrefix T α p + circularLogPrefix T α r =
      circularLogPrefix T α q + circularLogPrefix T α s) :
    -(128 : ℝ)/(T : ℝ) <
        Real.log (p : ℝ) + Real.log (r : ℝ) - Real.log (q : ℝ) - Real.log (s : ℝ) ∧
      Real.log (p : ℝ) + Real.log (r : ℝ) - Real.log (q : ℝ) - Real.log (s : ℝ) <
        (128 : ℝ)/(T : ℝ) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hTlarge : (128 : ℝ) ≤ T := by exact_mod_cast hT
  let tp := Int.fract (α * Real.log (p : ℝ))
  let tq := Int.fract (α * Real.log (q : ℝ))
  let tr := Int.fract (α * Real.log (r : ℝ))
  let ts := Int.fract (α * Real.log (s : ℝ))
  have htp : 0 ≤ (T : ℝ)*tp := mul_nonneg hTr.le (Int.fract_nonneg _)
  have htq : 0 ≤ (T : ℝ)*tq := mul_nonneg hTr.le (Int.fract_nonneg _)
  have htr : 0 ≤ (T : ℝ)*tr := mul_nonneg hTr.le (Int.fract_nonneg _)
  have hts : 0 ≤ (T : ℝ)*ts := mul_nonneg hTr.le (Int.fract_nonneg _)
  have hp0 := Nat.floor_le htp
  have hq0 := Nat.floor_le htq
  have hr0 := Nat.floor_le htr
  have hs0 := Nat.floor_le hts
  have hp1 := Nat.lt_floor_add_one ((T : ℝ)*tp)
  have hq1 := Nat.lt_floor_add_one ((T : ℝ)*tq)
  have hr1 := Nat.lt_floor_add_one ((T : ℝ)*tr)
  have hs1 := Nat.lt_floor_add_one ((T : ℝ)*ts)
  have heqR : ((⌊(T : ℝ)*tp⌋₊ : ℕ) : ℝ) + ⌊(T : ℝ)*tr⌋₊ =
      ((⌊(T : ℝ)*tq⌋₊ : ℕ) : ℝ) + ⌊(T : ℝ)*ts⌋₊ := by
    exact_mod_cast heq
  have herr : -2 < (T : ℝ)*(tp+tr-tq-ts) ∧
      (T : ℝ)*(tp+tr-tq-ts) < 2 := by
    constructor <;> nlinarith only [hp0,hq0,hr0,hs0,hp1,hq1,hr1,hs1,heqR]
  let L := Real.log (p : ℝ) + Real.log (r : ℝ) -
    Real.log (q : ℝ) - Real.log (s : ℝ)
  let K : ℤ := ⌊α * Real.log (p : ℝ)⌋ + ⌊α * Real.log (r : ℝ)⌋ -
    ⌊α * Real.log (q : ℝ)⌋ - ⌊α * Real.log (s : ℝ)⌋
  have hfract : tp+tr-tq-ts = α*L - (K : ℝ) := by
    simp only [tp, tq, tr, ts, L, K, Int.fract, Int.cast_sub, Int.cast_add]
    ring
  rw [hfract] at herr
  have hband1 := log_band_difference Qh p q hp hq hpQ hqQ hpLow hqLow
  have hband2 := log_band_difference Ql r s hr hs hrQ hsQ hrLow hsLow
  have hL : -12 < L ∧ L < 12 := by dsimp [L]; constructor <;> linarith
  have hαpos : 0 < α := by linarith
  have hαL : -(3 : ℝ)/8 < α*L ∧ α*L < (3 : ℝ)/8 := by
    have hleft := mul_lt_mul_of_pos_left hL.1 hαpos
    have hright := mul_lt_mul_of_pos_left hL.2 hαpos
    constructor <;> linarith only [hleft, hright, haup]
  have herr' : -(2/(T : ℝ)) < α*L - (K : ℝ) ∧
      α*L - (K : ℝ) < 2/(T : ℝ) := by
    constructor
    · have hh : -(2 : ℝ) / (T : ℝ) < α*L - (K : ℝ) :=
        (div_lt_iff₀ hTr).2 (by nlinarith only [herr.1])
      simpa only [neg_div] using hh
    · exact (lt_div_iff₀ hTr).2 (by nlinarith only [herr.2])
  have hsmall : (2 : ℝ)/(T : ℝ) ≤ 1/4 := by
    apply (div_le_iff₀ hTr).2
    linarith
  have hKreal : (-1 : ℝ) < K ∧ (K : ℝ) < 1 := by
    constructor <;> linarith only [herr'.1, herr'.2, hαL.1, hαL.2, hsmall]
  have hKint : (-1 : ℤ) < K ∧ K < 1 := by exact_mod_cast hKreal
  have hK : K = 0 := by omega
  simp only [hK, Int.cast_zero, sub_zero] at herr
  have hTαpos : 0 < (T : ℝ)*α := mul_pos hTr hαpos
  have hL' : -(2/((T : ℝ)*α)) < L ∧ L < 2/((T : ℝ)*α) := by
    constructor
    · have hh : -(2 : ℝ)/((T : ℝ)*α) < L :=
        (div_lt_iff₀ hTαpos).2 (by nlinarith only [herr.1])
      simpa only [neg_div] using hh
    · exact (lt_div_iff₀ hTαpos).2 (by nlinarith only [herr.2])
  have hratio : (2 : ℝ)/((T : ℝ)*α) ≤ 128/(T : ℝ) := by
    apply (div_le_div_iff₀ hTαpos hTr).2
    have hh := mul_le_mul_of_nonneg_left halow hTr.le
    nlinarith only [hh]
  have hlow : -(128/(T : ℝ)) < L := by linarith only [hL'.1, hratio]
  have hhigh : L < 128/(T : ℝ) := by linarith only [hL'.2, hratio]
  constructor
  · simpa only [neg_div, L] using hlow
  · exact hhigh

/-- The previous logarithmic statement bounds the actual integer-product
gap by `128 Qh Ql/T`, including the case of equal products. -/
theorem circular_mixed_product_gap
    (Qh Ql T p q r s : ℕ) (α : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hpQ : p ≤ Qh) (hqQ : q ≤ Qh) (hrQ : r ≤ Ql) (hsQ : s ≤ Ql)
    (hpLow : Qh ≤ 64*p) (hqLow : Qh ≤ 64*q)
    (hrLow : Ql ≤ 64*r) (hsLow : Ql ≤ 64*s)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32)
    (hT : 128 ≤ T)
    (heq : circularLogPrefix T α p + circularLogPrefix T α r =
      circularLogPrefix T α q + circularLogPrefix T α s) :
    |((p*r : ℕ) : ℝ) - ((q*s : ℕ) : ℝ)| <
      128*((Qh : ℝ)*(Ql : ℝ))/(T : ℝ) := by
  have hg := circular_mixed_log_gap Qh Ql T p q r s α hp hq hr hs
    hpQ hqQ hrQ hsQ hpLow hqLow hrLow hsLow halow haup hT heq
  have hTr : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hQh : (0 : ℝ) < Qh := by exact_mod_cast (lt_of_lt_of_le hp hpQ)
  have hQl : (0 : ℝ) < Ql := by exact_mod_cast (lt_of_lt_of_le hr hrQ)
  have hprod : (0 : ℝ) < (Qh : ℝ)*(Ql : ℝ) := mul_pos hQh hQl
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlogpr : Real.log ((p*r : ℕ) : ℝ) = Real.log p + Real.log r := by
    rw [Nat.cast_mul, Real.log_mul hpR.ne' hrR.ne']
  have hlogqs : Real.log ((q*s : ℕ) : ℝ) = Real.log q + Real.log s := by
    rw [Nat.cast_mul, Real.log_mul hqR.ne' hsR.ne']
  have hrew : Real.log (p : ℝ) + Real.log (r : ℝ) - Real.log (q : ℝ) - Real.log (s : ℝ) =
      Real.log ((p*r : ℕ) : ℝ) - Real.log ((q*s : ℕ) : ℝ) := by
    rw [hlogpr, hlogqs]
    ring
  rw [hrew] at hg
  have hprQ : p*r ≤ Qh*Ql := Nat.mul_le_mul hpQ hrQ
  have hqsQ : q*s ≤ Qh*Ql := Nat.mul_le_mul hqQ hsQ
  have hprpos : 0 < p*r := Nat.mul_pos hp hr
  have hqspos : 0 < q*s := Nat.mul_pos hq hs
  have hbound : 0 < 128*((Qh : ℝ)*(Ql : ℝ))/(T : ℝ) := by positivity
  rcases lt_trichotomy (p*r) (q*s) with hlt | he | hgt
  · have hsep := log_nat_separation_difference hprpos hlt hqsQ
    have hsep' : (((q*s : ℕ) : ℝ) - ((p*r : ℕ) : ℝ)) / ((Qh : ℝ)*(Ql : ℝ)) ≤
        Real.log ((q*s : ℕ) : ℝ) - Real.log ((p*r : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul] using hsep
    have hlow := hg.1
    rw [neg_div] at hlow
    have hshort : (((q*s : ℕ) : ℝ) - ((p*r : ℕ) : ℝ)) / ((Qh : ℝ)*(Ql : ℝ)) <
        128/(T : ℝ) := by linarith only [hsep', hlow]
    have hshort' := (div_lt_iff₀ hprod).mp hshort
    have hid : (128 : ℝ)/(T : ℝ)*((Qh : ℝ)*(Ql : ℝ)) =
        128*((Qh : ℝ)*(Ql : ℝ))/(T : ℝ) := by ring
    rw [hid] at hshort'
    have horder : ((p*r : ℕ) : ℝ) < ((q*s : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]
    nlinarith only [hshort']
  · rw [he]
    simpa using hbound
  · have hsep := log_nat_separation_difference hqspos hgt hprQ
    have hsep' : (((p*r : ℕ) : ℝ) - ((q*s : ℕ) : ℝ)) / ((Qh : ℝ)*(Ql : ℝ)) ≤
        Real.log ((p*r : ℕ) : ℝ) - Real.log ((q*s : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul] using hsep
    have hshort : (((p*r : ℕ) : ℝ) - ((q*s : ℕ) : ℝ)) / ((Qh : ℝ)*(Ql : ℝ)) <
        128/(T : ℝ) := by linarith [hsep', hg.2]
    have hshort' := (div_lt_iff₀ hprod).mp hshort
    have hid : (128 : ℝ)/(T : ℝ)*((Qh : ℝ)*(Ql : ℝ)) =
        128*((Qh : ℝ)*(Ql : ℝ))/(T : ℝ) := by ring
    rw [hid] at hshort'
    have horder : ((q*s : ℕ) : ℝ) < ((p*r : ℕ) : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]
    nlinarith only [hshort']

#print axioms log_nat_separation_difference
#print axioms circular_mixed_log_gap
#print axioms circular_mixed_product_gap

end AgentAK
