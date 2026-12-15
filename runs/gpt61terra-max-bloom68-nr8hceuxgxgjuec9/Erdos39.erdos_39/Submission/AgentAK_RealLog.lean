import Submission.AgentAE_Finite
import Submission.AgentAK_Primes

/-!
# A finite circular real-logarithm Sidon certificate

We use one *common* real multiplier, reduce real logarithms modulo one,
and round at a common precision.  The theorem below is unconditional and
includes the diagonal case.  It is a finite-stage building block, not by
itself an infinite Sidon construction.
-/

namespace AgentAK

/-- Real-log prefix, with reduction modulo one before truncation. -/
noncomputable def circularLogPrefix (T : ℕ) (α : ℝ) (p : ℕ) : ℕ :=
  ⌊(T : ℝ) * Int.fract (α * Real.log p)⌋₊

/-- Every prefix really lies below its modulus, for every real multiplier. -/
theorem circularLogPrefix_lt (T : ℕ) (α : ℝ) (p : ℕ) (hT : 0 < T) :
    circularLogPrefix T α p < T := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hnon : 0 ≤ (T : ℝ) * Int.fract (α * Real.log p) :=
    mul_nonneg hTr.le (Int.fract_nonneg _)
  apply (Nat.floor_lt hnon).2
  have hh := mul_lt_mul_of_pos_left (Int.fract_lt_one (α * Real.log p)) hTr
  simpa [circularLogPrefix] using hh

/-- The logarithmic diameter of any integer band `(Q/64,Q]` is less than 6.
This elementary inequality uses only monotonicity and `log 2 < 1`. -/
theorem log_band_difference (Q p q : ℕ)
    (hp : 0 < p) (hq : 0 < q)
    (hpQ : p ≤ Q) (hqQ : q ≤ Q)
    (hpLow : Q ≤ 64*p) (hqLow : Q ≤ 64*q) :
    -6 < Real.log (p : ℝ) - Real.log (q : ℝ) ∧
      Real.log (p : ℝ) - Real.log (q : ℝ) < 6 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpl : (p : ℝ) ≤ 64*(q : ℝ) := by
    exact_mod_cast hpQ.trans hqLow
  have hql : (q : ℝ) ≤ 64*(p : ℝ) := by
    exact_mod_cast hqQ.trans hpLow
  have hl1 := Real.log_le_log hpR hpl
  have hl2 := Real.log_le_log hqR hql
  rw [Real.log_mul (by norm_num) hqR.ne'] at hl1
  rw [Real.log_mul (by norm_num) hpR.ne'] at hl2
  have hlog2 : Real.log (2 : ℝ) < 1 := by
    have hh := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
    norm_num at hh ⊢
    exact hh
  have hlog64 : Real.log (64 : ℝ) = 6*Real.log 2 := by
    have hh := Real.log_pow (2 : ℝ) 6
    norm_num at hh ⊢
    exact hh
  rw [hlog64] at hl1 hl2
  constructor <;> linarith

/-- A two-sum equality of circular log prefixes forces equality of the
underlying products.  Inputs need only be positive integers in the band;
they need not be prime. -/
theorem circular_prefix_sum_forces_product
    (Q T p q r s : ℕ) (α : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hpQ : p ≤ Q) (hqQ : q ≤ Q) (hrQ : r ≤ Q) (hsQ : s ≤ Q)
    (hpLow : Q ≤ 64*p) (hqLow : Q ≤ 64*q)
    (hrLow : Q ≤ 64*r) (hsLow : Q ≤ 64*s)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32)
    (hT : 128*Q^2 ≤ T)
    (heq : circularLogPrefix T α p + circularLogPrefix T α r =
      circularLogPrefix T α q + circularLogPrefix T α s) :
    p*r = q*s := by
  have hQnat : 0 < Q := hp.trans_le hpQ
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQnat
  have hQsq : (0 : ℝ) < (Q : ℝ)^2 := sq_pos_of_pos hQr
  have hTnat : 0 < T := by
    have hq1 : 1 ≤ Q := hQnat
    have hQsq1 : 1 ≤ Q^2 := by nlinarith
    nlinarith
  have hTr : (0 : ℝ) < T := by exact_mod_cast hTnat
  have hTcast : (128 : ℝ)*(Q : ℝ)^2 ≤ T := by exact_mod_cast hT
  have hQsq1 : (1 : ℝ) ≤ (Q : ℝ)^2 := by
    have hh : 1 ≤ Q^2 := by nlinarith
    exact_mod_cast hh
  have hTlarge : (128 : ℝ) ≤ T := by nlinarith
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
  have hband1 := log_band_difference Q p q hp hq hpQ hqQ hpLow hqLow
  have hband2 := log_band_difference Q r s hr hs hrQ hsQ hrLow hsLow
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
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlogpr : Real.log ((p*r : ℕ) : ℝ) = Real.log p + Real.log r := by
    rw [Nat.cast_mul, Real.log_mul hpR.ne' hrR.ne']
  have hlogqs : Real.log ((q*s : ℕ) : ℝ) = Real.log q + Real.log s := by
    rw [Nat.cast_mul, Real.log_mul hqR.ne' hsR.ne']
  have hLprod : L = Real.log ((p*r : ℕ) : ℝ) - Real.log ((q*s : ℕ) : ℝ) := by
    rw [hlogpr, hlogqs]
    dsimp [L]
    ring
  have hTα : 2*(Q : ℝ)^2 ≤ (T : ℝ)*α := by
    have hh := mul_le_mul hTcast halow (by norm_num : (0 : ℝ) ≤ (1 : ℝ)/64)
      (le_of_lt hTr)
    nlinarith only [hh]
  have hone : 2 ≤ ((T : ℝ)*α)*(1/(Q : ℝ)^2) := by
    have hh : 2 ≤ ((T : ℝ)*α)/(Q : ℝ)^2 := (le_div_iff₀ hQsq).2 hTα
    convert hh using 1; ring
  have hprQ : p*r ≤ Q*Q := Nat.mul_le_mul hpQ hrQ
  have hqsQ : q*s ≤ Q*Q := Nat.mul_le_mul hqQ hsQ
  have hprpos : 0 < p*r := Nat.mul_pos hp hr
  have hqspos : 0 < q*s := Nat.mul_pos hq hs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsep := AgentAE.log_nat_separation hprpos hlt hqsQ
    have hsep' : (1 : ℝ)/(Q : ℝ)^2 ≤ -L := by
      rw [hLprod]
      simpa [Nat.cast_mul, pow_two] using hsep
    have hh := mul_le_mul_of_nonneg_left hsep' (show 0 ≤ (T : ℝ)*α by positivity)
    nlinarith only [herr.1, hone, hh]
  · have hsep := AgentAE.log_nat_separation hqspos hgt hprQ
    have hsep' : (1 : ℝ)/(Q : ℝ)^2 ≤ L := by
      rw [hLprod]
      simpa [Nat.cast_mul, pow_two] using hsep
    have hh := mul_le_mul_of_nonneg_left hsep' (show 0 ≤ (T : ℝ)*α by positivity)
    nlinarith only [herr.2, hone, hh]

/-- Prime factorization converts the product certificate into Sidonicity,
including repeated summands. -/
theorem circular_prefix_prime_sidon (Q T : ℕ) (α : ℝ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ Q ∧ Q ≤ 64*p)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32)
    (hT : 128*Q^2 ≤ T) :
    IsSidon ((S.image (circularLogPrefix T α) : Finset ℕ) : Set ℕ) := by
  intro a ha b hb c hc d hd heq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hpp, hpQ, hpL⟩ := hS p hp
  obtain ⟨hqp, hqQ, hqL⟩ := hS q hq
  obtain ⟨hrp, hrQ, hrL⟩ := hS r hr
  obtain ⟨hsp, hsQ, hsL⟩ := hS s hs
  have hprod := circular_prefix_sum_forces_product Q T p q r s α
    hpp.pos hqp.pos hrp.pos hsp.pos hpQ hqQ hrQ hsQ hpL hqL hrL hsL halow haup hT heq
  have hdvd : p ∣ q*s := hprod ▸ dvd_mul_right p r
  rcases (hpp.dvd_mul).1 hdvd with hpq | hps
  · have he : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqp).1 hpq
    subst q
    have he' : r = s := Nat.mul_left_cancel hpp.pos hprod
    subst s
    exact Or.inl ⟨rfl, rfl⟩
  · have he : p = s := (Nat.prime_dvd_prime_iff_eq hpp hsp).1 hps
    subst s
    have hprod' : p*r = p*q := by simpa [Nat.mul_comm] using hprod
    have he' : r = q := Nat.mul_left_cancel hpp.pos hprod'
    subst q
    exact Or.inr ⟨rfl, rfl⟩

/-- On the band the circular prefix is injective, so rounding loses no
prime labels at all. -/
theorem circular_prefix_injOn (Q T : ℕ) (α : ℝ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ Q ∧ Q ≤ 64*p)
    (halow : (1 : ℝ)/64 ≤ α) (haup : α ≤ (1 : ℝ)/32)
    (hT : 128*Q^2 ≤ T) :
    Set.InjOn (circularLogPrefix T α) (S : Set ℕ) := by
  intro p hp q hq he
  have hs := circular_prefix_prime_sidon Q T α S hS halow haup hT
  have hp' : circularLogPrefix T α p ∈ S.image (circularLogPrefix T α) :=
    Finset.mem_image.mpr ⟨p, hp, rfl⟩
  have hq' : circularLogPrefix T α q ∈ S.image (circularLogPrefix T α) :=
    Finset.mem_image.mpr ⟨q, hq, rfl⟩
  -- Use the product theorem rather than Sidonicity of the image, since
  -- Sidonicity alone does not imply the map from labels is injective.
  have hpinfo := hS p hp
  have hqinfo := hS q hq
  have hprod : p*p = q*q := circular_prefix_sum_forces_product Q T p q p q α
    hpinfo.1.pos hqinfo.1.pos hpinfo.1.pos hqinfo.1.pos
    hpinfo.2.1 hqinfo.2.1 hpinfo.2.1 hqinfo.2.1
    hpinfo.2.2 hqinfo.2.2 hpinfo.2.2 hqinfo.2.2 halow haup hT (by rw [he])
  nlinarith

#print axioms circularLogPrefix_lt
#print axioms log_band_difference
#print axioms circular_prefix_sum_forces_product
#print axioms circular_prefix_prime_sidon
#print axioms circular_prefix_injOn

end AgentAK
