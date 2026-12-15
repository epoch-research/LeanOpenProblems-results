import FormalConjecturesUtil

/-! An independent elementary upper bound for squarefree gaps.

This is partial work on the specification, not a proof of either target theorem.
This file does not depend on either theorem in the specification.
-/

open Filter Real Asymptotics Finset Function

namespace Independent208Cubic

/-- The sequence of squarefree natural numbers. -/
noncomputable def s : ℕ → ℕ := Nat.nth Squarefree

-- The exact input definition, rechecked by definitional equality.
example : s = Nat.nth Squarefree := rfl

lemma squarefree_s (n : ℕ) : Squarefree (s n) :=
  Nat.nth_mem_of_infinite Nat.squarefree_infinite n

lemma strictMono_s : StrictMono s := Nat.nth_strictMono Nat.squarefree_infinite

lemma positive_s (n : ℕ) : 0 < s n := Nat.pos_of_ne_zero (squarefree_s n).ne_zero

lemma no_squarefree_between (n x : ℕ) (h₁ : s n < x) (h₂ : x < s (n + 1)) :
    ¬Squarefree x := by
  intro hx
  have hle := Nat.le_nth_of_lt_nth_succ (p := Squarefree) (k := n) h₂ hx
  exact (not_le_of_gt h₁) hle

set_option maxRecDepth 8192 in
/-- A simple upper bound for π using the fraction of residues coprime to 210. -/
theorem prime_count_linear (h : ℕ) :
    (Nat.primeCounting h : ℝ) ≤ (8 / 35 : ℝ) * h + 94 := by
  have ht : Nat.totient 210 = 48 := by decide
  have hc : Nat.primeCounting 210 = 46 := by decide
  by_cases hh : 210 ≤ h
  · have hh' : 210 + (h - 210) = h := Nat.add_sub_of_le hh
    have hb := Nat.primeCounting_add_le (a := 210) (k := 210)
      (by decide) (by decide) (h - 210)
    rw [hh', hc, ht] at hb
    have hr : (Nat.primeCounting h : ℝ) ≤ 46 + 48 * ((h - 210 : ℕ) : ℝ) / 210 + 48 := by
      have hr' : (Nat.primeCounting h : ℝ) ≤ 46 + 48 * (((h - 210 : ℕ) / 210 : ℕ) : ℝ) + 48 := by
        exact_mod_cast (show Nat.primeCounting h ≤ 46 + 48 * ((h - 210) / 210) + 48 by omega)
      have hd : (((h - 210 : ℕ) / 210 : ℕ) : ℝ) ≤ ((h - 210 : ℕ) : ℝ) / 210 := by
        simpa using (Nat.cast_div_le (α := ℝ) (m := h - 210) (n := 210))
      linarith
    have hs : ((h - 210 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 210
    linarith
  · have hm := Nat.monotone_primeCounting (show h ≤ 210 by omega)
    rw [hc] at hm
    have hm' : (Nat.primeCounting h : ℝ) ≤ 46 := by exact_mod_cast hm
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    linarith

/-- Chebyshev's library estimate implies that π(n) / n tends to zero. -/
theorem prime_count_sublinear (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ δ * n := by
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hcheb : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * n / Real.log n := by
    have hh := hnat.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
    simpa only [Nat.floor_natCast] using hh
  have hlog : ∀ᶠ n : ℕ in atTop,
      (Real.log 4 + 1) / δ + 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop _
  filter_upwards [hcheb, hlog] with n hn hlogn
  have hconstant : 0 < Real.log 4 + 1 := by positivity
  have hdivpos : 0 < (Real.log 4 + 1) / δ := div_pos hconstant hδ
  have hlogpos : 0 < Real.log (n:ℝ) := by linarith
  have hscale : Real.log 4 + 1 ≤ δ * Real.log (n:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hlogn hδ.le
    have heq : δ * ((Real.log 4 + 1) / δ + 1) = Real.log 4 + 1 + δ := by
      field_simp
    rw [heq] at hh
    linarith
  have hnmul := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  refine hn.trans ((div_le_iff₀ hlogpos).mpr ?_)
  nlinarith

/-- There are at most `H / d + 1` multiples of `d` in a half-open interval of length H. -/
lemma card_multiples (X H d : ℕ) :
    ((Finset.Ioc X (X + H)).filter (fun t => d ∣ t)).card ≤ H / d + 1 := by
  let A := (Finset.Ioc 0 (X + H)).filter (fun t => d ∣ t)
  let B := (Finset.Ioc 0 X).filter (fun t => d ∣ t)
  have hsub : B ⊆ A := by
    intro t ht
    simp only [B, A, Finset.mem_filter, Finset.mem_Ioc] at ht ⊢
    omega
  have hset : ((Finset.Ioc X (X + H)).filter (fun t => d ∣ t)) = A \ B := by
    ext t
    simp only [A, B, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]
    omega
  rw [hset, Finset.card_sdiff_of_subset hsub]
  dsimp [A, B]
  rw [Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]
  apply Nat.sub_le_iff_le_add'.2
  simpa only [← Nat.add_assoc] using Nat.add_div_le_div_add_div_add_one X H d

lemma reciprocal_square_step (k : ℕ) :
    (1 : ℝ) / ((k : ℝ) + 3)^2 ≤ 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  field_simp
  nlinarith

/-- A crude bound on the reciprocal-square series, proved by telescoping. -/
lemma reciprocal_square_sum (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((i : ℝ) + 2)^2) ≤ 3 / 4 := by
  have hs : ∀ k : ℕ,
      (∑ i ∈ Finset.range (k + 1), (1 : ℝ) / ((i : ℝ) + 2)^2)
        ≤ 3 / 4 - 1 / ((k : ℝ) + 2) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show Nat.succ k + 1 = (k + 1) + 1 by omega, Finset.sum_range_succ]
      have h := reciprocal_square_step k
      push_cast
      rw [show (k : ℝ) + 1 + 2 = (k : ℝ) + 3 by ring]
      linarith
  have hnon : 0 ≤ (1 : ℝ) / ((k : ℝ) + 2) := by positivity
  linarith [hs k]

/-- Numbers of (X,X+H] not divisible by a prime square with prime ≤ H. -/
noncomputable def survivors (X H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (X + H)).filter
    (fun t => ∀ p : ℕ, p.Prime → p ≤ H → ¬p^2 ∣ t)

/-- A uniform survivor lower bound with an explicit prime-counting error. -/
theorem survivors_lower_pi (X H : ℕ) :
    (1 / 4 : ℝ) * H - Nat.primeCounting H ≤ ((survivors X H).card : ℝ) := by
  classical
  let I := Finset.Ioc X (X + H)
  let Good (t : ℕ) := ∀ p : ℕ, p.Prime → p ≤ H → ¬p^2 ∣ t
  let Bad := I.filter (fun t => ¬Good t)
  let T := (Finset.range (H + 1)).filter (fun i => (i + 2).Prime ∧ i + 2 ≤ H)
  let F (i : ℕ) := I.filter (fun t => (i + 2)^2 ∣ t)
  have hcover : Bad ⊆ T.biUnion F := by
    intro t ht
    have hti : t ∈ I := (Finset.mem_filter.mp ht).1
    have hbad : ¬Good t := (Finset.mem_filter.mp ht).2
    dsimp only [Good] at hbad
    push Not at hbad
    obtain ⟨p, hp, hpH, hd⟩ := hbad
    let i := p - 2
    have hip : i + 2 = p := by dsimp [i]; have := hp.two_le; omega
    have hi : i ∈ T := by
      simp only [T, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_, ?_⟩
      · dsimp [i]; have := hp.two_le; omega
      · simpa only [hip] using hp
      · simpa only [hip] using hpH
    apply Finset.mem_biUnion.mpr
    exact ⟨i, hi, Finset.mem_filter.mpr ⟨hti, by simpa only [hip] using hd⟩⟩
  have hcard : Bad.card ≤ ∑ i ∈ T, (F i).card :=
    (Finset.card_le_card hcover).trans (Finset.card_biUnion_le (s := T) (t := F))
  have hpoint (i : ℕ) : ((F i).card : ℝ) ≤
      (H : ℝ) * (1 / ((i : ℝ) + 2)^2) + 1 := by
    have ha := card_multiples X H ((i + 2)^2)
    have hb : ((F i).card : ℝ) ≤ ((H / ((i + 2)^2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast ha
    have hc := (Nat.cast_div_le (α := ℝ) (m := H) (n := (i + 2)^2))
    push_cast at hb hc
    have hd : ((H / ((i + 2)^2) : ℕ) : ℝ) ≤ (H : ℝ) / ((i : ℝ) + 2)^2 := by
      simpa using hc
    calc
      ((F i).card : ℝ) ≤ ((H / ((i + 2)^2) : ℕ) : ℝ) + 1 := hb
      _ ≤ (H : ℝ) / ((i : ℝ) + 2)^2 + 1 := by linarith
      _ = (H : ℝ) * (1 / ((i : ℝ) + 2)^2) + 1 := by ring
  have hrecip : (∑ i ∈ T, (1 : ℝ) / ((i : ℝ) + 2)^2) ≤ 3 / 4 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (H + 1), (1 : ℝ) / ((i : ℝ) + 2)^2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i hi hit
        positivity
      _ ≤ 3 / 4 := reciprocal_square_sum H
  have hT : T.card ≤ Nat.primeCounting H := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn (fun i : ℕ => i + 2)
    · intro i hi
      have hi' := (Finset.mem_filter.mp hi).2
      exact Nat.mem_primesLE.mpr ⟨hi'.2, hi'.1⟩
    · intro i hi j hj hij
      dsimp only at hij
      omega
  have hsum : (∑ i ∈ T, ((F i).card : ℝ)) ≤
      (H : ℝ) * (3 / 4) + (Nat.primeCounting H : ℝ) := by
    have hTR : (T.card : ℝ) ≤ Nat.primeCounting H := by exact_mod_cast hT
    calc
      _ ≤ ∑ i ∈ T, ((H : ℝ) * (1 / ((i : ℝ) + 2)^2) + 1) :=
        Finset.sum_le_sum (fun i _ => hpoint i)
      _ = (H : ℝ) * (∑ i ∈ T, (1 : ℝ) / ((i : ℝ) + 2)^2) + T.card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      _ ≤ (H : ℝ) * (3 / 4) + Nat.primeCounting H := by
        gcongr
  have hcardR : (Bad.card : ℝ) ≤ (H : ℝ) * (3 / 4) + Nat.primeCounting H := by
    exact (by exact_mod_cast hcard : (Bad.card : ℝ) ≤ ∑ i ∈ T, ((F i).card : ℝ)).trans hsum
  have hpartition := Finset.card_filter_add_card_filter_not (s := I) Good
  have hpartitionR : (((I.filter Good).card : ℕ) : ℝ) + Bad.card = H := by
    have hcast : (((I.filter Good).card + Bad.card : ℕ) : ℝ) = (I.card : ℝ) := by
      exact_mod_cast hpartition
    simpa [I] using hcast
  change (1 / 4 : ℝ) * H - Nat.primeCounting H ≤ (((I.filter Good).card : ℕ) : ℝ)
  linarith

/-- There are linearly many small-prime sieve survivors, uniformly in X. -/
theorem survivors_lower (X H : ℕ) :
    (3 / 140 : ℝ) * H - 94 ≤ ((survivors X H).card : ℝ) := by
  have hs := survivors_lower_pi X H
  have hp := prime_count_linear H
  linarith

/-- Every small-prime survivor that is not squarefree has a large prime square divisor. -/
lemma survivor_large_prime {X H t : ℕ}
    (ht : t ∈ survivors X H) (hns : ¬Squarefree t) :
    ∃ p : ℕ, p.Prime ∧ H < p ∧ p^2 ∣ t := by
  classical
  have hgood : ∀ p : ℕ, p.Prime → p ≤ H → ¬p^2 ∣ t := by
    change t ∈ (Finset.Ioc X (X + H)).filter
      (fun t => ∀ p : ℕ, p.Prime → p ≤ H → ¬p^2 ∣ t) at ht
    exact (Finset.mem_filter.mp ht).2
  have hbad : ∃ p : ℕ, p.Prime ∧ p * p ∣ t := by
    have hn := (Nat.squarefree_iff_prime_squarefree (n := t)).not.mp hns
    push Not at hn
    exact hn
  obtain ⟨p, hp, hdiv⟩ := hbad
  have hdiv' : p^2 ∣ t := by simpa [pow_two] using hdiv
  have hpH : H < p := by
    by_contra h
    exact hgood p hp (by omega) hdiv'
  exact ⟨p, hp, hpH, hdiv'⟩

lemma survivor_large_square {X H t : ℕ}
    (ht : t ∈ survivors X H) (hns : ¬Squarefree t) :
    ∃ d : ℕ, H < d ∧ d^2 ∣ t := by
  obtain ⟨p, _, hp, hd⟩ := survivor_large_prime ht hns
  exact ⟨p, hp, hd⟩

/-- Squares with a common positive cofactor are too far apart to coexist in a
short interval. No primality or squarefreeness hypothesis is needed. -/
lemma square_spacing {X H b a c : ℕ} (hshort : H^2 ≤ 4*X)
    (hb : 0 < b) (hac : a < c) (hn : X < a^2*b) :
    X + H < c^2*b := by
  have hb2 : b ≤ b*b := by nlinarith
  have hbax : a^2*b ≤ (a*b)^2 := by
    calc
      a^2*b ≤ a^2*(b*b) := Nat.mul_le_mul_left _ hb2
      _ = (a*b)^2 := by ring
  have hh : H < 2*(a*b) := by
    by_contra hnle
    have hsquare : (2*(a*b))^2 ≤ H^2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith
  have hac' : a+1 ≤ c := by omega
  have hpow : (a+1)^2 ≤ c^2 := Nat.pow_le_pow_left hac' 2
  have hmul := Nat.mul_le_mul_right b hpow
  nlinarith

/-- Terms in (X,X+H] with some square divisor whose root is greater than H. -/
noncomputable def largeSquareTail (X H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (X+H)).filter (fun t => ∃ d : ℕ, H < d ∧ d^2 ∣ t)

/-- A cofactor-injection bound for the large-square tail. -/
theorem card_largeSquareTail_le (X H : ℕ) (hH : 0 < H) (hshort : H^2 ≤ 4*X) :
    (largeSquareTail X H).card ≤ (X+H)/H^2 := by
  classical
  let d (t : ℕ) := if h : ∃ q : ℕ, H < q ∧ q^2 ∣ t then Classical.choose h else 0
  let b (t : ℕ) := t / (d t)^2
  have hdata (t : ℕ) (ht : t ∈ largeSquareTail X H) :
      X < t ∧ t ≤ X+H ∧ H < d t ∧ (d t)^2 * b t = t ∧ 0 < b t := by
    have ht' : t ∈ (Finset.Ioc X (X+H)).filter
        (fun t => ∃ q : ℕ, H < q ∧ q^2 ∣ t) := by simpa [largeSquareTail] using ht
    obtain ⟨htI, hex⟩ := Finset.mem_filter.mp ht'
    obtain ⟨hlt, hle⟩ := Finset.mem_Ioc.mp htI
    have hd : H < d t ∧ (d t)^2 ∣ t := by
      simpa only [d, dif_pos hex] using Classical.choose_spec hex
    have heq : (d t)^2 * b t = t := by
      dsimp [b]
      exact Nat.mul_div_cancel' hd.2
    have hbpos : 0 < b t := by
      by_contra hn
      have hz : b t = 0 := by omega
      rw [hz, mul_zero] at heq
      omega
    exact ⟨hlt, hle, hd.1, heq, hbpos⟩
  have hb_bound (t : ℕ) (ht : t ∈ largeSquareTail X H) :
      b t ≤ (X+H)/H^2 := by
    obtain ⟨htlo, hthi, hdgt, heq, hbpos⟩ := hdata t ht
    apply (Nat.le_div_iff_mul_le (pow_pos hH 2)).mpr
    have hs : H^2 ≤ (d t)^2 := Nat.pow_le_pow_left (by omega) 2
    have hm := Nat.mul_le_mul_left (b t) hs
    nlinarith
  have hinj : Set.InjOn b (↑(largeSquareTail X H) : Set ℕ) := by
    intro t ht u hu hbu
    obtain ⟨htlo, hthi, hdt, hteq, hbt⟩ := hdata t ht
    obtain ⟨hulo, huhi, hdu, hueq, hbu_pos⟩ := hdata u hu
    by_cases hde : d t = d u
    · calc
        t = (d t)^2 * b t := hteq.symm
        _ = (d u)^2 * b u := by rw [hde, hbu]
        _ = u := hueq
    · rcases lt_or_gt_of_ne hde with hlt | hlt
      · have hstart : X < (d t)^2 * b t := by simpa only [hteq] using htlo
        have hend : (d u)^2 * b t ≤ X+H := by simpa only [hbu, hueq] using huhi
        have hspace := square_spacing hshort hbt hlt hstart
        omega
      · have hstart : X < (d u)^2 * b u := by simpa only [hueq] using hulo
        have hend : (d t)^2 * b u ≤ X+H := by simpa only [← hbu, hteq] using hthi
        have hspace := square_spacing hshort hbu_pos hlt hstart
        omega
  have hc : (largeSquareTail X H).card ≤ (Finset.Ioc 0 ((X+H)/H^2)).card := by
    apply Finset.card_le_card_of_injOn b
    · intro t ht
      exact Finset.mem_Ioc.mpr ⟨(hdata t ht).2.2.2.2, hb_bound t ht⟩
    · exact hinj
  simpa using hc

/-- The tail with an independent cutoff R (typically R is a multiple of H). -/
noncomputable def squareTail (X H R : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (X+H)).filter (fun t => ∃ d : ℕ, R < d ∧ d^2 ∣ t)

/-- A tail estimate obtained by enlarging the interval to length R. -/
theorem card_squareTail_le (X H R : ℕ) (hHR : H ≤ R) (hR : 0 < R) :
    (squareTail X H R).card ≤ (X+R)/R^2 := by
  classical
  by_cases hnon : (squareTail X H R).Nonempty
  · obtain ⟨t, ht⟩ := hnon
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨htlo, hthi⟩ := Finset.mem_Ioc.mp ht'.1
    obtain ⟨d, hd, hdvd⟩ := ht'.2
    have hdivle : d^2 ≤ t := Nat.le_of_dvd (by omega) hdvd
    have hpow : (R+1)^2 ≤ d^2 := Nat.pow_le_pow_left (by omega) 2
    have hshort : R^2 ≤ 4*X := by nlinarith
    have hsub : squareTail X H R ⊆ largeSquareTail X R := by
      intro y hy
      have hy' := Finset.mem_filter.mp hy
      have ⟨hylo, hyhi⟩ := Finset.mem_Ioc.mp hy'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hylo, by omega⟩, hy'.2⟩
    exact (Finset.card_le_card hsub).trans (card_largeSquareTail_le X R hR hshort)
  · have hz : squareTail X H R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
    simp [hz]

/-- Terms of an interval carrying a square of a prime in (H,R]. -/
noncomputable def mediumBad (X H R : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (X+H)).filter
    (fun t => ∃ p : ℕ, p.Prime ∧ H < p ∧ p ≤ R ∧ p^2 ∣ t)

/-- Each such prime can divide at most one interval element. -/
theorem card_mediumBad_le (X H R : ℕ) : (mediumBad X H R).card ≤ Nat.primeCounting R := by
  classical
  let I := Finset.Ioc X (X+H)
  let P := (Nat.primesLE R).filter (fun p => H < p)
  let F (p : ℕ) := I.filter (fun t => p^2 ∣ t)
  have hcover : mediumBad X H R ⊆ P.biUnion F := by
    intro t ht
    obtain ⟨htI, p, hp, hpH, hpR, hdiv⟩ := Finset.mem_filter.mp ht
    apply Finset.mem_biUnion.mpr
    refine ⟨p, ?_, Finset.mem_filter.mpr ⟨htI, hdiv⟩⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpR, hp⟩, hpH⟩
  have hpoint (p : ℕ) (hp : p ∈ P) : (F p).card ≤ 1 := by
    have hp' := Finset.mem_filter.mp hp
    have hpPrime := (Nat.mem_primesLE.mp hp'.1).2
    have hpgt : H < p := hp'.2
    have hHsq : H < p^2 := by have := hpPrime.two_le; nlinarith
    have hdiv : H / p^2 = 0 := Nat.div_eq_of_lt hHsq
    have hh := card_multiples X H (p^2)
    simpa only [F, I, hdiv, zero_add] using hh
  calc
    (mediumBad X H R).card ≤ ∑ p ∈ P, (F p).card :=
      (Finset.card_le_card hcover).trans (Finset.card_biUnion_le (s := P) (t := F))
    _ ≤ ∑ _p ∈ P, 1 := Finset.sum_le_sum (fun p hp => hpoint p hp)
    _ = P.card := by simp
    _ ≤ (Nat.primesLE R).card := Finset.card_filter_le _ _
    _ = Nat.primeCounting R := Nat.primesLE_card_eq_primeCounting R

/-- In a squarefree-free interval, small-prime sieve survivors must be
accounted for by medium prime squares or by the cofactor-injection tail. -/
theorem sieve_transfer {X H R : ℕ} (hH : 10000 ≤ H) (hHR : H ≤ R)
    (hbad : ∀ t : ℕ, X < t → t ≤ X+H → ¬Squarefree t) :
    (H : ℝ)/100 ≤ (Nat.primeCounting R : ℝ) + ((X:ℝ)+R)/(R:ℝ)^2 := by
  classical
  let Good := survivors X H
  let A := Good.filter (fun t => t ∈ mediumBad X H R)
  let B := Good.filter (fun t => t ∉ mediumBad X H R)
  have hsurv : (H:ℝ)/100 ≤ (Good.card : ℝ) := by
    have hs := survivors_lower X H
    have hHR' : (10000:ℝ) ≤ H := by exact_mod_cast hH
    linarith
  have hA : A.card ≤ Nat.primeCounting R := by
    have hs : A ⊆ mediumBad X H R := fun t ht => (Finset.mem_filter.mp ht).2
    exact (Finset.card_le_card hs).trans (card_mediumBad_le X H R)
  have hBsub : B ⊆ squareTail X H R := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    have htI : t ∈ Finset.Ioc X (X+H) := (Finset.mem_filter.mp ht'.1).1
    have ⟨htlo, hthi⟩ := Finset.mem_Ioc.mp htI
    obtain ⟨p, hp, hpH, hdiv⟩ := survivor_large_prime ht'.1 (hbad t htlo hthi)
    have hpR : R < p := by
      by_contra hh
      have hpRle : p ≤ R := by omega
      have hmed : t ∈ mediumBad X H R :=
        Finset.mem_filter.mpr ⟨htI, p, hp, hpH, hpRle, hdiv⟩
      exact ht'.2 hmed
    exact Finset.mem_filter.mpr ⟨htI, p, hpR, hdiv⟩
  have hB : B.card ≤ (X+R)/R^2 :=
    (Finset.card_le_card hBsub).trans (card_squareTail_le X H R hHR (by omega))
  have hpart : A.card + B.card = Good.card := by
    exact Finset.card_filter_add_card_filter_not (s := Good) (fun t => t ∈ mediumBad X H R)
  have hpartR : (A.card:ℝ) + B.card = Good.card := by exact_mod_cast hpart
  have hAR : (A.card:ℝ) ≤ Nat.primeCounting R := by exact_mod_cast hA
  have hBR : (B.card:ℝ) ≤ ((X:ℝ)+R)/(R:ℝ)^2 := by
    have hh : (B.card:ℝ) ≤ (((X+R)/R^2 : ℕ):ℝ) := by exact_mod_cast hB
    have hd := Nat.cast_div_le (α := ℝ) (m := X+R) (n := R^2)
    push_cast at hd
    exact hh.trans hd
  linarith

/-- A long squarefree-free interval must begin at a height at least cubic in
its length. This is an unconditional, explicit weaker substitute for the
all-exponent assertion in the specification. -/
theorem squarefree_free_interval_cubic {X H : ℕ} (hH : 10000 ≤ H)
    (hbad : ∀ t : ℕ, X < t → t ≤ X+H → ¬Squarefree t) : H^3 ≤ 200*X := by
  classical
  have hHR : (10000 : ℝ) ≤ H := by exact_mod_cast hH
  have hsurv : (H : ℝ) / 100 ≤ ((survivors X H).card : ℝ) := by
    have hs := survivors_lower X H
    linarith
  have hpos : 0 < (survivors X H).card := by
    have hc : (0 : ℝ) < ((survivors X H).card : ℝ) := by linarith
    exact_mod_cast hc
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  have htI : t ∈ Finset.Ioc X (X+H) := (Finset.mem_filter.mp ht).1
  have ⟨htlo, hthi⟩ := Finset.mem_Ioc.mp htI
  obtain ⟨d, hdH, hdiv⟩ := survivor_large_square ht (hbad t htlo hthi)
  have hdivle : d^2 ≤ t := Nat.le_of_dvd (by omega) hdiv
  have hpow : (H+1)^2 ≤ d^2 := Nat.pow_le_pow_left (by omega) 2
  have hHsq : H^2 < X := by nlinarith
  have hshort : H^2 ≤ 4*X := by nlinarith
  have hsub : survivors X H ⊆ largeSquareTail X H := by
    intro y hy
    have hyI : y ∈ Finset.Ioc X (X+H) := (Finset.mem_filter.mp hy).1
    have ⟨hylo, hyhi⟩ := Finset.mem_Ioc.mp hyI
    have hw := survivor_large_square hy (hbad y hylo hyhi)
    exact Finset.mem_filter.mpr ⟨hyI, hw⟩
  have hcount : (survivors X H).card ≤ (X+H)/H^2 :=
    (Finset.card_le_card hsub).trans (card_largeSquareTail_le X H (by omega) hshort)
  have hcountR : ((survivors X H).card : ℝ) ≤ (((X+H)/H^2 : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hdivR : (((X+H)/H^2 : ℕ) : ℝ) ≤ ((X:ℝ) + H)/(H:ℝ)^2 := by
    have hd := Nat.cast_div_le (α := ℝ) (m := X+H) (n := H^2)
    push_cast at hd
    exact hd
  have hHpos : 0 < (H:ℝ) := by linarith
  have hsqpos : 0 < (H:ℝ)^2 := pow_pos hHpos 2
  have hmul : (H:ℝ)/100 * (H:ℝ)^2 ≤ (X:ℝ)+H := by
    apply (le_div_iff₀ hsqpos).mp
    exact hsurv.trans (hcountR.trans hdivR)
  have hHleX : H ≤ X := by nlinarith
  have hHleXR : (H:ℝ) ≤ X := by exact_mod_cast hHleX
  have hcubeR : (H:ℝ)^3 ≤ 200*(X:ℝ) := by nlinarith
  exact_mod_cast hcubeR

/-- For every fixed M, an H-long squarefree-free interval eventually must
start beyond M·H³. This is an elementary-strength consequence of the
small-prime sieve, cofactor injection and Chebyshev's prime-counting bound. -/
theorem squarefree_free_interval_supercubic (M : ℕ) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ,
      (∀ t : ℕ, X < t → t ≤ X+H → ¬Squarefree t) → M*H^3 ≤ X := by
  let L := 200*(M+1)
  have hL : 0 < L := by dsimp [L]; positivity
  have hLsq : 200*(M+1) ≤ L^2 := by
    have h : L ≤ L^2 := by nlinarith
    simpa only [L] using h
  let δ : ℝ := 1/(200*(L:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (prime_count_sublinear δ hδ)
  refine ⟨max 10000 (max N L), ?_⟩
  intro H hH X hbad
  have hHbig : 10000 ≤ H := (le_max_left _ _).trans hH
  have hNle : N ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hLH : L ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have hHLH : H ≤ L*H := Nat.le_mul_of_pos_left H hL
  have hNleLH : N ≤ L*H := hNle.trans hHLH
  have hπ := hN (L*H) hNleLH
  have hπbound : (Nat.primeCounting (L*H):ℝ) ≤ (H:ℝ)/200 := by
    have heq : δ * ((L*H : ℕ):ℝ) = (H:ℝ)/200 := by
      dsimp [δ]
      push_cast
      field_simp
    rwa [heq] at hπ
  have htransfer := sieve_transfer hHbig hHLH hbad
  push_cast at htransfer
  have hfrac : (H:ℝ)/200 ≤ ((X:ℝ)+(L:ℝ)*H)/((L:ℝ)*(H:ℝ))^2 := by linarith
  have hLpos : (0:ℝ) < L := by exact_mod_cast hL
  have hHpos : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hdenom : 0 < ((L:ℝ)*(H:ℝ))^2 := pow_pos (mul_pos hLpos hHpos) 2
  have hmain : (H:ℝ)/200 * ((L:ℝ)*(H:ℝ))^2 ≤ (X:ℝ)+(L:ℝ)*H :=
    (le_div_iff₀ hdenom).mp hfrac
  have hHcube : L*H ≤ H^3 := by
    have hh : L*H ≤ H^2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right H hLH
    exact hh.trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 3))
  have hHcubeR : (L:ℝ)*H ≤ (H:ℝ)^3 := by exact_mod_cast hHcube
  have hLsqR : (200:ℝ)*((M:ℝ)+1) ≤ (L:ℝ)^2 := by exact_mod_cast hLsq
  have hnonneg : 0 ≤ (H:ℝ)^3/200 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hLsqR hnonneg
  have hlow : ((M:ℝ)+1)*(H:ℝ)^3 ≤ (H:ℝ)/200 * ((L:ℝ)*(H:ℝ))^2 := by
    calc
      _ = (200*((M:ℝ)+1))*((H:ℝ)^3/200) := by ring
      _ ≤ (L:ℝ)^2*((H:ℝ)^3/200) := hmul
      _ = (H:ℝ)/200 * ((L:ℝ)*(H:ℝ))^2 := by ring
  have hresult : (M:ℝ)*(H:ℝ)^3 ≤ X := by linarith only [hlow, hmain, hHcubeR]
  exact_mod_cast hresult

/-- A global explicit cubic inequality for every consecutive squarefree gap. -/
theorem gap_cube (n : ℕ) : (s (n+1) - s n)^3 ≤ 10000^3 * s n := by
  let g := s (n+1) - s n
  have hstep : s n < s (n+1) := strictMono_s (Nat.lt_succ_self n)
  have hgpos : 0 < g := by dsimp [g]; omega
  by_cases hg : 10001 ≤ g
  · let H := g - 1
    have hH : 10000 ≤ H := by dsimp [H]; omega
    have hHlt : s n + H < s (n+1) := by dsimp [H, g]; omega
    have hno : ∀ t : ℕ, s n < t → t ≤ s n + H → ¬Squarefree t := by
      intro t htlo hthi
      apply no_squarefree_between n t htlo
      omega
    have hcube : H^3 ≤ 200 * s n := squarefree_free_interval_cubic hH hno
    have hgle : g ≤ 2*H := by dsimp [H]; omega
    have hpow := Nat.pow_le_pow_left hgle 3
    have hprod := Nat.mul_le_mul_left 8 hcube
    have heq : (2*H)^3 = 8*H^3 := by ring
    have hc : 1600 ≤ (10000:ℕ)^3 := by norm_num
    calc
      g^3 ≤ (2*H)^3 := hpow
      _ = 8*H^3 := heq
      _ ≤ 8*(200*s n) := hprod
      _ ≤ 10000^3 * s n := by nlinarith
  · have hsmall : g ≤ 10000 := by omega
    have hs : 1 ≤ s n := positive_s n
    have hpow := Nat.pow_le_pow_left hsmall 3
    calc
      g^3 ≤ 10000^3 := hpow
      _ ≤ 10000^3 * s n := by nlinarith

lemma gap_cast (n : ℕ) :
    ((s (n+1) - s n : ℕ) : ℝ) = (s (n+1) : ℝ) - (s n : ℝ) := by
  exact Nat.cast_sub (strictMono_s (Nat.lt_succ_self n)).le

/-- An explicit `1/3`-exponent bound, checked for the actual specified sequence. -/
theorem gap_real_cuberoot (n : ℕ) :
    (s (n+1) : ℝ) - (s n : ℝ) ≤ 10000 * (s n : ℝ) ^ (1 / 3 : ℝ) := by
  have hn : 0 ≤ (s n : ℝ) := Nat.cast_nonneg _
  have hroot : ((s n : ℝ) ^ (1 / 3 : ℝ))^3 = s n := by
    have hr := Real.rpow_inv_natCast_pow (n := 3) hn (by norm_num)
    simpa only [Nat.cast_ofNat, one_div] using hr
  have hcube : (((s (n+1) - s n : ℕ) : ℝ))^3 ≤ (10000:ℝ)^3 * (s n : ℝ) := by
    exact_mod_cast gap_cube n
  have heq : (10000 * (s n : ℝ) ^ (1/3 : ℝ))^3 = (10000:ℝ)^3 * (s n : ℝ) := by
    rw [mul_pow, hroot]
  have hleft : (0:ℝ) ≤ ((s (n+1) - s n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hright : (0:ℝ) ≤ 10000 * (s n : ℝ) ^ (1/3 : ℝ) := by positivity
  have hbound := (pow_le_pow_iff_left₀ hleft hright (by norm_num : (3:ℕ) ≠ 0)).mp (by
    rw [heq]
    exact hcube)
  simpa only [gap_cast] using hbound

/-- The specification's big-O claim holds for every exponent at least 1/3. -/
theorem bound_of_one_third_le (ε : ℝ) (hε : (1 : ℝ) / 3 ≤ ε) :
    (fun n => (s (n+1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^ε) := by
  apply Asymptotics.isBigO_iff'.mpr
  refine ⟨10000, by norm_num, Filter.Eventually.of_forall ?_⟩
  intro n
  have hgap : 0 ≤ (s (n+1) : ℝ) - (s n : ℝ) := by
    have hmono : s n ≤ s (n+1) := (strictMono_s (Nat.lt_succ_self n)).le
    exact sub_nonneg.mpr (by exact_mod_cast hmono)
  have hs : (1 : ℝ) ≤ s n := by exact_mod_cast positive_s n
  rw [Real.norm_eq_abs, abs_of_nonneg hgap, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) ε)]
  calc
    (s (n+1) : ℝ) - (s n : ℝ) ≤ 10000 * (s n : ℝ) ^ (1/3 : ℝ) := gap_real_cuberoot n
    _ ≤ 10000 * (s n : ℝ) ^ ε := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs hε) (by norm_num)

/-- The cubes of the gaps are little-o of the squarefree numbers, expressed
without any filters or real powers. -/
theorem eventual_gap_cube_times (M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M * (s (n+1) - s n)^3 ≤ s n := by
  obtain ⟨H₀, hH₀⟩ := squarefree_free_interval_supercubic (8*M)
  let B := max H₀ 1 + 1
  let N := M * B^3
  refine ⟨N, fun n hn => ?_⟩
  have hslarge : M * B^3 ≤ s n := hn.trans (strictMono_s.id_le n)
  let g := s (n+1) - s n
  let H := g - 1
  have hstep : s n < s (n+1) := strictMono_s (Nat.lt_succ_self n)
  have hgpos : 0 < g := by dsimp [g]; omega
  have hg : g = H+1 := by dsimp [H]; omega
  change M * g^3 ≤ s n
  by_cases hlarge : max H₀ 1 ≤ H
  · have hH₀le : H₀ ≤ H := (le_max_left _ _).trans hlarge
    have hHpos : 1 ≤ H := (le_max_right _ _).trans hlarge
    have hno : ∀ t : ℕ, s n < t → t ≤ s n + H → ¬Squarefree t := by
      intro t htlo hthi
      have htNext : t < s (n+1) := by dsimp [H, g] at hthi; omega
      exact no_squarefree_between n t htlo htNext
    have hx := hH₀ H hH₀le (s n) hno
    have hgle : g ≤ 2*H := by omega
    have hcube : g^3 ≤ 8*H^3 := by
      calc
        _ ≤ (2*H)^3 := Nat.pow_le_pow_left hgle 3
        _ = 8*H^3 := by ring
    calc
      M*g^3 ≤ M*(8*H^3) := Nat.mul_le_mul_left M hcube
      _ = (8*M)*H^3 := by ring
      _ ≤ s n := hx
  · have hsmall : g ≤ B := by dsimp [B]; omega
    exact (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hsmall 3)).trans hslarge

/-- The proposition stated by the first theorem in the specification. -/
def TargetProp : Prop :=
  ∀ ε > (0 : ℝ),
    (fun n => (s (n+1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^ε)

/-- A filter-free, real-power-free reformulation using only natural powers. -/
def NaturalPowerCriterion : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (s (n+1) - s n)^(k+1) ≤ s n

lemma gap_real_nonneg (n : ℕ) : 0 ≤ (s (n+1) : ℝ) - (s n : ℝ) := by
  rw [← gap_cast]
  exact Nat.cast_nonneg _

/-- Typeclass elaboration really performs real subtraction; nevertheless,
strict monotonicity makes it equal to the cast of natural subtraction. -/
theorem elaborated_subtraction (n : ℕ) :
    (s (n+1) - s n : ℝ) = (s (n+1) : ℝ) - (s n : ℝ) := rfl

theorem elaborated_rpow (n : ℕ) (ε : ℝ) :
    (s n : ℝ)^ε = Real.rpow (s n : ℝ) ε := rfl

theorem squarefree_nat_semantics (a : ℕ) :
    Squarefree a ↔ ∀ p : ℕ, p.Prime → ¬p^2 ∣ a := by
  simpa only [pow_two] using (Nat.squarefree_iff_prime_squarefree (n := a))

/-- The exact big-O quantifiers for a fixed exponent in the specification. -/
theorem bigO_unwrapped (ε : ℝ) :
    ((fun n => (s (n+1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^ε)) ↔
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (s (n+1) : ℝ) - (s n : ℝ) ≤ C * (s n : ℝ)^ε := by
  constructor
  · intro hh
    obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp hh
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
    refine ⟨C, hC, N, fun n hn => ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (gap_real_nonneg n),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) ε)] using hN n hn
  · rintro ⟨C, hC, N, hN⟩
    apply Asymptotics.isBigO_iff'.mpr
    refine ⟨C, hC, Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (gap_real_nonneg n),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) ε)] using hN n hn

/-- Because every positive exponent is quantified, the big-O constant may be
absorbed; it is equivalent to the eventual bound with constant exactly one. -/
theorem spec_iff_unscaled :
    TargetProp ↔
      ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (s (n+1) : ℝ) - (s n : ℝ) ≤ (s n : ℝ)^ε := by
  constructor
  · intro ht ε hε
    obtain ⟨C, hC, N, hN⟩ := (bigO_unwrapped (ε/2)).mp (ht (ε/2) (half_pos hε))
    have hxtend : Tendsto (fun n : ℕ => (s n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp strictMono_s.tendsto_atTop
    have hrootTend : Tendsto (fun n : ℕ => (s n : ℝ)^(ε/2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos hε)).comp hxtend
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hrootTend.eventually_ge_atTop C)
    refine ⟨max M N, fun n hn => ?_⟩
    have hMn : M ≤ n := (le_max_left _ _).trans hn
    have hNn : N ≤ n := (le_max_right _ _).trans hn
    have hpos : 0 < (s n : ℝ) := by exact_mod_cast positive_s n
    have hroot0 : 0 ≤ (s n : ℝ)^(ε/2) := Real.rpow_nonneg hpos.le _
    calc
      (s (n+1) : ℝ) - (s n : ℝ) ≤ C * (s n : ℝ)^(ε/2) := hN n hNn
      _ ≤ (s n : ℝ)^(ε/2) * (s n : ℝ)^(ε/2) :=
        mul_le_mul_of_nonneg_right (hM n hMn) hroot0
      _ = (s n : ℝ)^ε := by
        rw [← Real.rpow_add hpos]
        congr 1
        ring
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    apply (bigO_unwrapped ε).mpr
    refine ⟨1, by norm_num, N, fun n hn => ?_⟩
    simpa only [one_mul] using hN n hn

/-- Under the universal positive-exponent quantifier, big-O is equivalent
to little-o at every positive exponent. This is not an equivalence for a
single fixed exponent. -/
theorem spec_iff_all_littleO :
    TargetProp ↔
      ∀ ε > (0:ℝ), (fun n => (s (n+1)-s n : ℝ)) =o[atTop] (fun n => (s n:ℝ)^ε) := by
  constructor
  · intro ht ε hε
    obtain ⟨N, hN⟩ := (spec_iff_unscaled.mp ht) (ε/2) (half_pos hε)
    have hxtend : Tendsto (fun n : ℕ => (s n:ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp strictMono_s.tendsto_atTop
    have hrootTend : Tendsto (fun n : ℕ => (s n:ℝ)^(ε/2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos hε)).comp hxtend
    apply Asymptotics.isLittleO_iff_nat_mul_le.mpr
    intro q
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hrootTend.eventually_ge_atTop (q:ℝ))
    filter_upwards [Filter.eventually_ge_atTop (max M N)] with n hn
    have hMn : M ≤ n := (le_max_left _ _).trans hn
    have hNn : N ≤ n := (le_max_right _ _).trans hn
    have hpos : 0 < (s n:ℝ) := by exact_mod_cast positive_s n
    have hroot0 : 0 ≤ (s n:ℝ)^(ε/2) := Real.rpow_nonneg hpos.le _
    have hfull0 : 0 ≤ (s n:ℝ)^ε := Real.rpow_nonneg hpos.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (gap_real_nonneg n), Real.norm_eq_abs,
      abs_of_nonneg hfull0]
    calc
      (q:ℝ)*((s (n+1):ℝ)-(s n:ℝ)) ≤ (q:ℝ)*(s n:ℝ)^(ε/2) :=
        mul_le_mul_of_nonneg_left (hN n hNn) (Nat.cast_nonneg q)
      _ ≤ (s n:ℝ)^(ε/2)*(s n:ℝ)^(ε/2) :=
        mul_le_mul_of_nonneg_right (hM n hMn) hroot0
      _ = (s n:ℝ)^ε := by
        rw [← Real.rpow_add hpos]
        congr 1
        ring
  · intro h ε hε
    exact (h ε hε).isBigO


/-- A genuinely stronger partial result than big-O at exponent 1/3. -/
theorem gap_isLittleO_cuberoot :
    (fun n => (s (n+1) - s n : ℝ)) =o[atTop] (fun n => (s n : ℝ)^(1/3:ℝ)) := by
  apply Asymptotics.isLittleO_iff_nat_mul_le.mpr
  intro q
  obtain ⟨N, hN⟩ := eventual_gap_cube_times (q^3)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hbase0 : 0 ≤ (s n : ℝ) := Nat.cast_nonneg _
  have hroot : ((s n : ℝ)^(1/3:ℝ))^3 = (s n : ℝ) := by
    have hh := Real.rpow_inv_natCast_pow (n := 3) hbase0 (by norm_num)
    simpa only [Nat.cast_ofNat, one_div] using hh
  have hpow : (q:ℝ)^3 * (((s (n+1) - s n : ℕ):ℝ))^3 ≤ (s n:ℝ) := by
    exact_mod_cast hN n hn
  have hleft : 0 ≤ (q:ℝ) * (((s (n+1) - s n : ℕ):ℝ)) := by positivity
  have hright : 0 ≤ (s n : ℝ)^(1/3:ℝ) := Real.rpow_nonneg hbase0 _
  have hb : (q:ℝ) * (((s (n+1) - s n : ℕ):ℝ)) ≤ (s n : ℝ)^(1/3:ℝ) := by
    apply (pow_le_pow_iff_left₀ hleft hright (by norm_num : (3:ℕ) ≠ 0)).mp
    rw [mul_pow, hroot]
    exact hpow
  rw [Real.norm_eq_abs, abs_of_nonneg (gap_real_nonneg n), Real.norm_eq_abs,
    abs_of_nonneg hright]
  simpa only [gap_cast] using hb

/-- Absorb every big-O constant by halving its exponent. -/
theorem target_implies_natural_power (htarget : TargetProp) : NaturalPowerCriterion := by
  intro k
  let m : ℕ := k+1
  let α : ℝ := 1 / (2 * (m : ℝ))
  have hmpos : 0 < (m : ℝ) := by dsimp [m]; positivity
  have hmne : (m : ℝ) ≠ 0 := ne_of_gt hmpos
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨C, hC, hbound⟩ := Asymptotics.isBigO_iff'.mp (htarget α hα)
  have hxtend : Tendsto (fun n : ℕ => (s n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp strictMono_s.tendsto_atTop
  have hrootTend : Tendsto (fun n : ℕ => (s n : ℝ) ^ (1/2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp hxtend
  have halpha : α * (m : ℝ) = (1/2 : ℝ) := by
    dsimp [α]
    field_simp
  apply Filter.eventually_atTop.mp
  filter_upwards [hbound, hrootTend.eventually_ge_atTop (C^m)] with n hn hsize
  have hbase : 0 < (s n : ℝ) := by exact_mod_cast positive_s n
  have hbase0 : 0 ≤ (s n : ℝ) := hbase.le
  have hgap : ((s (n+1) - s n : ℕ) : ℝ) ≤ C * (s n : ℝ) ^ α := by
    simpa only [gap_cast, Real.norm_eq_abs, abs_of_nonneg (gap_real_nonneg n),
      abs_of_nonneg (Real.rpow_nonneg hbase0 α)] using hn
  have hpower : ((s n : ℝ)^α)^m = (s n : ℝ)^(1/2 : ℝ) := by
    calc
      ((s n : ℝ)^α)^m = ((s n : ℝ)^α)^(m:ℝ) := by rw [Real.rpow_natCast]
      _ = (s n : ℝ)^(α*(m:ℝ)) := (Real.rpow_mul hbase0 α (m:ℝ)).symm
      _ = (s n : ℝ)^(1/2 : ℝ) := by rw [halpha]
  have hrootpos : 0 ≤ (s n : ℝ)^(1/2 : ℝ) := Real.rpow_nonneg hbase0 _
  have hsquare : (s n : ℝ)^(1/2 : ℝ) * (s n : ℝ)^(1/2 : ℝ) = s n := by
    rw [← Real.rpow_add hbase]
    norm_num
  have hpow : (((s (n+1) - s n : ℕ) : ℝ))^m ≤ (s n : ℝ) := by
    calc
      _ ≤ (C * (s n : ℝ)^α)^m := pow_le_pow_left₀ (Nat.cast_nonneg _) hgap m
      _ = C^m * (s n : ℝ)^(1/2 : ℝ) := by rw [mul_pow, hpower]
      _ ≤ (s n : ℝ)^(1/2 : ℝ) * (s n : ℝ)^(1/2 : ℝ) :=
        mul_le_mul_of_nonneg_right hsize hrootpos
      _ = s n := hsquare
  exact_mod_cast hpow

/-- Natural-power bounds imply every positive real exponent, with big-O
constant 1 after shrinking the exponent. -/
theorem natural_power_implies_target (hpow : NaturalPowerCriterion) : TargetProp := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hpow k
  apply Asymptotics.isBigO_iff'.mpr
  refine ⟨1, by norm_num, Filter.eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n hn
  have hk0 : k+1 ≠ 0 := by omega
  have hbase0 : 0 ≤ (s n : ℝ) := Nat.cast_nonneg _
  have hbase1 : (1 : ℝ) ≤ s n := by exact_mod_cast positive_s n
  have hr : ((s n : ℝ) ^ (1 / ((k:ℝ)+1)))^(k+1) = s n := by
    have hh := Real.rpow_inv_natCast_pow (x := (s n : ℝ)) (n := k+1) hbase0 hk0
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using hh
  have hncast : (((s (n+1) - s n : ℕ) : ℝ))^(k+1) ≤ (s n : ℝ) := by
    exact_mod_cast hN n hn
  have hright : 0 ≤ (s n : ℝ) ^ (1 / ((k:ℝ)+1)) := Real.rpow_nonneg hbase0 _
  have hleft : 0 ≤ ((s (n+1) - s n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsmall : ((s (n+1) - s n : ℕ) : ℝ) ≤ (s n : ℝ) ^ (1 / ((k:ℝ)+1)) := by
    apply (pow_le_pow_iff_left₀ hleft hright hk0).mp
    simpa only [hr] using hncast
  rw [Real.norm_eq_abs, abs_of_nonneg (gap_real_nonneg n), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hbase0 ε), one_mul]
  calc
    (s (n+1) : ℝ) - (s n : ℝ) = ((s (n+1) - s n : ℕ) : ℝ) := (gap_cast n).symm
    _ ≤ (s n : ℝ) ^ (1 / ((k:ℝ)+1)) := hsmall
    _ ≤ (s n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hbase1 hk.le

/-- Exact reduction of the proposition as elaborated in `Spec.lean`. -/
theorem spec_iff_natural_power :
    TargetProp ↔ NaturalPowerCriterion := by
  exact ⟨target_implies_natural_power, natural_power_implies_target⟩

/-- The polynomial-height interval formulation contains only natural numbers,
order, multiplication, and the ordinary squarefree predicate. -/
def PolynomialIntervals : Prop :=
  ∀ k : ℕ, ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ, X ≤ H^k →
    ∃ y : ℕ, X < y ∧ y ≤ X+H ∧ Squarefree y

lemma first_squarefree : s 0 = 1 := by
  have h := Nat.nth_count (p := Squarefree) (n := 1) squarefree_one
  simpa [s, Nat.count] using h

/-- If `X ≥ 1`, the consecutive squarefree numbers surrounding `X`. -/
lemma around (X : ℕ) (hX : 1 ≤ X) :
    ∃ n : ℕ, s n ≤ X ∧ X < s (n+1) := by
  let j := Nat.count Squarefree (X+1)
  have hcount0 : Nat.count Squarefree (s 0 + 1) = 1 := by
    simpa [s] using Nat.count_nth_succ_of_infinite Nat.squarefree_infinite 0
  have hjpos : 1 ≤ j := by
    have hx : s 0 + 1 ≤ X + 1 := by rw [first_squarefree]; omega
    have hh := Nat.count_monotone Squarefree hx
    simpa only [hcount0] using hh
  let n := j - 1
  have hj : n+1 = j := by dsimp [n]; omega
  have hprev : s n ≤ X := by
    have hh := Nat.nth_lt_of_lt_count (p := Squarefree) (n := X+1) (k := n) (by
      change n < j
      omega)
    change s n < X+1 at hh
    omega
  have hnext : X < s (n+1) := by
    have hh := Nat.le_nth_count Nat.squarefree_infinite (X+1)
    change X+1 ≤ s j at hh
    rw [← hj] at hh
    omega
  exact ⟨n, hprev, hnext⟩

/-- Prime squares used as pairwise-coprime CRT moduli. -/
noncomputable def crtPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i
noncomputable def crtSquare (i : ℕ) : ℕ := (crtPrime i)^2
noncomputable def crtResidue (i : ℕ) : ℕ := crtSquare i * (i+1) - (i+1)

lemma crtPrime_is_prime (i : ℕ) : (crtPrime i).Prime := Nat.prime_nth_prime i
lemma crtSquare_pos (i : ℕ) : 0 < crtSquare i := pow_pos (crtPrime_is_prime i).pos 2

lemma crtSquare_coprime (i j : ℕ) (hij : i ≠ j) :
    Nat.Coprime (crtSquare i) (crtSquare j) := by
  apply Nat.coprime_pow_primes 2 2 (crtPrime_is_prime i) (crtPrime_is_prime j)
  intro heq
  apply hij
  exact Nat.nth_injective Nat.infinite_setOfPred_prime heq

lemma crtResidue_add (i : ℕ) : crtResidue i + (i+1) = crtSquare i * (i+1) := by
  apply Nat.sub_add_cancel
  have h := Nat.mul_le_mul_right (i+1) (crtSquare_pos i)
  simpa using h

/-- Arbitrarily far out there are blocks of any prescribed finite length
containing no squarefree numbers. -/
theorem arbitrarily_far_non_squarefree_block (K L : ℕ) :
    ∃ m : ℕ, L ≤ m ∧ ∀ i : ℕ, i < K → ¬Squarefree (m+(i+1)) := by
  classical
  let T := Finset.range K
  have hne : ∀ i ∈ T, crtSquare i ≠ 0 := by
    intro i hi
    exact (crtSquare_pos i).ne'
  have hpair : Set.Pairwise (↑T : Set ℕ) (Nat.Coprime on crtSquare) := by
    intro i hi j hj hij
    exact crtSquare_coprime i j hij
  let z := Nat.chineseRemainderOfFinset crtResidue crtSquare T hne hpair
  let Q : ℕ := ∏ i ∈ T, crtSquare i
  have hQpos : 0 < Q := Finset.prod_pos (fun i hi => crtSquare_pos i)
  let m := (z : ℕ) + Q*(L+1)
  refine ⟨m, ?_, ?_⟩
  · dsimp [m]
    nlinarith
  · intro i hi hsq
    have hiT : i ∈ T := Finset.mem_range.mpr hi
    have hQi : crtSquare i ∣ Q := Finset.dvd_prod_of_mem crtSquare hiT
    have hmul : crtSquare i ∣ Q*(L+1) := dvd_mul_of_dvd_left hQi _
    have hmz : m ≡ (z:ℕ) [MOD crtSquare i] := by
      have hh := (Nat.ModEq.refl (n := crtSquare i) (z:ℕ)).add
        (Nat.modEq_zero_iff_dvd.mpr hmul)
      simpa [m] using hh
    have hma : m ≡ crtResidue i [MOD crtSquare i] := hmz.trans (z.property i hiT)
    have hadiv : crtSquare i ∣ crtResidue i + (i+1) := by
      rw [crtResidue_add]
      exact dvd_mul_right _ _
    have hdiv : crtSquare i ∣ m+(i+1) := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact (hma.add_right (i+1)).trans (Nat.modEq_zero_iff_dvd.mpr hadiv)
    apply (Nat.squarefree_iff_prime_squarefree.mp hsq) (crtPrime i) (crtPrime_is_prime i)
    simpa [crtSquare, pow_two] using hdiv

/-- Squarefree gaps are unbounded, even arbitrarily far out in the sequence. -/
theorem gaps_unbounded (K N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ K < s (n+1) - s n := by
  obtain ⟨m, hm, hblock⟩ := arbitrarily_far_non_squarefree_block K (max (s N) 1)
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  have hmN : s N ≤ m := (le_max_left _ _).trans hm
  obtain ⟨n, hprev, hnext⟩ := around m hm1
  have hn : N ≤ n := by
    by_contra h
    have hs : s (n+1) ≤ s N := strictMono_s.monotone (by omega)
    omega
  have hnext' : m+K < s (n+1) := by
    by_contra h
    have hle : s (n+1) ≤ m+K := by omega
    let i := s (n+1) - (m+1)
    have hi : i < K := by dsimp [i]; omega
    have heq : m+(i+1) = s (n+1) := by dsimp [i]; omega
    apply hblock i hi
    simpa only [heq] using squarefree_s (n+1)
  exact ⟨n, hn, by omega⟩

/-- The analogous bound at ε=0 is false. This does not refute the target,
which correctly quantifies only strictly positive exponents. -/
theorem not_bigO_exponent_zero :
    ¬ ((fun n => (s (n+1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ)^(0:ℝ))) := by
  intro h
  obtain ⟨C, hC, N, hN⟩ := (bigO_unwrapped 0).mp h
  obtain ⟨K, hK⟩ := exists_nat_gt C
  obtain ⟨n, hn, hgap⟩ := gaps_unbounded K N
  have hgapR : (K:ℝ) < ((s (n+1) - s n : ℕ):ℝ) := by exact_mod_cast hgap
  rw [gap_cast] at hgapR
  have hbound := hN n hn
  simp only [Real.rpow_zero, mul_one] at hbound
  linarith

/-- The gap bound implies that no long squarefree-free interval has polynomial height. -/
theorem natural_power_implies_polynomial_intervals (hp : NaturalPowerCriterion) :
    PolynomialIntervals := by
  intro k
  obtain ⟨N, hN⟩ := hp k
  refine ⟨max 2 (s N + 1), ?_⟩
  intro H hH X hX
  have hHtwo : 2 ≤ H := (le_max_left _ _).trans hH
  have hHlarge : s N + 1 ≤ H := (le_max_right _ _).trans hH
  by_cases hXzero : X = 0
  · subst X
    exact ⟨1, by omega, by omega, squarefree_one⟩
  · obtain ⟨n, hprev, hnext⟩ := around X (by omega)
    by_contra hno
    push Not at hno
    have hnext_large : X+H < s (n+1) := by
      by_contra h
      have hle : s (n+1) ≤ X+H := by omega
      exact hno (s (n+1)) hnext hle (squarefree_s (n+1))
    have hn : N ≤ n := by
      by_contra hn'
      have hsle : s (n+1) ≤ s N := strictMono_s.monotone (by omega)
      omega
    have hgap : H ≤ s (n+1) - s n := by omega
    have hcomp : H^(k+1) ≤ (s (n+1) - s n)^(k+1) :=
      Nat.pow_le_pow_left hgap _
    have hpowpos : 0 < H^k := pow_pos (by omega) _
    have hpowlt : H^k < H^(k+1) := by
      rw [pow_succ]
      nlinarith
    have hf := hN n hn
    omega

/-- Excluding all polynomial-height gaps gives the natural-power criterion. -/
theorem polynomial_intervals_implies_natural_power (hi : PolynomialIntervals) :
    NaturalPowerCriterion := by
  intro k
  let m := k+1
  obtain ⟨H₀, hH₀⟩ := hi (2*m)
  let B := max H₀ 2 + 1
  let N := B^m
  refine ⟨N, fun n hn => ?_⟩
  have hslarge : B^m ≤ s n := hn.trans (strictMono_s.id_le n)
  let g := s (n+1) - s n
  have hstep : s n < s (n+1) := strictMono_s (Nat.lt_succ_self n)
  have hgpos : 0 < g := by dsimp [g]; omega
  change g^m ≤ s n
  by_cases hsmall : g ≤ B
  · exact (Nat.pow_le_pow_left hsmall m).trans hslarge
  · let H := g - 1
    have hH₀le : H₀ ≤ H := by dsimp [H, B]; omega
    have hHtwo : 2 ≤ H := by dsimp [H, B]; omega
    have hg : g = H+1 := by dsimp [H]; omega
    have hsquare : g ≤ H^2 := by rw [hg]; nlinarith
    have hcompare : g^m ≤ H^(2*m) := by
      calc
        _ ≤ (H^2)^m := Nat.pow_le_pow_left hsquare m
        _ = H^(2*m) := (pow_mul H 2 m).symm
    have hXlarge : H^(2*m) < s n := by
      by_contra h
      have hle : s n ≤ H^(2*m) := by omega
      obtain ⟨y, hylo, hyhi, hySq⟩ := hH₀ H hH₀le (s n) hle
      have hyNext : y < s (n+1) := by dsimp [H, g] at hyhi; omega
      exact no_squarefree_between n y hylo hyNext hySq
    exact hcompare.trans hXlarge.le

/-- Exact polynomial-height exclusion equivalent to the original statement. -/
theorem spec_iff_polynomial_intervals :
    TargetProp ↔ PolynomialIntervals := by
  rw [spec_iff_natural_power]
  exact ⟨natural_power_implies_polynomial_intervals, polynomial_intervals_implies_natural_power⟩

/-- The polynomial-height interval property is unconditionally known for
all exponents k ≤ 3. -/
theorem polynomial_intervals_le_three (k : ℕ) (hk : k ≤ 3) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ, X ≤ H^k →
      ∃ y : ℕ, X < y ∧ y ≤ X+H ∧ Squarefree y := by
  obtain ⟨H₀, hH₀⟩ := squarefree_free_interval_supercubic 2
  refine ⟨max H₀ 1, ?_⟩
  intro H hH X hX
  have hH₀le : H₀ ≤ H := (le_max_left _ _).trans hH
  have hHpos : 0 < H := (le_max_right _ _).trans hH
  by_contra hno
  push Not at hno
  have hbound := hH₀ H hH₀le X hno
  have hHpow : H^k ≤ H^3 := Nat.pow_le_pow_right hHpos hk
  have hpowpos : 0 < H^3 := pow_pos hHpos 3
  omega

/-- By the preceding unconditional bound, only polynomial heights of degree
at least four remain to be established. -/
def PolynomialIntervalsFromFour : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ, X ≤ H^k →
    ∃ y : ℕ, X < y ∧ y ≤ X+H ∧ Squarefree y

theorem spec_iff_polynomial_intervals_from_four :
    TargetProp ↔ PolynomialIntervalsFromFour := by
  rw [spec_iff_polynomial_intervals]
  constructor
  · intro h k hk
    exact h k
  · intro h k
    by_cases hk : 4 ≤ k
    · exact h k hk
    · exact polynomial_intervals_le_three k (by omega)

/-- Exact elementary form of what a disproof would require: a fixed
polynomial height and arbitrarily long squarefree-free intervals below it. -/
theorem disproof_iff_empty_polynomial_intervals :
    ¬ TargetProp ↔
      ∃ k : ℕ, 4 ≤ k ∧ ∀ H₀ : ℕ, ∃ H : ℕ, H₀ ≤ H ∧
        ∃ X : ℕ, X ≤ H^k ∧ ∀ y : ℕ, X < y → y ≤ X+H → ¬Squarefree y := by
  rw [spec_iff_polynomial_intervals_from_four]
  unfold PolynomialIntervalsFromFour
  push Not
  rfl


end Independent208Cubic
