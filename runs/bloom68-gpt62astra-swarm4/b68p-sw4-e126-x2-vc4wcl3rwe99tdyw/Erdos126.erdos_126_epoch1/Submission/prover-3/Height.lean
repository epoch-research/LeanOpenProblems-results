import FormalConjecturesUtil

/-!
# Heights of pairs of positive integers with smooth pair sums

The reduced sum of a pair is a projective multiplicative height for the ratio.
An elementary determinant argument gives a uniform dispersion bound for these
heights when the primes in the distinct pair sums belong to a fixed finite set.
-/

namespace E126

open Finset

/-- Height of a positive rational given by the sum of the reduced parts. -/
def red (a b : ℕ) : ℕ := (a+b)/(a.gcd b)

private def num (a b : ℕ) : ℕ := a/(a.gcd b)

lemma red_comm (a b : ℕ) : red a b = red b a := by
  unfold red
  rw [Nat.add_comm, Nat.gcd_comm]

private lemma red_eq (a b : ℕ) : red a b = num a b + num b a := by
  simp only [red, num, Nat.add_div_of_dvd_left (a.gcd_dvd_right b), Nat.gcd_comm b a]

private lemma num_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : 0 < num a b :=
  Nat.div_gcd_pos_of_pos_left b ha

lemma red_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : 0 < red a b := by
  rw [red_eq]
  exact Nat.add_pos_left (num_pos ha b) _

lemma red_ge_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 2 ≤ red a b := by
  rw [red_eq]
  have := num_pos ha b
  have := num_pos hb a
  omega

private lemma num_mul (a b : ℕ) : num a b * a.gcd b = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left a b)

private lemma num_cross (a b : ℕ) : a * num b a = b * num a b := by
  calc
    a * num b a = (num a b * a.gcd b) * num b a := by rw [num_mul]
    _ = (num b a * b.gcd a) * num a b := by rw [Nat.gcd_comm]; ring
    _ = _ := by rw [num_mul]

private lemma num_coprime {a : ℕ} (ha : 0 < a) (b : ℕ) : Nat.Coprime (num a b) (num b a) := by
  unfold num
  rw [Nat.gcd_comm b a]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b ha)

lemma red_ge_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : 3 ≤ red a b := by
  rw [red_eq]
  have hn : num a b ≠ num b a := by
    intro h
    have h1 := num_mul a b
    rw [h, Nat.gcd_comm, num_mul] at h1
    exact hab h1.symm
  have := num_pos ha b
  have := num_pos hb a
  omega

lemma red_dvd_add (a b : ℕ) : red a b ∣ a + b :=
  Nat.div_dvd_of_dvd (dvd_add (a.gcd_dvd_left b) (a.gcd_dvd_right b))

private lemma red_dvd_of_ratio {a b u v : ℕ} (ha : 0 < a) (h : a * v = b * u) : red a b ∣ u+v := by
  have h' : num a b * v = num b a * u := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left b ha)
    calc
      num a b * v * a.gcd b = a * v := by rw [mul_right_comm, num_mul]
      _ = b * u := h
      _ = num b a * u * a.gcd b := by rw [mul_right_comm, Nat.gcd_comm a b, num_mul]
  have hd : num a b ∣ u := (num_coprime ha b).dvd_of_dvd_mul_left ⟨v, h'.symm⟩
  obtain ⟨w, hw⟩ := hd
  have hv : v = num b a * w := by
    apply Nat.eq_of_mul_eq_mul_left (num_pos ha b)
    simpa [hw, mul_left_comm, mul_assoc] using h'
  rw [red_eq, hw, hv]
  exact ⟨w, by ring⟩

private lemma red_dvd_composed {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    red a c ∣ num a b * num b c + num b a * num c b := by
  apply red_dvd_of_ratio ha
  calc
    a * (num b a * num c b) = b * num a b * num c b := by rw [← mul_assoc, num_cross a b]
    _ = (b * num c b) * num a b := by ring
    _ = c * (num a b * num b c) := by rw [num_cross b c]; ring

lemma red_tri {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c) :
    red a c ≤ red a b * red b c := by
  have hh := Nat.le_of_dvd (Nat.add_pos_left (Nat.mul_pos (num_pos ha b) (num_pos hb c)) _)
    (red_dvd_composed ha b c)
  rw [red_eq a b, red_eq b c]
  nlinarith only [hh, Nat.zero_le (num b a * num b c), Nat.zero_le (num a b * num c b)]

/-- Common divisors of two reduced sums are bounded in terms of the pair of anchors alone. -/
private lemma common_dvd_le {x b c q : ℕ} (hx : 0 < x) (_hb : 0 < b) (_hc : 0 < c) (hne : b ≠ c)
    (hqb : q ∣ red x b) (hqc : q ∣ red x c) : q ≤ red b c := by
  let u := num x b
  let v := num b x
  let d := num c b
  let e := num b c
  have huv : Nat.Coprime u v := num_coprime hx b
  have hqsum : q ∣ u+v := by simpa only [red_eq] using hqb
  have hqv : q.Coprime v := Nat.Coprime.coprime_dvd_left hqsum (by simpa using huv : (u+v).Coprime v)
  have hq1 : q ∣ u*e + v*d := dvd_trans hqc (red_dvd_composed hx b c)
  have hq2 : q ∣ u*e + v*e := by simpa [add_mul] using dvd_mul_of_dvd_left hqsum e
  have hdiff : e ≠ d := by
    intro hh
    have h1 := num_mul b c
    change e * b.gcd c = b at h1
    rw [hh, Nat.gcd_comm] at h1
    exact hne (h1.symm.trans (num_mul c b))
  rw [red_eq]
  change q ≤ e+d
  rcases lt_or_gt_of_ne hdiff with h|h
  · have hs := Nat.dvd_sub hq1 hq2
    rw [Nat.add_sub_add_left, ← Nat.mul_sub] at hs
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (hqv.dvd_of_dvd_mul_left hs)
    omega
  · have hs := Nat.dvd_sub hq2 hq1
    rw [Nat.add_sub_add_left, ← Nat.mul_sub] at hs
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (hqv.dvd_of_dvd_mul_left hs)
    omega


private lemma small_factors_some {S B : Finset ℕ} {x o U : ℕ} (hx : 0 < x) (ho : 0 < o)
    (hb : ∀ b ∈ B, 0 < b) (hcard : S.card < B.card) (hu : ∀ b ∈ B, red o b ≤ U) :
    ∃ b ∈ B, ∀ p ∈ S, p ^ (red x b).factorization p ≤ U^2 := by
  classical
  let bad (p : ℕ) := B.filter fun b => U^2 < p ^ (red x b).factorization p
  have hbad (p : ℕ) : (bad p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro b hb' c hc'
    obtain ⟨hbB, hpb⟩ := Finset.mem_filter.mp hb'
    obtain ⟨hcB, hpc⟩ := Finset.mem_filter.mp hc'
    by_contra hne
    have hbc : red b c ≤ U^2 := by
      rw [pow_two]
      exact (red_tri (hb b hbB) ho (hb c hcB)).trans <|
        Nat.mul_le_mul (red_comm b o ▸ hu b hbB) (hu c hcB)
    rcases le_total ((red x b).factorization p) ((red x c).factorization p) with h|h
    · have := common_dvd_le hx (hb b hbB) (hb c hcB) hne ((red x b).ordProj_dvd p)
        (dvd_trans (pow_dvd_pow p h) ((red x c).ordProj_dvd p))
      exact (not_lt_of_ge (this.trans hbc)) hpb
    · have := common_dvd_le hx (hb b hbB) (hb c hcB) hne
        (dvd_trans (pow_dvd_pow p h) ((red x b).ordProj_dvd p)) ((red x c).ordProj_dvd p)
      exact (not_lt_of_ge (this.trans hbc)) hpc
  have hcardbad : (S.biUnion bad).card ≤ S.card := calc
    _ ≤ ∑ p ∈ S, (bad p).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ S, 1 := Finset.sum_le_sum fun p _ => hbad p
    _ = _ := by simp
  obtain ⟨b, hbB, hb'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcardbad.trans_lt hcard)
  refine ⟨b, hbB, fun p hp => le_of_not_gt fun h => hb' ?_⟩
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hbB,h⟩⟩

private lemma red_as_prod {a b : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hc : (a+b).primeFactors ⊆ S) : red a b = ∏ p ∈ S, p ^ (red a b).factorization p := by
  have hs : (red a b).factorization.support ⊆ S :=
    (Nat.primeFactors_mono (red_dvd_add a b) (by omega)).trans hc
  exact (Nat.prod_factorization_pow_eq_self (red_pos ha b).ne').symm.trans <|
    (red a b).factorization.prod_of_support_subset hs (fun p k => p ^ k) (by simp)

/-- A large cluster of projectively small radius bounds the height of every point. -/
private lemma cluster_bound {A S B : Finset ℕ} {o x U : ℕ}
    (hpos : ∀ a ∈ A, 0 < a)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S)
    (ho : o ∈ A) (hx : x ∈ A) (hB : B ⊆ A) (hcard : S.card + 1 < B.card)
    (hu : ∀ b ∈ B, red o b ≤ U) : red x o ≤ U^(2*S.card+1) := by
  classical
  have hc' : S.card < (B.erase x).card := by
    by_cases hxB : x ∈ B
    · rw [Finset.card_erase_of_mem hxB]; omega
    · simpa [Finset.erase_eq_of_notMem hxB] using (by omega : S.card < B.card)
  obtain ⟨b, hb, hfac⟩ := small_factors_some (hpos x hx) (hpos o ho)
    (fun z hz => hpos z (hB (Finset.mem_of_mem_erase hz))) hc'
    (fun z hz => hu z (Finset.mem_of_mem_erase hz))
  obtain ⟨hbx, hbB⟩ := Finset.mem_erase.mp hb
  have hxb : red x b ≤ (U^2)^S.card := by
    calc
      _ = ∏ p ∈ S, p ^ (red x b).factorization p := red_as_prod (hpos x hx) (hc x hx b (hB hbB) hbx.symm)
      _ ≤ ∏ _ ∈ S, U^2 := Finset.prod_le_prod' hfac
      _ = _ := Finset.prod_const _
  calc
    red x o ≤ red x b * red b o := red_tri (hpos x hx) (hpos b (hB hbB)) (hpos o ho)
    _ ≤ (U ^ 2) ^ S.card * U := Nat.mul_le_mul hxb (red_comm b o ▸ hu b hbB)
    _ = U^(2*S.card+1) := by rw [← pow_mul, pow_succ]

private lemma row_near_bound {A S : Finset ℕ} {x0 y0 o : ℕ}
    (hpos : ∀ a ∈ A, 0 < a)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S)
    (hx0 : x0 ∈ A) (hy0 : y0 ∈ A) (ho : o ∈ A) :
    (A.filter fun b => Real.log (red o b) < Real.log (red x0 y0)/(4*S.card+2)).card ≤ S.card+1 := by
  classical
  apply (Finset.card_filter_le_iff ..).mpr
  intro B hB hcard
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image B (red o)
    (Finset.card_pos.mp (by omega))
  refine ⟨b, hb, not_lt.mpr ?_⟩
  have h1 := cluster_bound hpos hc ho hx0 hB hcard hmax
  have h2 := cluster_bound hpos hc ho hy0 hB hcard hmax
  have ht : red x0 y0 ≤ (red o b)^(4*S.card+2) := calc
    red x0 y0 ≤ red x0 o * red o y0 := red_tri (hpos x0 hx0) (hpos o ho) (hpos y0 hy0)
    _ ≤ _ := Nat.mul_le_mul h1 (red_comm o y0 ▸ h2)
    _ = _ := by rw [← pow_add]; congr 1; omega
  have hl := Real.log_le_log (x:=((red x0 y0):ℝ)) (by exact_mod_cast red_pos (hpos x0 hx0) y0)
    (by exact_mod_cast ht : ((red x0 y0):ℝ) ≤ ((red o b):ℝ)^(4*S.card+2))
  rw [Real.log_pow] at hl
  push_cast at hl
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- Uniform spread of the logarithmic heights of distinct pairs.
The maximum height is attained at `x0, y0` when applying this lemma. -/
theorem height_spread_sq {A S : Finset ℕ} {x0 y0 : ℕ}
    (hpos : ∀ a ∈ A, 0 < a)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S)
    (hsize : 2*(S.card+2) ≤ A.card) (hx0 : x0 ∈ A) (hy0 : y0 ∈ A) :
    (A.card:ℝ)^2 * (Real.log (red x0 y0)/(8*((S.card:ℝ)+1)))^2 ≤
    ∑ x ∈ A, ∑ y ∈ A, if x=y then 0 else (Real.log (red x y))^2 := by
  classical
  let R := Real.log (red x0 y0)/(4*S.card+2)
  have hR : 0 ≤ R := div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hrow (x : ℕ) (hx : x ∈ A) : (A.card:ℝ)/2*R^2 ≤
      ∑ y ∈ A, if x=y then 0 else (Real.log (red x y))^2 := by
    let B := (A.erase x).filter fun y => R ≤ Real.log (red x y)
    have hsmall := row_near_bound hpos hc hx0 hy0 hx
    have hsub : ((A.erase x).filter fun y => ¬R ≤ Real.log (red x y)) ⊆
        A.filter (fun y => Real.log (red x y) < R) := by
      intro y hy
      obtain ⟨hya, hyr⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hya, lt_of_not_ge hyr⟩
    have hdecomp := Finset.card_filter_add_card_filter_not (s := A.erase x) (fun y => R ≤ Real.log (red x y))
    rw [Finset.card_erase_of_mem hx] at hdecomp
    have hcc := (Finset.card_le_card hsub).trans hsmall
    have hB : A.card ≤ 2*B.card := by dsimp [B]; omega
    calc
      (A.card:ℝ)/2*R^2 ≤ (B.card:ℝ)*R^2 := by gcongr; exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (Nat.mul_comm .. ▸ hB : A.card ≤ B.card * 2))
      _ = ∑ _ ∈ B, R^2 := by simp
      _ ≤ ∑ y ∈ B, if x=y then 0 else (Real.log (red x y))^2 := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨hya,hyr⟩ := Finset.mem_filter.mp hy
        rw [if_neg (Finset.ne_of_mem_erase hya).symm]
        exact sq_le_sq' (by linarith) hyr
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun _ hy => Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1)
        (fun i _ _ => by positivity)
  have hsum := Finset.sum_le_sum (s:=A) hrow
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  apply le_trans _ hsum
  have hscale : Real.log (red x0 y0)/(8*((S.card:ℝ)+1)) ≤ R/2 := by
    dsimp [R]
    rw [div_div]
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (by positivity) (by linarith)
  have hsq : (Real.log (red x0 y0)/(8*((S.card:ℝ)+1)))^2 ≤ (R/2)^2 :=
    sq_le_sq' ((neg_nonpos.mpr (div_nonneg hR (by norm_num))).trans
      (div_nonneg (Real.log_natCast_nonneg _) (by positivity))) hscale
  calc
    (A.card:ℝ)^2 * _ ≤ (A.card:ℝ)^2 * (R/2)^2 := by gcongr
    _ ≤ _ := by nlinarith only [sq_nonneg ((A.card:ℝ)*R)]

end E126
