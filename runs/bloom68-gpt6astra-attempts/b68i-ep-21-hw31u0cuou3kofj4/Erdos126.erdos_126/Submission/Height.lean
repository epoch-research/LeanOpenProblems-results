import Submission.Basic

/-!
# Relative height of a primitive positive sum-supported set

The arithmetic argument uses maximal prime valuations, independently of the energy
and logarithmic estimates. For each prime, discard one affine form with maximal
valuation. A remaining form has all of its primary parts bounded by the spread of
the normalized coefficients. Primitivity supplies a separate outside witness for
each prime divisor of the subset gcd.
-/

namespace Erdos126
namespace Height

/-- Reconstruct a positive supported integer using all the primes in `S`.
Primes in `S` not dividing the integer contribute the factor `1`. -/
lemma eq_prod_factorization {S : Finset ℕ} {n : ℕ} (hn : 0 < n)
    (hs : Supported S n) : n = ∏ p ∈ S, p ^ n.factorization p := by
  nth_rw 1 [Nat.prod_primeFactors_pow_factorization hn.ne']
  apply Finset.prod_subset ((supported_iff_primeFactors_subset hn.ne').mp hs)
  intro p _ hp
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp only [hz, pow_zero]

/-- Bound a supported integer by bounding each of its primary parts. -/
lemma supported_le_pow {S : Finset ℕ} {n D : ℕ} (hn : 0 < n)
    (hs : Supported S n) (hparts : ∀ p ∈ S, p ^ n.factorization p ≤ D) :
    n ≤ D ^ S.card := by
  calc
    n = ∏ p ∈ S, p ^ n.factorization p := eq_prod_factorization hn hs
    _ ≤ ∏ _p ∈ S, D := Finset.prod_le_prod' hparts
    _ = D ^ S.card := Finset.prod_const D

/-- A common divisor of two coprime affine forms divides the difference of
their coefficients, and so is bounded by that nonzero difference. -/
lemma affine_common_divisor_le {U V b c q D : ℕ}
    (hcop : U.Coprime V) (hbc : b ≠ c)
    (hbcD : b - c ≤ D) (hcbD : c - b ≤ D)
    (hqb : q ∣ U + V * b) (hqc : q ∣ U + V * c) : q ≤ D := by
  have hqV : q.Coprime V :=
    Nat.Coprime.of_dvd_left hqb ((Nat.coprime_add_mul_left_left U V b).mpr hcop)
  rcases lt_or_gt_of_ne hbc with hbc | hcb
  · have hdvd : q ∣ V * (c - b) := by
      rw [Nat.mul_sub_left_distrib, ← Nat.add_sub_add_left U]
      exact Nat.dvd_sub hqc hqb
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hbc)
      (hqV.dvd_of_dvd_mul_left hdvd)).trans hcbD
  · have hdvd : q ∣ V * (b - c) := by
      rw [Nat.mul_sub_left_distrib, ← Nat.add_sub_add_left U]
      exact Nat.dvd_sub hqb hqc
    exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hcb)
      (hqV.dvd_of_dvd_mul_left hdvd)).trans hbcD

/-- The affine-form estimate. There are more indices than support primes. For
each prime remove one index maximizing its valuation. At a remaining index,
each primary part divides a nonzero difference of coefficients and is at most `D`.
No pairwise sums of indices, and no diagonal smoothness assumptions, are used. -/
lemma affine_bound {I S : Finset ℕ} {b : ℕ → ℕ} {U V D : ℕ}
    (hU : 0 < U) (hcop : U.Coprime V)
    (hbpos : ∀ i ∈ I, 0 < b i) (hbinj : Set.InjOn b I)
    (hspread : ∀ i ∈ I, ∀ j ∈ I, b i - b j ≤ D)
    (hS : ∀ p ∈ S, p.Prime)
    (hs : ∀ i ∈ I, Supported S (U + V * b i))
    (hcard : S.card < I.card) : V ≤ D ^ S.card := by
  classical
  have hI : I.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  have hmax : ∀ p : ℕ, ∃ j ∈ I, ∀ i ∈ I,
      (U + V * b i).factorization p ≤ (U + V * b j).factorization p := by
    intro p
    exact I.exists_max_image (fun i => (U + V * b i).factorization p) hI
  choose j hj hmax using hmax
  have hsmall : (S.image j).card < I.card := lt_of_le_of_lt Finset.card_image_le hcard
  obtain ⟨i, hi, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hparts : ∀ p ∈ S,
      p ^ (U + V * b i).factorization p ≤ D := by
    intro p hp
    have hij : i ≠ j p := by
      intro heq
      apply hnot
      rw [heq]
      exact Finset.mem_image_of_mem j hp
    have hbij : b i ≠ b (j p) := fun heq => hij (hbinj hi (hj p) heq)
    apply affine_common_divisor_le hcop hbij
      (hspread i hi (j p) (hj p)) (hspread (j p) (hj p) i hi)
      (Nat.ordProj_dvd (U + V * b i) p)
    exact ((hS p hp).pow_dvd_iff_le_factorization
      (Nat.add_pos_left hU _).ne').mpr (hmax p i hi)
  calc
    V ≤ V * b i := by simpa using Nat.mul_le_mul_left V (hbpos i hi)
    _ ≤ U + V * b i := Nat.le_add_left _ _
    _ ≤ D ^ S.card := supported_le_pow (Nat.add_pos_left hU _) (hs i hi) hparts

/-- Division by a common divisor is injective on the set being divided. -/
lemma div_injOn {B : Finset ℕ} {g : ℕ} (hdiv : ∀ a ∈ B, g ∣ a) :
    Set.InjOn (fun a => a / g) B := by
  intro a ha b hb heq
  calc
    a = g * (a / g) := (Nat.mul_div_cancel' (hdiv a ha)).symm
    _ = g * (b / g) := congrArg (g * ·) heq
    _ = b := Nat.mul_div_cancel' (hdiv b hb)

/-- The subset gcd is supported, provided the subset really contains two
DISTINCT elements. This does not assert support of any individual element. -/
lemma gcd_supported {B S : Finset ℕ} (hs : SumSupported B S)
    (hcard : 1 < B.card) : Supported S (B.gcd id) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  exact (hs a ha b hb hab).of_dvd
    (Nat.dvd_add (Finset.gcd_dvd ha) (Finset.gcd_dvd hb))

/-- For an outside element `x`, divide by `gcd x g` to obtain coprime affine
forms. Their coefficient spread is at most `M - 1` because the coefficients
are positive and at most `M`. -/
lemma outside_gcd_quotient_bound {A B S : Finset ℕ} {g M x : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hBA : B ⊆ A)
    (hg : 0 < g) (hdiv : ∀ a ∈ B, g ∣ a)
    (hbound : ∀ a ∈ B, a / g ≤ M)
    (hcard : S.card < B.card) (hxA : x ∈ A) (hxB : x ∉ B) :
    g / Nat.gcd x g ≤ (M - 1) ^ S.card := by
  let d := Nat.gcd x g
  have hd : 0 < d := Nat.gcd_pos_of_pos_left g (hpos x hxA)
  have hdx : d ∣ x := Nat.gcd_dvd_left x g
  have hdg : d ∣ g := Nat.gcd_dvd_right x g
  have hU : 0 < x / d := Nat.div_pos (Nat.le_of_dvd (hpos x hxA) hdx) hd
  have hcop : (x / d).Coprime (g / d) := Nat.coprime_div_gcd_div_gcd hd
  have hbpos : ∀ a ∈ B, 0 < a / g := by
    intro a ha
    exact Nat.div_pos (Nat.le_of_dvd (hpos a (hBA ha)) (hdiv a ha)) hg
  have hspread : ∀ a ∈ B, ∀ b ∈ B, a / g - b / g ≤ M - 1 := by
    intro a ha b hb
    have := hbound a ha
    have := hbpos b hb
    omega
  apply affine_bound hU hcop hbpos (div_injOn hdiv) hspread hS _ hcard
  intro a ha
  have hxa : x ≠ a := fun heq => hxB (heq ▸ ha)
  have heq : d * (x / d + (g / d) * (a / g)) = x + a := by
    calc
      d * (x / d + (g / d) * (a / g)) =
          d * (x / d) + (d * (g / d)) * (a / g) := by ring
      _ = x + a := by rw [Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdg,
        Nat.mul_div_cancel' (hdiv a ha)]
  apply (hs x hxA a (hBA ha) hxa).of_dvd
  rw [← heq]
  exact dvd_mul_left _ _

/-- A primitive finite set contains a witness avoiding each specified prime. -/
lemma primitive_witness {A : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hprimitive : A.gcd id = 1) : ∃ x ∈ A, ¬p ∣ x := by
  by_contra! h
  have hdvd : p ∣ A.gcd id := Finset.dvd_gcd h
  rw [hprimitive] at hdvd
  exact hp.not_dvd_one hdvd

/-- If the outside witness avoids `p`, dividing `g` by its gcd with that
witness retains the ENTIRE `p`-primary part of `g`. -/
lemma primary_part_dvd_gcd_quotient {p g x : ℕ} (hpx : ¬p ∣ x) :
    p ^ g.factorization p ∣ g / Nat.gcd x g := by
  have hpd : ¬p ∣ Nat.gcd x g := fun h => hpx (h.trans (Nat.gcd_dvd_left x g))
  simpa only [Nat.factorization_div (Nat.gcd_dvd_right x g), Finsupp.tsub_apply,
    Nat.factorization_eq_zero_of_not_dvd hpd, Nat.sub_zero] using
    Nat.ordProj_dvd (g / Nat.gcd x g) p

/-- Primewise multiplication of the outside-witness bounds. The explicit
positive-cardinality hypothesis ensures there are two members of `B`, and
that the normalized maximum is at least `2`. -/
lemma gcd_le_pow {A B S : Finset ℕ} {H : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hprimitive : A.gcd id = 1)
    (hBA : B ⊆ A) (hHB : H ∈ B) (hH : ∀ a ∈ A, a ≤ H)
    (hcard : S.card < B.card) (hk : 0 < S.card) :
    B.gcd id ≤ (H / B.gcd id - 1) ^ (S.card ^ 2) := by
  let g := B.gcd id
  let M := H / g
  have hHpos : 0 < H := hpos H (hBA hHB)
  have hg : 0 < g := Nat.pos_of_ne_zero
    (Finset.gcd_ne_zero_iff.mpr ⟨H, hHB, hHpos.ne'⟩)
  have hdiv : ∀ a ∈ B, g ∣ a := fun a ha => Finset.gcd_dvd ha
  have hbound : ∀ a ∈ B, a / g ≤ M := by
    intro a ha
    exact Nat.div_le_div_right (hH a (hBA ha))
  have hbpos : ∀ a ∈ B, 0 < a / g := by
    intro a ha
    exact Nat.div_pos (Nat.le_of_dvd (hpos a (hBA ha)) (hdiv a ha)) hg
  have hBtwo : 1 < B.card := lt_of_le_of_lt hk hcard
  have hMtwo : 2 ≤ M := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hBtwo
    have haq := hbpos a ha
    have hbq := hbpos b hb
    have haM := hbound a ha
    have hbM := hbound b hb
    have hneq : a / g ≠ b / g := fun heq => hab (div_injOn hdiv ha hb heq)
    omega
  have hD : 0 < M - 1 := by omega
  have hgs : Supported S g := gcd_supported (hs.mono hBA) hBtwo
  have hparts : ∀ p ∈ S, p ^ g.factorization p ≤ (M - 1) ^ S.card := by
    intro p hpS
    by_cases hpg : p ∣ g
    · obtain ⟨x, hxA, hpx⟩ := primitive_witness (hS p hpS) hprimitive
      have hxB : x ∉ B := fun hx => hpx (hpg.trans (hdiv x hx))
      have hV := outside_gcd_quotient_bound hpos hS hs hBA hg hdiv hbound hcard hxA hxB
      have hVpos : 0 < g / Nat.gcd x g := Nat.div_pos
        (Nat.le_of_dvd hg (Nat.gcd_dvd_right x g))
        (Nat.gcd_pos_of_pos_left g (hpos x hxA))
      exact (Nat.le_of_dvd hVpos (primary_part_dvd_gcd_quotient hpx)).trans hV
    · rw [Nat.factorization_eq_zero_of_not_dvd hpg, pow_zero]
      exact Nat.one_le_pow S.card (M - 1) hD
  calc
    g ≤ ((M - 1) ^ S.card) ^ S.card := supported_le_pow hg hgs hparts
    _ = (M - 1) ^ (S.card ^ 2) := by rw [← pow_mul, pow_two]

/-- With empty prime support, a positive sum-supported set has at most one
member: a sum of two positive members cannot equal `1`. -/
lemma card_le_one_of_empty_support {A : Finset ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hs : SumSupported A ∅) : A.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hab
  have hsum : a + b = 1 := by
    simpa using eq_prod_factorization (Nat.add_pos_left (hpos a ha) b)
      (hs a ha b hb hab)
  have := hpos a ha
  have := hpos b hb
  omega

end Height

/-- The sharpened relative-height bound, for nonempty prime support.
The normalized coefficients lie in `[1, H / gcd B]`, so their spread is at
most `H / gcd B - 1`. -/
theorem relative_height_strong {A B S : Finset ℕ} {H : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hprimitive : A.gcd id = 1)
    (hBA : B ⊆ A) (hHB : H ∈ B) (hH : ∀ a ∈ A, a ≤ H)
    (hcard : S.card < B.card) (hk : 0 < S.card) :
    H ≤ (H / B.gcd id) * (H / B.gcd id - 1) ^ (S.card ^ 2) := by
  have hgH : B.gcd id ∣ H := Finset.gcd_dvd hHB
  calc
    H = (H / B.gcd id) * B.gcd id := (Nat.div_mul_cancel hgH).symm
    _ ≤ (H / B.gcd id) * (H / B.gcd id - 1) ^ (S.card ^ 2) :=
      Nat.mul_le_mul_left _ (Height.gcd_le_pow hpos hS hs hprimitive hBA hHB hH hcard hk)

/-- Relative height for a primitive positive sum-supported set. This is the
interface used in the cardinality argument. Positivity of `H` and nonemptiness
of `B` follow from the stated assumptions. The empty-support case is handled
separately, without using the two-element gcd-support argument. -/
theorem relative_height {A B S : Finset ℕ} {H : ℕ}
    (hpos : ∀ a ∈ A, 0 < a) (hS : ∀ p ∈ S, p.Prime)
    (hs : SumSupported A S) (hprimitive : A.gcd id = 1)
    (hBA : B ⊆ A) (hHB : H ∈ B) (hH : ∀ a ∈ A, a ≤ H)
    (hcard : S.card < B.card) :
    H ≤ (H / B.gcd id) ^ (S.card ^ 2 + 1) := by
  by_cases hk : S.card = 0
  · have hSempty : S = ∅ := Finset.card_eq_zero.mp hk
    have hAcard : A.card ≤ 1 := Height.card_le_one_of_empty_support hpos (hSempty ▸ hs)
    have hHA : H ∈ A := hBA hHB
    have hAsingle : A = {H} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hHA, fun a ha => Finset.card_le_one.mp hAcard a ha H hHA⟩
    have hHone : H = 1 := by simpa [hAsingle] using hprimitive
    have hgH : B.gcd id ∣ H := Finset.gcd_dvd hHB
    have hgone : B.gcd id = 1 := Nat.eq_one_of_dvd_one (hHone ▸ hgH)
    simp [hHone, hgone]
  · have hkpos : 0 < S.card := Nat.pos_of_ne_zero hk
    calc
      H ≤ (H / B.gcd id) * (H / B.gcd id - 1) ^ (S.card ^ 2) :=
        relative_height_strong hpos hS hs hprimitive hBA hHB hH hcard hkpos
      _ ≤ (H / B.gcd id) * (H / B.gcd id) ^ (S.card ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
      _ = (H / B.gcd id) ^ (S.card ^ 2 + 1) := by
        rw [pow_succ (H / B.gcd id) (S.card ^ 2), mul_comm]

end Erdos126
