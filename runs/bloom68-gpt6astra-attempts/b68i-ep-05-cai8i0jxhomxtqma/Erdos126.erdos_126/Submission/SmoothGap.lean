import Submission.Framework

/-!
# A gcd-sensitive gap bound for supported sums

If more than `S.card` distinct integers share a positive divisor `G`, and all
of their sums with `b` are supported on `S`, one of those sums is at most
`Nat.gcd b G * (X / G) ^ S.card`, where `X` bounds the integers.

The proof selects one factorization maximizer for each prime in `S`. At an
unselected integer, every prime-power factor of the normalized sum divides
a nonzero difference of quotients by `G`.
-/

namespace SumSupport

open scoped BigOperators

/-- A nonzero supported integer is the product of its prime-power factors
indexed by the supporting set. The set may contain unused primes. -/
lemma Supported.eq_prod_pow_factorization {S : Finset ℕ} {n : ℕ}
    (hs : Supported S n) (hn : n ≠ 0) :
    n = ∏ p ∈ S, p ^ n.factorization p := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ S, p ^ n.factorization p := by
      apply Finset.prod_subset hs.primeFactors_subset
      intro p _ hp
      have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp only [hz, pow_zero]

/-- A common divisor of two values of a primitive affine progression divides
its index difference. This handles all prime powers uniformly, even when the
underlying prime divides the step size. -/
lemma dvd_dist_of_dvd_add_mul {w h x y q : ℕ} (hcop : Nat.Coprime w h)
    (hx : q ∣ w + h * x) (hy : q ∣ w + h * y) : q ∣ Nat.dist x y := by
  have hc : Nat.Coprime q h :=
    ((Nat.coprime_add_mul_left_left w h x).mpr hcop).of_dvd_left hx
  have hd : q ∣ Nat.dist (w + h * x) (w + h * y) :=
    Nat.dvd_add (Nat.dvd_sub hx hy) (Nat.dvd_sub hy hx)
  rw [Nat.dist_add_add_left, Nat.dist_mul_left] at hd
  exact hc.dvd_of_dvd_mul_left hd

/-- The arithmetic gap bound with any positive common divisor `G`.
No assumption that `b ∉ B`, or that `G` is the greatest common divisor, is needed. -/
theorem exists_sum_le_gcd_mul_pow (B S : Finset ℕ) (G X b : ℕ)
    (hS : PrimeSet S) (hpos : Positive B) (hcard : S.card < B.card)
    (hG : 0 < G) (hdvd : ∀ a ∈ B, G ∣ a) (hX : ∀ a ∈ B, a ≤ X)
    (hb : 0 < b) (hsup : ∀ a ∈ B, Supported S (b + a)) :
    ∃ a ∈ B, b + a ≤ Nat.gcd b G * (X / G) ^ S.card := by
  classical
  have hB : B.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  let g := Nat.gcd b G
  let w := b / g
  let h := G / g
  let U := fun a : ℕ => w + h * (a / G)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right b hG
  have hcop : Nat.Coprime w h := Nat.coprime_div_gcd_div_gcd hg
  have hgb : g * (b / g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left b G)
  have hgG : g * (G / g) = G := Nat.mul_div_cancel' (Nat.gcd_dvd_right b G)
  have hUeq : ∀ a ∈ B, g * U a = b + a := by
    intro a ha
    change g * (b / g + (G / g) * (a / G)) = b + a
    rw [Nat.mul_add, ← Nat.mul_assoc, hgb, hgG, Nat.mul_div_cancel' (hdvd a ha)]
  have hUpos : ∀ a ∈ B, 0 < U a := by
    intro a ha
    apply Nat.pos_of_mul_pos_left (a := g)
    rw [hUeq a ha]
    exact add_pos hb (hpos a ha)
  have hUsup : ∀ a ∈ B, Supported S (U a) := by
    intro a ha
    apply (hsup a ha).of_dvd
    rw [← hUeq a ha]
    exact dvd_mul_left _ _
  have hmax : ∀ p : ℕ, ∃ a ∈ B, ∀ a' ∈ B,
      (U a').factorization p ≤ (U a).factorization p := by
    intro p
    exact B.exists_max_image (fun a => (U a).factorization p) hB
  choose f hf hfmax using hmax
  have hsel : (S.image f).card < B.card := Finset.card_image_le.trans_lt hcard
  obtain ⟨a, ha, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hsel
  have hpow : ∀ p ∈ S, p ^ (U a).factorization p ≤ X / G := by
    intro p hpS
    have hp := hS p hpS
    have hfp := hf p
    have hne : a ≠ f p := by
      intro heq
      apply hnot
      rw [heq]
      exact Finset.mem_image_of_mem f hpS
    have hneq : a / G ≠ f p / G := by
      intro heq
      exact hne ((Nat.div_left_inj (hdvd a ha) (hdvd (f p) hfp)).mp heq)
    have hdiva : p ^ (U a).factorization p ∣ U a :=
      (hp.pow_dvd_iff_le_factorization (hUpos a ha).ne').mpr le_rfl
    have hdivf : p ^ (U a).factorization p ∣ U (f p) :=
      (hp.pow_dvd_iff_le_factorization (hUpos (f p) hfp).ne').mpr (hfmax p a ha)
    have hdivdiff : p ^ (U a).factorization p ∣ Nat.dist (a / G) (f p / G) :=
      dvd_dist_of_dvd_add_mul hcop hdiva hdivf
    have hbounda : a / G ≤ X / G := Nat.div_le_div_right (hX a ha)
    have hboundf : f p / G ≤ X / G := Nat.div_le_div_right (hX (f p) hfp)
    have hdist : Nat.dist (a / G) (f p / G) ≤ X / G := by
      rcases le_total (a / G) (f p / G) with hle | hle
      · rw [Nat.dist_eq_sub_of_le hle]
        exact (Nat.sub_le _ _).trans hboundf
      · rw [Nat.dist_eq_sub_of_le_right hle]
        exact (Nat.sub_le _ _).trans hbounda
    exact (Nat.le_of_dvd (Nat.dist_pos_of_ne hneq) hdivdiff).trans hdist
  have hUb : U a ≤ (X / G) ^ S.card := by
    calc
      U a = ∏ p ∈ S, p ^ (U a).factorization p :=
        (hUsup a ha).eq_prod_pow_factorization (hUpos a ha).ne'
      _ ≤ ∏ _p ∈ S, X / G :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hpow
      _ = (X / G) ^ S.card := Finset.prod_const _
  refine ⟨a, ha, ?_⟩
  calc
    b + a = g * U a := (hUeq a ha).symm
    _ ≤ g * (X / G) ^ S.card := Nat.mul_le_mul_left g hUb

end SumSupport
