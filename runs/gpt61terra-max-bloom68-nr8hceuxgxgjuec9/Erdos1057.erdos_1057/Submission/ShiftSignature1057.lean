import Mathlib
import FormalConjecturesForMathlib.NumberTheory.Carmichael

/-!
# Prime-shift support collisions: finite arithmetic core

This file imports neither `Submission.Spec` nor the admitted conjecture.  It
checks the support/gcd mechanism, distinct-support multiplier reservoirs,
and the two-spoiler preservation of the no-singleton congruence tests.  The
analytic counting arguments in the accompanying research note are not claimed
to be formalized here.
-/

open Finset Filter
open scoped BigOperators Topology

namespace ShiftSignature1057

/-- A fixed power deficit at arbitrarily large scales refutes the logarithmic
    exponent-one limit.  This is conditional and supplies no such deficit. -/
theorem fixed_power_gap_refutes_limit (f : ℝ → ℝ) (δ : ℝ)
    (hδ : 0 < δ)
    (hgap : ∀ A : ℝ, ∃ x : ℝ, A ≤ x ∧ 1 < x ∧ 1 ≤ f x ∧ f x ≤ x ^ (1 - δ)) :
    ¬ Tendsto (fun x ↦ Real.log (f x) / Real.log x) atTop (𝓝 1) := by
  intro htend
  have hevent := (tendsto_order.mp htend).1 (1 - δ / 2) (by linarith)
  obtain ⟨A, hA⟩ := eventually_atTop.mp hevent
  obtain ⟨x, hxA, hxone, hfx, hpow⟩ := hgap A
  have hlim := hA x hxA
  have hlog : Real.log (f x) ≤ (1 - δ) * Real.log x := by
    have hh := Real.log_le_log (by linarith : 0 < f x) hpow
    rw [Real.log_rpow (by linarith : 0 < x)] at hh
    exact hh
  have hratio : Real.log (f x) / Real.log x ≤ 1 - δ :=
    (div_le_iff₀ (Real.log_pos hxone)).mpr hlog
  linarith

/-- For a function eventually between one and its argument, nonconvergence
    of the logarithmic ratio is exactly a fixed power deficit on an
    unbounded set.  This is a reduction, not a proof of nonconvergence. -/
theorem fixed_power_gap_iff_nonconvergence {f : ℝ → ℝ}
    (hbound : ∀ᶠ x : ℝ in atTop, 1 < x ∧ 1 ≤ f x ∧ f x ≤ x) :
    (¬ Tendsto (fun x ↦ Real.log (f x) / Real.log x) atTop (𝓝 1)) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, ∃ x : ℝ, A ≤ x ∧ f x < x ^ (1 - δ) := by
  have hratio_upper {x : ℝ} (hx : 1 < x) (hf : 1 ≤ f x) (hfx : f x ≤ x) :
      Real.log (f x) / Real.log x ≤ 1 := by
    apply (div_le_iff₀ (Real.log_pos hx)).mpr
    simpa using Real.log_le_log (by linarith : 0 < f x) hfx
  have hratio_lower {x a : ℝ} (hx : 1 < x) (hfx : x ^ a ≤ f x) :
      a ≤ Real.log (f x) / Real.log x := by
    apply (le_div_iff₀ (Real.log_pos hx)).mpr
    have hh := Real.log_le_log (Real.rpow_pos_of_pos (by linarith : 0 < x) a) hfx
    rw [Real.log_rpow (by linarith : 0 < x)] at hh
    exact hh
  constructor
  · intro hfail
    by_contra hnogap
    apply hfail
    apply tendsto_order.mpr
    constructor
    · intro a ha
      let δ : ℝ := (1 - a) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hno : ¬ (∀ A : ℝ, ∃ x : ℝ, A ≤ x ∧ f x < x ^ (1 - δ)) := by
        intro hh
        exact hnogap ⟨δ, hδ, hh⟩
      push Not at hno
      obtain ⟨A, hA⟩ := hno
      filter_upwards [eventually_ge_atTop A, hbound] with x hx hxb
      have hlower := hratio_lower hxb.1 (hA x hx)
      dsimp [δ] at hlower
      linarith
    · intro b hb
      filter_upwards [hbound] with x hx
      have hh := hratio_upper hx.1 hx.2.1 hx.2.2
      linarith
  · rintro ⟨δ, hδ, hgap⟩
    apply fixed_power_gap_refutes_limit f δ hδ
    intro A
    obtain ⟨B, hB⟩ := eventually_atTop.mp hbound
    obtain ⟨x, hx, hp⟩ := hgap (max A B)
    have hxA : A ≤ x := (le_max_left A B).trans hx
    have hxB : B ≤ x := (le_max_right A B).trans hx
    have hfx := hB x hxB
    exact ⟨x, hxA, hfx.1, hfx.2.1, hp.le⟩

/-- Prime divisors of `p - 1` larger than the cutoff. -/
def signature (z p : ℕ) : Finset ℕ :=
  (p - 1).primeFactors.filter (fun q ↦ z < q)

/-- The shift gcd of a finite prime-factor block. -/
def shiftGcd (s : Finset ℕ) : ℕ := s.gcd (fun p ↦ p - 1)

/-- For positive shifts, membership in the signature means exactly prime
    divisibility above the cutoff. -/
theorem mem_signature_iff {z p q : ℕ} (hp : 1 < p) :
    q ∈ signature z p ↔ q.Prime ∧ q ∣ p - 1 ∧ z < q := by
  have hp0 : p - 1 ≠ 0 := by omega
  simp [signature, Nat.mem_primeFactors, hp0, and_assoc]

/-- If a block has one signature, every large prime appearing in any shift
    appears in the gcd of all shifts.  This is the arithmetic step used in
    the reciprocal-sum estimate, and it needs no primality of the labels p. -/
theorem large_prime_dvd_shiftGcd (z : ℕ) (s : Finset ℕ)
    (hp : ∀ p ∈ s, 1 < p)
    (hsame : ∀ p ∈ s, ∀ r ∈ s, signature z p = signature z r)
    {p q : ℕ} (hps : p ∈ s) (hq : q.Prime) (hqz : z < q)
    (hqp : q ∣ p - 1) : q ∣ shiftGcd s := by
  have hmem : q ∈ signature z p :=
    (mem_signature_iff (hp p hps)).mpr ⟨hq, hqp, hqz⟩
  unfold shiftGcd
  apply Finset.dvd_gcd
  intro r hrs
  have hm : q ∈ signature z r := (hsame p hps r hrs) ▸ hmem
  exact ((mem_signature_iff (hp r hrs)).mp hm).2.1

/-- Any prime factor of a reduced shift is either small or divides the block
    gcd.  We state the factorization as an equality, so no division convention
    at zero is hidden in the lemma. -/
theorem reduced_shift_support (z : ℕ) (s : Finset ℕ)
    (hp : ∀ p ∈ s, 1 < p)
    (hsame : ∀ p ∈ s, ∀ r ∈ s, signature z p = signature z r)
    {p a q : ℕ} (hps : p ∈ s) (heq : p - 1 = shiftGcd s * a)
    (hq : q.Prime) (hqa : q ∣ a) : q ≤ z ∨ q ∣ shiftGcd s := by
  by_cases hz : q ≤ z
  · exact Or.inl hz
  · apply Or.inr
    apply large_prime_dvd_shiftGcd z s hp hsame hps hq (by omega)
    rw [heq]
    exact dvd_mul_of_dvd_right hqa _

/-- A prime present in one large-shift support and absent from the other
    distinguishes the signatures. -/
theorem different_signature_of_witness {z p r q : ℕ}
    (hp : 1 < p) (hr : 1 < r) (hq : q.Prime) (hqz : z < q)
    (hqp : q ∣ p - 1) (hqr : ¬q ∣ r - 1) :
    signature z p ≠ signature z r := by
  intro h
  have hm : q ∈ signature z p := (mem_signature_iff hp).mpr ⟨hq, hqp, hqz⟩
  have hm' : q ∈ signature z r := h ▸ hm
  exact hqr ((mem_signature_iff hr).mp hm').2.1

/-- In a prime-labelled product, a prime divides the product exactly when
    it occurs among the labels. -/
theorem prime_dvd_label_product_iff {q : ℕ} (hq : q.Prime) (s : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime) :
    q ∣ ∏ r ∈ s, r ↔ q ∈ s := by
  constructor
  · intro hd
    obtain ⟨r, hrs, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hd
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hs r hrs)).mp hqr
    simpa [heq] using hrs
  · intro hqs
    exact Finset.dvd_prod_of_mem (fun r : ℕ ↦ r) hqs

/-- The prime labels in `1 + k * prod s` are recovered from its shift,
    provided the label prime does not divide the common multiplier. -/
theorem multiplier_label_iff {q k : ℕ} (hq : q.Prime) (hnk : ¬ q ∣ k)
    (s : Finset ℕ) (hs : ∀ r ∈ s, r.Prime) :
    q ∣ (1 + k * ∏ r ∈ s, r) - 1 ↔ q ∈ s := by
  have heq : (1 + k * ∏ r ∈ s, r) - 1 = k * ∏ r ∈ s, r := by omega
  rw [heq]
  constructor
  · intro h
    rcases hq.dvd_mul.mp h with hk | hprod
    · exact (hnk hk).elim
    · exact (prime_dvd_label_product_iff hq s hs).mp hprod
  · intro h
    exact dvd_mul_of_dvd_right ((prime_dvd_label_product_iff hq s hs).mpr h) k

/-- A symmetric-difference label above z certifies distinct shifted supports
    for two members of a common-multiplier reservoir. -/
theorem multiplier_signatures_different {z k q : ℕ} (hq : q.Prime)
    (hqz : z < q) (hnk : ¬ q ∣ k) (s t : Finset ℕ)
    (hs : ∀ r ∈ s, r.Prime) (ht : ∀ r ∈ t, r.Prime)
    (hqs : q ∈ s) (hqt : q ∉ t) (hk : 0 < k) :
    signature z (1 + k * ∏ r ∈ s, r) ≠
      signature z (1 + k * ∏ r ∈ t, r) := by
  have hsp : 0 < ∏ r ∈ s, r := Finset.prod_pos (fun r hr ↦ (hs r hr).pos)
  have htp : 0 < ∏ r ∈ t, r := Finset.prod_pos (fun r hr ↦ (ht r hr).pos)
  have hks : 0 < k * ∏ r ∈ s, r := Nat.mul_pos hk hsp
  have hkt : 0 < k * ∏ r ∈ t, r := Nat.mul_pos hk htp
  apply different_signature_of_witness (q := q) (by omega) (by omega) hq hqz
  · exact (multiplier_label_iff hq hnk s hs).mpr hqs
  · intro hdiv
    exact hqt ((multiplier_label_iff hq hnk t ht).mp hdiv)

/-- If every label occurs at least once, the lcm of the squarefree
    label-products is exactly the product of all labels. -/
theorem covered_label_lcm (Q : Finset ℕ) (S : Finset (Finset ℕ))
    (hprime : ∀ q ∈ Q, q.Prime)
    (hsub : ∀ d ∈ S, d ⊆ Q)
    (hcover : ∀ q ∈ Q, ∃ d ∈ S, q ∈ d) :
    S.lcm (fun d ↦ ∏ q ∈ d, q) = ∏ q ∈ Q, q := by
  have hpair : (↑Q : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro a ha b hb hab
    apply ((hprime a ha).coprime_iff_not_dvd).mpr
    intro hdiv
    exact hab ((Nat.prime_dvd_prime_iff_eq (hprime a ha) (hprime b hb)).mp hdiv)
  have hq : Q.lcm id = ∏ q ∈ Q, q := Finset.lcm_eq_prod hpair
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro d hd
    exact Finset.prod_dvd_prod_of_subset d Q id (hsub d hd)
  · rw [← hq]
    apply Finset.lcm_dvd
    intro q hqmem
    obtain ⟨d, hd, hqd⟩ := hcover q hqmem
    have hdvd : q ∣ ∏ r ∈ d, r := Finset.dvd_prod_of_mem id hqd
    exact hdvd.trans (Finset.dvd_lcm hd)

/-- The exact common shift lcm in a nonempty common-multiplier pool.  In
    particular, no pigeonhole is needed once every active label occurs. -/
theorem covered_multiplier_lcm (k : ℕ) (Q : Finset ℕ) (S : Finset (Finset ℕ))
    (hk : 0 < k) (hS : S.Nonempty)
    (hprime : ∀ q ∈ Q, q.Prime)
    (hsub : ∀ d ∈ S, d ⊆ Q)
    (hcover : ∀ q ∈ Q, ∃ d ∈ S, q ∈ d) :
    S.lcm (fun d ↦ k * ∏ q ∈ d, q) = k * ∏ q ∈ Q, q := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro d hd
    exact Nat.mul_dvd_mul_left k (Finset.prod_dvd_prod_of_subset d Q id (hsub d hd))
  · have hkdiv : k ∣ S.lcm (fun d ↦ k * ∏ q ∈ d, q) := by
      obtain ⟨d, hd⟩ := hS
      exact (Nat.dvd_mul_right k _).trans (Finset.dvd_lcm hd)
    obtain ⟨m, hm⟩ := hkdiv
    have hall : S.lcm (fun d ↦ ∏ q ∈ d, q) ∣ m := by
      apply Finset.lcm_dvd
      intro d hd
      apply (Nat.mul_dvd_mul_iff_left hk).mp
      simpa [hm] using (Finset.dvd_lcm (f := fun d ↦ k * ∏ q ∈ d, q) hd)
    rw [covered_label_lcm Q S hprime hsub hcover] at hall
    simpa [hm] using Nat.mul_dvd_mul_left k hall

/-- For one modulus, record the prime labels whose shifts omit it. -/
def omissions (s : Finset ℕ) (m : ℕ) : Finset ℕ :=
  s.filter (fun p ↦ ¬ m ∣ p - 1)

/-- Adding two labels with identical residue behavior preserves the
    no-singleton test for a given modulus.  If the modulus is outside the
    old common shift cover, all old labels omit it, so two old labels suffice. -/
theorem pair_extension_preserves_omissions (s : Finset ℕ) (a b m M : ℕ)
    (hcard : 2 ≤ s.card) (hab : a ≠ b)
    (hcover : ∀ p ∈ s, p - 1 ∣ M)
    (hold : m ∣ M → (omissions s m).card ≠ 1)
    (hequal : m ∣ M → (m ∣ a - 1 ↔ m ∣ b - 1)) :
    (omissions (insert a (insert b s)) m).card ≠ 1 := by
  classical
  by_cases hm : m ∣ M
  · have ho := hold hm
    by_cases hma : m ∣ a - 1
    · have hmb : m ∣ b - 1 := (hequal hm).mp hma
      have heq : omissions (insert a (insert b s)) m = omissions s m := by
        simp [omissions, Finset.filter_insert, hma, hmb]
      rw [heq]
      exact ho
    · have hmb : ¬m ∣ b - 1 := fun h ↦ hma ((hequal hm).mpr h)
      have hamem : a ∈ omissions (insert a (insert b s)) m := by
        simp [omissions, hma]
      have hbmem : b ∈ omissions (insert a (insert b s)) m := by
        simp [omissions, hmb]
      have hh : 1 < (omissions (insert a (insert b s)) m).card :=
        Finset.one_lt_card.mpr ⟨a, hamem, b, hbmem, hab⟩
      omega
  · have hsub : s ⊆ omissions (insert a (insert b s)) m := by
      intro p hp
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp), ?_⟩
      intro hdiv
      exact hm (hdiv.trans (hcover p hp))
    have hh := Finset.card_le_card hsub
    omega

/-- Equal residues modulo a common cover have equal shift-divisibility
    behavior at every divisor of that cover. -/
theorem same_divisibility_of_modeq {a b m M : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : m ∣ M) (h : a ≡ b [MOD M]) :
    m ∣ a - 1 ↔ m ∣ b - 1 := by
  have hsub : a - 1 ≡ b - 1 [MOD m] :=
    Nat.ModEq.sub_right ha hb (h.of_dvd hm)
  constructor
  · intro hd
    exact Nat.modEq_zero_iff_dvd.mp (hsub.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  · intro hd
    exact Nat.modEq_zero_iff_dvd.mp (hsub.trans (Nat.modEq_zero_iff_dvd.mpr hd))

/-- If the possible signatures are subsets of `u` and each signature occurs
    at most `j` times, the number of labels is at most `j * 2^|u|`. -/
theorem signature_multiplicity_card_bound (z : ℕ) (s u : Finset ℕ) (j : ℕ)
    (hsub : ∀ p ∈ s, signature z p ⊆ u)
    (hbound : ∀ v ∈ s.image (signature z),
      (s.filter (fun p ↦ signature z p = v)).card ≤ j) :
    s.card ≤ j * 2 ^ u.card := by
  classical
  have hsets : s.image (signature z) ⊆ u.powerset := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_powerset.mpr (hsub p hp)
  calc
    s.card ≤ j * (s.image (signature z)).card := Finset.card_le_mul_card_image s j hbound
    _ ≤ j * u.powerset.card := Nat.mul_le_mul_left j (Finset.card_le_card hsets)
    _ = j * 2 ^ u.card := by rw [Finset.card_powerset]

/-- A common shift cover contains every large prime in every signature. -/
theorem signatures_subset_cover (z N : ℕ) (s : Finset ℕ)
    (hN : 1 < N) (hp : ∀ p ∈ s, 1 < p)
    (hcover : ∀ p ∈ s, p - 1 ∣ N - 1) :
    ∀ p ∈ s, signature z p ⊆ signature z N := by
  intro p hps q hq
  obtain ⟨hprime, hd, hz⟩ := (mem_signature_iff (hp p hps)).mp hq
  exact (mem_signature_iff hN).mpr ⟨hprime, hd.trans (hcover p hps), hz⟩

/-- In particular, any family satisfying the divisibility part of Korselt
    with multiplicity at most `j` has at most `j * 2^w` prime labels, where
    `w` is the number of prime divisors of `N-1` above the cutoff. -/
theorem bounded_signature_multiplicity_korselt (z N : ℕ) (s : Finset ℕ) (j : ℕ)
    (hN : 1 < N) (hp : ∀ p ∈ s, 1 < p)
    (hcover : ∀ p ∈ s, p - 1 ∣ N - 1)
    (hbound : ∀ v ∈ s.image (signature z),
      (s.filter (fun p ↦ signature z p = v)).card ≤ j) :
    s.card ≤ j * 2 ^ (signature z N).card :=
  signature_multiplicity_card_bound z s (signature z N) j
    (signatures_subset_cover z N s hN hp hcover) hbound

/-- If signatures have bounded size, the number of possible signatures is
    the appropriate partial sum of binomial coefficients, not just `2^|u|`. -/
theorem signature_small_card_bound (z : ℕ) (s u : Finset ℕ) (j d : ℕ)
    (hsub : ∀ p ∈ s, signature z p ⊆ u)
    (hsize : ∀ p ∈ s, (signature z p).card ≤ d)
    (hbound : ∀ v ∈ s.image (signature z),
      (s.filter (fun p ↦ signature z p = v)).card ≤ j) :
    s.card ≤ j * ∑ i ∈ Finset.range (d + 1), Nat.choose u.card i := by
  classical
  have hsets : s.image (signature z) ⊆
      (Finset.range (d + 1)).biUnion (fun i ↦ u.powersetCard i) := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_biUnion.mpr
    exact ⟨(signature z p).card, Finset.mem_range.mpr (Nat.lt_succ_of_le (hsize p hp)),
      Finset.mem_powersetCard.mpr ⟨hsub p hp, rfl⟩⟩
  calc
    s.card ≤ j * (s.image (signature z)).card := Finset.card_le_mul_card_image s j hbound
    _ ≤ j * ((Finset.range (d + 1)).biUnion (fun i ↦ u.powersetCard i)).card :=
      Nat.mul_le_mul_left j (Finset.card_le_card hsets)
    _ ≤ j * ∑ i ∈ Finset.range (d + 1), (u.powersetCard i).card :=
      Nat.mul_le_mul_left j Finset.card_biUnion_le
    _ = j * ∑ i ∈ Finset.range (d + 1), Nat.choose u.card i := by
      simp only [Finset.card_powersetCard]

/-- Below the square of the cutoff, a positive shift has at most one prime
    divisor greater than that cutoff. -/
theorem signature_card_le_one_of_square_bound {z p : ℕ} (hp : 1 < p)
    (hb : p ≤ z * z) : (signature z p).card ≤ 1 := by
  by_contra hh
  have hcard : 1 < (signature z p).card := by omega
  obtain ⟨q, hq, r, hr, hneq⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨hqp, hqd, hqz⟩ := (mem_signature_iff hp).mp hq
  obtain ⟨hrp, hrd, hrz⟩ := (mem_signature_iff hp).mp hr
  have hprod : q * r ∣ p - 1 := Nat.Prime.dvd_mul_of_dvd_ne hneq hqp hrp hqd hrd
  have hle : q * r ≤ p - 1 := Nat.le_of_dvd (by omega) hprod
  have hzle : z * z ≤ z * r := Nat.mul_le_mul_left z (Nat.le_of_lt hrz)
  have hzlt : z * r < q * r := Nat.mul_lt_mul_of_pos_right hqz (by omega)
  have hlt : z * z < q * r := lt_of_le_of_lt hzle hzlt
  omega

/-- With pairwise distinct signatures and prime labels below `z²`, the
    number of labels is at most one plus the number of large primes in the
    common shift cover. -/
theorem singleton_signature_korselt (z N : ℕ) (s : Finset ℕ)
    (hN : 1 < N) (hp : ∀ p ∈ s, 1 < p)
    (hcover : ∀ p ∈ s, p - 1 ∣ N - 1)
    (hsmall : ∀ p ∈ s, p ≤ z * z)
    (hinj : Set.InjOn (signature z) (↑s : Set ℕ)) :
    s.card ≤ 1 + (signature z N).card := by
  have hfiber : ∀ v ∈ s.image (signature z),
      (s.filter (fun p ↦ signature z p = v)).card ≤ 1 := by
    intro v hv
    apply Finset.card_le_one.mpr
    intro p hp' q hq'
    have hp'' := Finset.mem_filter.mp hp'
    have hq'' := Finset.mem_filter.mp hq'
    exact hinj hp''.1 hq''.1 (hp''.2.trans hq''.2.symm)
  have h := signature_small_card_bound z s (signature z N) 1 1
    (signatures_subset_cover z N s hN hp hcover)
    (fun p hp' ↦ signature_card_le_one_of_square_bound (hp p hp') (hsmall p hp')) hfiber
  simpa [Finset.sum_range_succ] using h

/-- A direct construction of a Carmichael number from three prime factors;
    this proves examples without importing the admitted specification. -/
theorem three_primes_carmichael {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p.Coprime q) (hpqr : (p * q).Coprime r)
    (hcomp : ¬ (p * q * r).Prime)
    (hpd : p - 1 ∣ p * q * r - 1) (hqd : q - 1 ∣ p * q * r - 1)
    (hrd : r - 1 ∣ p * q * r - 1) : IsCarmichael (p * q * r) := by
  have hn : 1 < p * q * r := by
    calc
      1 < p := hp.one_lt
      _ ≤ p * q := Nat.le_mul_of_pos_right _ hq.pos
      _ ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
  intro b hb hc
  refine ⟨?_, hcomp, hn⟩
  apply (Nat.probablePrime_iff_modEq _ hb).mpr
  have hlocal (u : ℕ) (hu : u.Prime) (hud : u ∣ p * q * r)
      (hud' : u - 1 ∣ p * q * r - 1) : b ^ (p * q * r - 1) ≡ 1 [MOD u] := by
    obtain ⟨k, hk⟩ := hud'
    have hcop : b.Coprime u := hc.symm.coprime_dvd_right hud
    have hmod := (Nat.ModEq.pow_card_sub_one_eq_one hu hcop).pow k
    simp only [← pow_mul, one_pow] at hmod
    simpa only [hk] using hmod
  have h1 : b ^ (p * q * r - 1) ≡ 1 [MOD p] :=
    hlocal p hp (dvd_mul_of_dvd_left (dvd_mul_right p q) r) hpd
  have h2 : b ^ (p * q * r - 1) ≡ 1 [MOD q] :=
    hlocal q hq (dvd_mul_of_dvd_left (dvd_mul_left q p) r) hqd
  have h3 : b ^ (p * q * r - 1) ≡ 1 [MOD r] :=
    hlocal r hr (dvd_mul_left r (p * q)) hrd
  exact (Nat.modEq_and_modEq_iff_modEq_mul hpqr).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨h1, h2⟩, h3⟩

/-- An actual Carmichael number, not merely a candidate. -/
theorem actual_carmichael_6601 : IsCarmichael 6601 := by
  have h := three_primes_carmichael (p := 7) (q := 23) (r := 41)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- A standalone copy of the counting function, definitionally the same
    expression as in the specification but requiring no import of it. -/
noncomputable def standaloneCounting (x : ℝ) : ℝ :=
  ({n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}.ncard : ℝ)

/-- The standalone counting function is positive from 6601 onward. -/
theorem standalone_counting_ge_one {x : ℝ} (hx : (6601 : ℝ) ≤ x) :
    1 ≤ standaloneCounting x := by
  let S : Set ℕ := {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}
  have hfin : S.Finite := (Set.finite_le_nat ⌈x⌉₊).subset (by
    intro n hn
    exact_mod_cast (hn.2.trans (Nat.le_ceil x)))
  have hpos : 0 < S.ncard := (Set.ncard_pos hfin).mpr ⟨6601, actual_carmichael_6601, hx⟩
  have hone : 1 ≤ S.ncard := by omega
  change 1 ≤ (S.ncard : ℝ)
  exact_mod_cast hone

/-- The counting function is bounded above by its real argument. -/
theorem standalone_counting_le_self {x : ℝ} (hx : 0 ≤ x) : standaloneCounting x ≤ x := by
  let S : Set ℕ := {n : ℕ | IsCarmichael n ∧ (n : ℝ) ≤ x}
  have hsub : S ⊆ Set.Icc 1 ⌊x⌋₊ := by
    intro n hn
    have hn1 : 1 < n := (hn.1 1 (by decide) (Nat.coprime_one_right n)).2.2
    exact ⟨by omega, Nat.le_floor hn.2⟩
  have hcard : S.ncard ≤ ⌊x⌋₊ := by
    have hc := Set.ncard_le_ncard hsub (Set.finite_Icc 1 ⌊x⌋₊)
    simpa using hc
  have hcast : (S.ncard : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hcard
  exact hcast.trans (Nat.floor_le hx)

/-- An exact equivalence for the standalone copy of the specification:
    no counterexample or fixed-gap hypothesis is provided here. -/
theorem standalone_fixed_gap_iff :
    (¬ Tendsto (fun x ↦ Real.log (standaloneCounting x) / Real.log x) atTop (𝓝 1)) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, ∃ x : ℝ,
        A ≤ x ∧ standaloneCounting x < x ^ (1 - δ) := by
  apply fixed_power_gap_iff_nonconvergence
  filter_upwards [eventually_ge_atTop (6602 : ℝ)] with x hx
  have hxone : 1 < x := by linarith
  have hx6601 : (6601 : ℝ) ≤ x := by linarith
  exact ⟨hxone, standalone_counting_ge_one hx6601,
    standalone_counting_le_self (by linarith)⟩

/-- Precisely the requested kind of fixed-power gap would refute the
    standalone copy of the specification's limit.  This theorem assumes
    the gap; it does not prove that such a gap exists. -/
theorem standalone_disproof_of_fixed_gap (δ : ℝ) (hδ : 0 < δ)
    (hgap : ∀ A : ℝ, ∃ x : ℝ, A ≤ x ∧ standaloneCounting x < x ^ (1 - δ)) :
    ¬ Tendsto (fun x ↦ Real.log (standaloneCounting x) / Real.log x) atTop (𝓝 1) := by
  apply fixed_power_gap_refutes_limit standaloneCounting δ hδ
  intro A
  obtain ⟨x, hx, hp⟩ := hgap (max A 6602)
  have hA : A ≤ x := (le_max_left _ _).trans hx
  have hx6601 : (6601 : ℝ) ≤ x := by
    have hh := (le_max_right A (6602 : ℝ)).trans hx
    linarith
  have hxone : 1 < x := by linarith
  exact ⟨x, hA, hxone, standalone_counting_ge_one hx6601, hp.le⟩

/-- The three shifted supports are pairwise distinct even after 2 and 3
    are ignored, so the actual Carmichael example has no collision. -/
theorem actual_6601_has_distinct_signatures :
    signature 3 7 ≠ signature 3 23 ∧
    signature 3 7 ≠ signature 3 41 ∧
    signature 3 23 ≠ signature 3 41 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (different_signature_of_witness (q := 11) (p := 23) (r := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).symm
  · exact (different_signature_of_witness (q := 5) (p := 41) (r := 7)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).symm
  · exact different_signature_of_witness (q := 11) (p := 23) (r := 41)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- The non-Carmichael local-test obstruction from the earlier correlation
    note also has pairwise distinct signatures after ignoring all q ≤ 10. -/
theorem obstruction_has_distinct_signatures :
    signature 10 1039 ≠ signature 10 1399 ∧
    signature 10 1039 ≠ signature 10 1579 ∧
    signature 10 1039 ≠ signature 10 1291 ∧
    signature 10 1399 ≠ signature 10 1579 ∧
    signature 10 1399 ≠ signature 10 1291 ∧
    signature 10 1579 ≠ signature 10 1291 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact different_signature_of_witness (q := 173) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 173) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 173) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 233) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 233) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 263) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)


/-- The unit-group exponent necessarily divides `n-1` for a Carmichael
    number.  This direction is proved directly from the definition. -/
theorem carmichael_exponent_dvd {n : ℕ} (h : IsCarmichael n) :
    ArithmeticFunction.carmichael n ∣ n - 1 := by
  have hn : 1 < n := (h 1 (by decide) (Nat.coprime_one_right n)).2.2
  let : NeZero n := ⟨by omega⟩
  rw [ArithmeticFunction.carmichael_eq_exponent (by omega),
    Monoid.exponent_dvd_iff_forall_pow_eq_one]
  intro u
  let b : ℕ := (u : ZMod n).val
  have hbz : (b : ZMod n) = (u : ZMod n) := ZMod.natCast_zmod_val _
  have hu : IsUnit (b : ZMod n) := by rw [hbz]; exact u.isUnit
  have hc : b.Coprime n := (ZMod.isUnit_iff_coprime b n).mp hu
  have hb : b ≠ 0 := by
    intro hz
    have hc0 : n.Coprime 0 := by simpa [hz] using hc.symm
    have hn1 := (Nat.coprime_zero_right n).mp hc0
    omega
  have hbpos : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
  have hmod := (Nat.probablePrime_iff_modEq n hbpos).mp (h b hbpos hc.symm).1
  have hz : (b : ZMod n) ^ (n - 1) = 1 := by
    have ht := (ZMod.natCast_eq_natCast_iff (b ^ (n - 1)) 1 n).mpr hmod
    simpa only [Nat.cast_pow, Nat.cast_one] using ht
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, Units.val_one, ← hbz] using hz

/-- The exponent of a prime is its predecessor. -/
theorem lambda_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.carmichael p = p - 1 := by
  by_cases hp2 : p = 2
  · subst p
    have h := ArithmeticFunction.carmichael_two_pow_of_le_two (n := 1) (by norm_num)
    simpa using h
  · have h := ArithmeticFunction.carmichael_pow_of_prime_ne_two 1 hp hp2
    simpa [Nat.totient_prime hp] using h

/-- Exact lambda, squarefreeness, and coprimality for the four-prime
    local-test obstruction. -/
theorem explicit_obstruction_arithmetic :
    Squarefree 2963068109329 ∧
    ArithmeticFunction.carmichael 2963068109329 = 13675634430 ∧
    Nat.Coprime 2963068109329 13675634430 ∧
    6 ∣ 2963068109329 - 1 ∧ 5 ∣ 13675634430 ∧
    ¬ (5 ∣ 2963068109329 - 1) := by
  have hmul : (1039 * 1399 * 1579 * 1291 : ℕ) = 2963068109329 := by norm_num
  have hsquare : Squarefree (1039 * 1399 * 1579 * 1291 : ℕ) := by
    rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
    refine ⟨by norm_num, ⟨by norm_num, ⟨by norm_num, ?_, ?_⟩, ?_⟩, ?_⟩
    all_goals exact (by norm_num : Nat.Prime _).prime.squarefree
  have hlam : ArithmeticFunction.carmichael (1039 * 1399 * 1579 * 1291 : ℕ) =
      13675634430 := by
    rw [ArithmeticFunction.carmichael_mul (by norm_num : (1039 * 1399 * 1579).Coprime 1291),
      ArithmeticFunction.carmichael_mul (by norm_num : (1039 * 1399).Coprime 1579),
      ArithmeticFunction.carmichael_mul (by norm_num : (1039 : ℕ).Coprime 1399),
      lambda_prime (by norm_num : Nat.Prime 1039),
      lambda_prime (by norm_num : Nat.Prime 1399),
      lambda_prime (by norm_num : Nat.Prime 1579),
      lambda_prime (by norm_num : Nat.Prime 1291)]
    norm_num
  refine ⟨hmul ▸ hsquare, hmul ▸ hlam, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The same finite obstruction is genuinely not a Carmichael number. -/
theorem explicit_obstruction_not_carmichael : ¬ IsCarmichael 2963068109329 := by
  intro h
  have hlam := carmichael_exponent_dvd h
  have hlam' : 13675634430 ∣ 2963068109329 - 1 := by
    rw [explicit_obstruction_arithmetic.2.1] at hlam
    exact hlam
  exact explicit_obstruction_arithmetic.2.2.2.2.2
    (explicit_obstruction_arithmetic.2.2.2.2.1.trans hlam')

/-- Prime support of the explicit obstruction. -/
def obstructionLabels : Finset ℕ := {1039, 1399, 1579, 1291}

/-- Three pairwise gcd bounds ensure that a prime outside the common bound
    is omitted by at least two of the three shifts. -/
theorem two_anchor_omissions {q a b c M : ℕ}
    (hab : Nat.gcd a b ∣ M) (hac : Nat.gcd a c ∣ M)
    (hbc : Nat.gcd b c ∣ M) (hq : ¬ q ∣ M) :
    (¬ q ∣ a ∧ ¬ q ∣ b) ∨ (¬ q ∣ a ∧ ¬ q ∣ c) ∨
      (¬ q ∣ b ∧ ¬ q ∣ c) := by
  have h1 : ¬ (q ∣ a ∧ q ∣ b) := by
    intro h
    exact hq ((Nat.dvd_gcd h.1 h.2).trans hab)
  have h2 : ¬ (q ∣ a ∧ q ∣ c) := by
    intro h
    exact hq ((Nat.dvd_gcd h.1 h.2).trans hac)
  have h3 : ¬ (q ∣ b ∧ q ∣ c) := by
    intro h
    exact hq ((Nat.dvd_gcd h.1 h.2).trans hbc)
  tauto

theorem two_witnessed_omissions {q e a b : ℕ} (he : e ≠ 0)
    (ha : a ∈ obstructionLabels) (hb : b ∈ obstructionLabels) (hab : a ≠ b)
    (haq : ¬ q ∣ a - 1) (hbq : ¬ q ∣ b - 1) :
    1 < (omissions obstructionLabels (q ^ e)).card := by
  have hq : q ∣ q ^ e := dvd_pow_self q he
  have ha' : ¬ q ^ e ∣ a - 1 := fun h ↦ haq (hq.trans h)
  have hb' : ¬ q ^ e ∣ b - 1 := fun h ↦ hbq (hq.trans h)
  apply Finset.one_lt_card.mpr
  exact ⟨a, Finset.mem_filter.mpr ⟨ha, ha'⟩,
    b, Finset.mem_filter.mpr ⟨hb, hb'⟩, hab⟩

/-- The four-prime non-Carmichael example passes the entire prime-power
    no-singleton hierarchy, not merely a finite list of congruences. -/
theorem obstruction_all_prime_power_omission_tests (q e : ℕ)
    (hq : q.Prime) (he : 0 < e)
    (hd : q ^ e ∣ ArithmeticFunction.carmichael 2963068109329) :
    (omissions obstructionLabels (q ^ e)).card ≠ 1 := by
  rw [explicit_obstruction_arithmetic.2.1] at hd
  by_cases h2 : q = 2
  · subst q
    have he1 : e = 1 := by
      by_contra hh
      have hge : 2 ≤ e := by omega
      have h4 : 4 ∣ 2 ^ e := by simpa using (Nat.pow_dvd_pow 2 hge)
      have hf : 4 ∣ 13675634430 := h4.trans hd
      norm_num at hf
    subst e
    decide
  by_cases h3 : q = 3
  · subst q
    have he1 : e = 1 := by
      by_contra hh
      have hge : 2 ≤ e := by omega
      have h9 : 9 ∣ 3 ^ e := by simpa using (Nat.pow_dvd_pow 3 hge)
      have hf : 9 ∣ 13675634430 := h9.trans hd
      norm_num at hf
    subst e
    decide
  have hq6 : ¬ q ∣ 6 := by
    intro hh
    have hqle : q ≤ 6 := Nat.le_of_dvd (by norm_num) hh
    have hqge : 2 ≤ q := hq.two_le
    interval_cases q <;> norm_num at *
  have hs : (¬ q ∣ 1038 ∧ ¬ q ∣ 1398) ∨
      (¬ q ∣ 1038 ∧ ¬ q ∣ 1578) ∨ (¬ q ∣ 1398 ∧ ¬ q ∣ 1578) :=
    two_anchor_omissions (M := 6) (by norm_num) (by norm_num) (by norm_num) hq6
  have hone := Nat.ne_of_gt he
  rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hh : 1 < (omissions obstructionLabels (q ^ e)).card := by
      apply two_witnessed_omissions hone (a := 1039) (b := 1399) <;>
        norm_num [obstructionLabels, ha, hb]
    omega
  · have hh : 1 < (omissions obstructionLabels (q ^ e)).card := by
      apply two_witnessed_omissions hone (a := 1039) (b := 1579) <;>
        norm_num [obstructionLabels, ha, hb]
    omega
  · have hh : 1 < (omissions obstructionLabels (q ^ e)).card := by
      apply two_witnessed_omissions hone (a := 1399) (b := 1579) <;>
        norm_num [obstructionLabels, ha, hb]
    omega


theorem obstruction_labels_are_prime : ∀ p ∈ obstructionLabels, p.Prime := by
  norm_num [obstructionLabels]

theorem obstruction_prime_factors :
    (2963068109329 : ℕ).primeFactors = obstructionLabels := by
  have hprod : ∏ p ∈ obstructionLabels, p = 2963068109329 := by
    norm_num [obstructionLabels]
  have h := Nat.primeFactors_prod obstruction_labels_are_prime
  rwa [hprod] at h

/-- The pairwise assertions above cover every actual prime factor of the
    non-Carmichael obstruction. -/
theorem obstruction_signature_injective :
    Set.InjOn (signature 10) (↑obstructionLabels : Set ℕ) := by
  intro p hp q hq heq
  simp only [Finset.mem_coe, obstructionLabels, Finset.mem_insert,
    Finset.mem_singleton] at hp hq
  rcases obstruction_has_distinct_signatures with ⟨h12, h13, h14, h23, h24, h34⟩
  rcases hp with rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl <;>
    simp_all [eq_comm]

/-- All prime-power omission tests, the global congruence failure, and
    collision-free support hold for the same explicit integer. -/
theorem obstruction_complete :
    ¬ IsCarmichael 2963068109329 ∧
    Squarefree 2963068109329 ∧
    Nat.Coprime 2963068109329 (ArithmeticFunction.carmichael 2963068109329) ∧
    Set.InjOn (signature 10) (↑(2963068109329 : ℕ).primeFactors : Set ℕ) ∧
    ∀ q e : ℕ, q.Prime → 0 < e →
      q ^ e ∣ ArithmeticFunction.carmichael 2963068109329 →
      (omissions (2963068109329 : ℕ).primeFactors (q ^ e)).card ≠ 1 := by
  refine ⟨explicit_obstruction_not_carmichael, explicit_obstruction_arithmetic.1, ?_, ?_, ?_⟩
  · rw [explicit_obstruction_arithmetic.2.1]
    exact explicit_obstruction_arithmetic.2.2.1
  · rw [obstruction_prime_factors]
    exact obstruction_signature_injective
  · intro q e hq he hd
    rw [obstruction_prime_factors]
    exact obstruction_all_prime_power_omission_tests q e hq he hd

/-- The genuine Carmichael example's prime support. -/
def actualLabels : Finset ℕ := {7, 23, 41}

theorem actual_labels_are_prime : ∀ p ∈ actualLabels, p.Prime := by
  norm_num [actualLabels]

theorem actual_6601_prime_factors : (6601 : ℕ).primeFactors = actualLabels := by
  have hprod : ∏ p ∈ actualLabels, p = 6601 := by norm_num [actualLabels]
  have h := Nat.primeFactors_prod actual_labels_are_prime
  rwa [hprod] at h

theorem actual_6601_signature_injective :
    Set.InjOn (signature 3) (↑(6601 : ℕ).primeFactors : Set ℕ) := by
  rw [actual_6601_prime_factors]
  intro p hp q hq heq
  simp only [Finset.mem_coe, actualLabels, Finset.mem_insert,
    Finset.mem_singleton] at hp hq
  rcases actual_6601_has_distinct_signatures with ⟨h12, h13, h23⟩
  rcases hp with rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl <;>
    simp_all [eq_comm]

/-- A genuine Carmichael number already lies in the collision-free class. -/
theorem actual_collision_free_example :
    IsCarmichael 6601 ∧
    Set.InjOn (signature 3) (↑(6601 : ℕ).primeFactors : Set ℕ) :=
  ⟨actual_carmichael_6601, actual_6601_signature_injective⟩




/-- The analogous direct construction for four distinct prime factors. -/
theorem four_primes_carmichael {p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpq : p.Coprime q) (hpqr : (p * q).Coprime r)
    (hpqrs : (p * q * r).Coprime s)
    (hcomp : ¬ (p * q * r * s).Prime)
    (hpd : p - 1 ∣ p * q * r * s - 1) (hqd : q - 1 ∣ p * q * r * s - 1)
    (hrd : r - 1 ∣ p * q * r * s - 1) (hsd : s - 1 ∣ p * q * r * s - 1) :
    IsCarmichael (p * q * r * s) := by
  have hn : 1 < p * q * r * s := by
    calc
      1 < p := hp.one_lt
      _ ≤ p * q := Nat.le_mul_of_pos_right _ hq.pos
      _ ≤ p * q * r := Nat.le_mul_of_pos_right _ hr.pos
      _ ≤ p * q * r * s := Nat.le_mul_of_pos_right _ hs.pos
  intro b hb hc
  refine ⟨?_, hcomp, hn⟩
  apply (Nat.probablePrime_iff_modEq _ hb).mpr
  have hlocal (u : ℕ) (hu : u.Prime) (hud : u ∣ p * q * r * s)
      (hud' : u - 1 ∣ p * q * r * s - 1) : b ^ (p * q * r * s - 1) ≡ 1 [MOD u] := by
    obtain ⟨k, hk⟩ := hud'
    have hcop : b.Coprime u := hc.symm.coprime_dvd_right hud
    have hmod := (Nat.ModEq.pow_card_sub_one_eq_one hu hcop).pow k
    simp only [← pow_mul, one_pow] at hmod
    simpa only [hk] using hmod
  have h1 : b ^ (p * q * r * s - 1) ≡ 1 [MOD p] :=
    hlocal p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p q) r) s) hpd
  have h2 : b ^ (p * q * r * s - 1) ≡ 1 [MOD q] :=
    hlocal q hq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left q p) r) s) hqd
  have h3 : b ^ (p * q * r * s - 1) ≡ 1 [MOD r] :=
    hlocal r hr (dvd_mul_of_dvd_left (dvd_mul_left r (p * q)) s) hrd
  have h4 : b ^ (p * q * r * s - 1) ≡ 1 [MOD s] :=
    hlocal s hs (dvd_mul_left s (p * q * r)) hsd
  exact (Nat.modEq_and_modEq_iff_modEq_mul hpqrs).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul hpqr).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨h1, h2⟩, h3⟩, h4⟩

/-- A concrete Carmichael number with four distinct, heavily overlapping
    large-shift signatures. -/
theorem shared_carmichael : IsCarmichael 23729234761 := by
  have hc : ¬ Nat.Prime (67 * 331 * 463 * 2311) :=
    Nat.not_prime_mul (by norm_num) (by norm_num)
  have h := four_primes_carmichael (p := 67) (q := 331) (r := 463) (s := 2311)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hc
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- The exact Carmichael-function value of the shared-support example. -/
theorem shared_lambda : ArithmeticFunction.carmichael 23729234761 = 2310 := by
  have hmul : (67 * 331 * 463 * 2311 : ℕ) = 23729234761 := by norm_num
  have hlam : ArithmeticFunction.carmichael (67 * 331 * 463 * 2311 : ℕ) = 2310 := by
    rw [ArithmeticFunction.carmichael_mul (by norm_num : (67 * 331 * 463).Coprime 2311),
      ArithmeticFunction.carmichael_mul (by norm_num : (67 * 331).Coprime 463),
      ArithmeticFunction.carmichael_mul (by norm_num : (67 : ℕ).Coprime 331),
      lambda_prime (by norm_num : Nat.Prime 67),
      lambda_prime (by norm_num : Nat.Prime 331),
      lambda_prime (by norm_num : Nat.Prime 463),
      lambda_prime (by norm_num : Nat.Prime 2311)]
    norm_num
  rwa [hmul] at hlam

def sharedLabels : Finset ℕ := {67, 331, 463, 2311}

theorem shared_labels_are_prime : ∀ p ∈ sharedLabels, p.Prime := by
  norm_num [sharedLabels]

theorem shared_prime_factors : (23729234761 : ℕ).primeFactors = sharedLabels := by
  have hprod : ∏ p ∈ sharedLabels, p = 23729234761 := by norm_num [sharedLabels]
  have h := Nat.primeFactors_prod shared_labels_are_prime
  rwa [hprod] at h

theorem shared_signatures_distinct :
    signature 3 67 ≠ signature 3 331 ∧
    signature 3 67 ≠ signature 3 463 ∧
    signature 3 67 ≠ signature 3 2311 ∧
    signature 3 331 ≠ signature 3 463 ∧
    signature 3 331 ≠ signature 3 2311 ∧
    signature 3 463 ≠ signature 3 2311 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (different_signature_of_witness (q := 5) (p := 331) (r := 67)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).symm
  · exact (different_signature_of_witness (q := 7) (p := 463) (r := 67)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).symm
  · exact (different_signature_of_witness (q := 5) (p := 2311) (r := 67)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).symm
  · exact different_signature_of_witness (q := 5) (p := 331) (r := 463)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact (different_signature_of_witness (q := 7) (p := 2311) (r := 331)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).symm
  · exact (different_signature_of_witness (q := 5) (p := 2311) (r := 463)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).symm

theorem shared_signatures_injective :
    Set.InjOn (signature 3) (↑(23729234761 : ℕ).primeFactors : Set ℕ) := by
  rw [shared_prime_factors]
  intro p hp q hq heq
  simp only [Finset.mem_coe, sharedLabels, Finset.mem_insert,
    Finset.mem_singleton] at hp hq
  rcases shared_signatures_distinct with ⟨h12, h13, h14, h23, h24, h34⟩
  rcases hp with rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl <;>
    simp_all [eq_comm]

/-- Every large prime occurring in a shift occurs in at least two shifts.
    This is a genuinely Carmichael example, not merely a relaxed candidate. -/
theorem shared_no_private_large_prime (q : ℕ) (hq : q.Prime) (hz : 3 < q)
    (hany : ∃ p ∈ (23729234761 : ℕ).primeFactors, q ∣ p - 1) :
    ∃ p ∈ (23729234761 : ℕ).primeFactors,
      ∃ r ∈ (23729234761 : ℕ).primeFactors, p ≠ r ∧ q ∣ p - 1 ∧ q ∣ r - 1 := by
  obtain ⟨p, hp, hqp⟩ := hany
  have hpdiv : p - 1 ∣ 2310 := by
    rw [shared_prime_factors] at hp
    simp only [sharedLabels, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num
  have hqdiv : q ∣ 2310 := hqp.trans hpdiv
  have hfprime : ∀ t ∈ ({2, 3, 5, 7, 11} : Finset ℕ), t.Prime := by norm_num
  have hfprod : ∏ t ∈ ({2, 3, 5, 7, 11} : Finset ℕ), t = 2310 := by norm_num
  have hfactors : (2310 : ℕ).primeFactors = {2, 3, 5, 7, 11} := by
    have hh := Nat.primeFactors_prod hfprime
    rwa [hfprod] at hh
  have hmem : q ∈ (2310 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hqdiv, by norm_num⟩
  rw [hfactors] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · refine ⟨331, ?_, 2311, ?_, by norm_num, by norm_num, by norm_num⟩ <;>
      norm_num [shared_prime_factors, sharedLabels]
  · refine ⟨463, ?_, 2311, ?_, by norm_num, by norm_num, by norm_num⟩ <;>
      norm_num [shared_prime_factors, sharedLabels]
  · refine ⟨67, ?_, 331, ?_, by norm_num, by norm_num, by norm_num⟩ <;>
      norm_num [shared_prime_factors, sharedLabels]

theorem shared_overlap_example :
    IsCarmichael 23729234761 ∧
    ArithmeticFunction.carmichael 23729234761 = 2310 ∧
    Set.InjOn (signature 3) (↑(23729234761 : ℕ).primeFactors : Set ℕ) ∧
    ∀ q : ℕ, q.Prime → 3 < q →
      (∃ p ∈ (23729234761 : ℕ).primeFactors, q ∣ p - 1) →
      ∃ p ∈ (23729234761 : ℕ).primeFactors,
        ∃ r ∈ (23729234761 : ℕ).primeFactors, p ≠ r ∧ q ∣ p - 1 ∧ q ∣ r - 1 :=
  ⟨shared_carmichael, shared_lambda, shared_signatures_injective, shared_no_private_large_prime⟩

/- The two explicit CRT-spoiler primes are genuinely prime. -/
set_option maxRecDepth 16384 in
theorem spoiler_large_primes : Nat.Prime 493627 ∧ Nat.Prime 9909562027 := by
  constructor <;> norm_num

set_option maxRecDepth 16384 in
theorem spoiler_arithmetic :
    Squarefree 118431190368908403019 ∧
    ArithmeticFunction.carmichael 118431190368908403019 = 582335412457890 ∧
    Nat.Coprime 118431190368908403019 582335412457890 ∧
    2 ∣ 118431190368908403019 - 1 ∧ 5 ∣ 582335412457890 ∧
    ¬ (5 ∣ 118431190368908403019 - 1) := by
  have hmul : (11 * 31 * 71 * 493627 * 9909562027 : ℕ) = 118431190368908403019 := by norm_num
  have hsquare : Squarefree (11 * 31 * 71 * 493627 * 9909562027 : ℕ) := by
    rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff,
      Nat.squarefree_mul_iff]
    refine ⟨by norm_num, ⟨by norm_num, ⟨by norm_num, ⟨by norm_num, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    all_goals first | exact spoiler_large_primes.1.prime.squarefree |
      exact spoiler_large_primes.2.prime.squarefree |
      exact (by norm_num : Nat.Prime _).prime.squarefree
  have hlam : ArithmeticFunction.carmichael (11 * 31 * 71 * 493627 * 9909562027 : ℕ) =
      582335412457890 := by
    rw [ArithmeticFunction.carmichael_mul
        (by norm_num : (11 * 31 * 71 * 493627).Coprime 9909562027),
      ArithmeticFunction.carmichael_mul (by norm_num : (11 * 31 * 71).Coprime 493627),
      ArithmeticFunction.carmichael_mul (by norm_num : (11 * 31).Coprime 71),
      ArithmeticFunction.carmichael_mul (by norm_num : (11 : ℕ).Coprime 31),
      lambda_prime (by norm_num : Nat.Prime 11),
      lambda_prime (by norm_num : Nat.Prime 31),
      lambda_prime (by norm_num : Nat.Prime 71),
      lambda_prime spoiler_large_primes.1,
      lambda_prime spoiler_large_primes.2]
    norm_num
  refine ⟨hmul ▸ hsquare, hmul ▸ hlam, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The finite CRT residues and the exact 2-part of the common lambda. -/
theorem spoiler_congruences :
    493627 % 420 = 127 ∧ 9909562027 % 420 = 127 ∧
    493627 % 73 = 1 ∧ 9909562027 % 73 = 2 ∧
    118431190368908403019 % 5 = 4 ∧
    2 ∣ 582335412457890 ∧ ¬ (4 ∣ 582335412457890) := by
  norm_num

theorem spoiler_not_carmichael : ¬ IsCarmichael 118431190368908403019 := by
  intro h
  have hlam := carmichael_exponent_dvd h
  rw [spoiler_arithmetic.2.1] at hlam
  exact spoiler_arithmetic.2.2.2.2.2 (spoiler_arithmetic.2.2.2.2.1.trans hlam)


def spoilerOld : Finset ℕ := {11, 31, 71}

def spoilerNew : Finset ℕ := {11, 31, 71, 493627, 9909562027}

theorem spoiler_old_omissions (m : ℕ) : (omissions spoilerOld m).card ≠ 1 := by
  by_cases hm : m ∣ 10
  · have h30 : m ∣ 30 := hm.trans (by norm_num)
    have h70 : m ∣ 70 := hm.trans (by norm_num)
    have he : omissions spoilerOld m = ∅ := by
      simp [omissions, spoilerOld, hm, h30, h70]
    rw [he]
    norm_num
  · have hh := two_anchor_omissions (q := m) (a := 10) (b := 30) (c := 70)
      (M := 10) (by norm_num) (by norm_num) (by norm_num) hm
    have hget : ∀ a b, a ∈ spoilerOld → b ∈ spoilerOld → a ≠ b →
        ¬m ∣ a - 1 → ¬m ∣ b - 1 → (omissions spoilerOld m).card ≠ 1 := by
      intro a b ha hb hab hma hmb
      have ha' : a ∈ omissions spoilerOld m := Finset.mem_filter.mpr ⟨ha, hma⟩
      have hb' : b ∈ omissions spoilerOld m := Finset.mem_filter.mpr ⟨hb, hmb⟩
      have hh := Finset.one_lt_card.mpr ⟨a, ha', b, hb', hab⟩
      omega
    rcases hh with h | h | h
    · apply hget 11 31 (by norm_num [spoilerOld]) (by norm_num [spoilerOld]) (by norm_num)
      · simpa using h.1
      · simpa using h.2
    · apply hget 11 71 (by norm_num [spoilerOld]) (by norm_num [spoilerOld]) (by norm_num)
      · simpa using h.1
      · simpa using h.2
    · apply hget 31 71 (by norm_num [spoilerOld]) (by norm_num [spoilerOld]) (by norm_num)
      · simpa using h.1
      · simpa using h.2

theorem spoiler_new_omissions (m : ℕ) : (omissions spoilerNew m).card ≠ 1 := by
  have hcover : ∀ p ∈ spoilerOld, p - 1 ∣ 210 := by
    intro p hp
    simp only [spoilerOld, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have hmodeq : 493627 ≡ 9909562027 [MOD 210] := by norm_num [Nat.ModEq]
  have hh := pair_extension_preserves_omissions spoilerOld 493627 9909562027 m 210
    (by norm_num [spoilerOld]) (by norm_num) hcover
    (fun _ ↦ spoiler_old_omissions m)
    (fun hm ↦ same_divisibility_of_modeq (by norm_num) (by norm_num) hm hmodeq)
  have heq : insert 493627 (insert 9909562027 spoilerOld) = spoilerNew := by
    ext p
    simp [spoilerOld, spoilerNew, or_comm, or_left_comm, or_assoc]
  rwa [heq] at hh


theorem spoiler_labels_are_prime : ∀ p ∈ spoilerNew, p.Prime := by
  intro p hp
  simp only [spoilerNew, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact spoiler_large_primes.1
  · exact spoiler_large_primes.2

theorem spoiler_prime_factors : (118431190368908403019 : ℕ).primeFactors = spoilerNew := by
  have hprod : ∏ p ∈ spoilerNew, p = 118431190368908403019 := by norm_num [spoilerNew]
  have hh := Nat.primeFactors_prod spoiler_labels_are_prime
  rwa [hprod] at hh

theorem spoiler_signatures_distinct :
    signature 2 11 ≠ signature 2 31 ∧
    signature 2 11 ≠ signature 2 71 ∧
    signature 2 11 ≠ signature 2 493627 ∧
    signature 2 11 ≠ signature 2 9909562027 ∧
    signature 2 31 ≠ signature 2 71 ∧
    signature 2 31 ≠ signature 2 493627 ∧
    signature 2 31 ≠ signature 2 9909562027 ∧
    signature 2 71 ≠ signature 2 493627 ∧
    signature 2 71 ≠ signature 2 9909562027 ∧
    signature 2 493627 ≠ signature 2 9909562027 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (different_signature_of_witness (q := 3) (p := 31) (r := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).symm
  · exact (different_signature_of_witness (q := 7) (p := 71) (r := 11)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).symm
  · exact different_signature_of_witness (q := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 5) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact different_signature_of_witness (q := 23) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem spoiler_signature_injective :
    Set.InjOn (signature 2) (↑(118431190368908403019 : ℕ).primeFactors : Set ℕ) := by
  rw [spoiler_prime_factors]
  intro p hp q hq heq
  simp only [Finset.mem_coe, spoilerNew, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases spoiler_signatures_distinct with ⟨h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [eq_comm]

/-- An explicit five-prime non-Carmichael obstruction produced by the
    two-spoiler mechanism.  It passes every modulus omission test, has
    distinct signatures, is coprime to its exact lambda, and passes q = 2. -/
theorem concrete_two_spoiler_obstruction :
    ¬ IsCarmichael 118431190368908403019 ∧
    Squarefree 118431190368908403019 ∧
    ArithmeticFunction.carmichael 118431190368908403019 = 582335412457890 ∧
    Nat.Coprime 118431190368908403019
      (ArithmeticFunction.carmichael 118431190368908403019) ∧
    2 ∣ 118431190368908403019 - 1 ∧
    Set.InjOn (signature 2) (↑(118431190368908403019 : ℕ).primeFactors : Set ℕ) ∧
    ∀ m : ℕ, (omissions (118431190368908403019 : ℕ).primeFactors m).card ≠ 1 := by
  refine ⟨spoiler_not_carmichael, spoiler_arithmetic.1, spoiler_arithmetic.2.1, ?_,
    spoiler_arithmetic.2.2.2.1, spoiler_signature_injective, ?_⟩
  · rw [spoiler_arithmetic.2.1]
    exact spoiler_arithmetic.2.2.1
  · intro m
    rw [spoiler_prime_factors]
    exact spoiler_new_omissions m


#print axioms fixed_power_gap_refutes_limit
#print axioms fixed_power_gap_iff_nonconvergence
#print axioms standalone_counting_ge_one
#print axioms standalone_counting_le_self
#print axioms standalone_fixed_gap_iff
#print axioms standalone_disproof_of_fixed_gap
#print axioms signature_small_card_bound
#print axioms signature_card_le_one_of_square_bound
#print axioms singleton_signature_korselt
#print axioms four_primes_carmichael
#print axioms shared_overlap_example
#print axioms mem_signature_iff
#print axioms large_prime_dvd_shiftGcd
#print axioms reduced_shift_support
#print axioms prime_dvd_label_product_iff
#print axioms multiplier_label_iff
#print axioms multiplier_signatures_different
#print axioms covered_label_lcm
#print axioms covered_multiplier_lcm
#print axioms pair_extension_preserves_omissions
#print axioms same_divisibility_of_modeq
#print axioms signature_multiplicity_card_bound
#print axioms signatures_subset_cover
#print axioms bounded_signature_multiplicity_korselt
#print axioms actual_collision_free_example
#print axioms obstruction_complete
#print axioms concrete_two_spoiler_obstruction
#print axioms spoiler_congruences

end ShiftSignature1057
