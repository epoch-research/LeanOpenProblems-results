import Submission.E126LaminarBlocks
import Submission.E126BlockCompression

/-! Generic signed-laminar compression and the balanced-annulus bound.
All conclusions are obtained from finite sums and finite block tests. -/
namespace E126Architecture
open Finset Interfaces

/-- The finite-set version of the Gram quadratic identity. -/
lemma block_gram_quadratic {I A : Type*} [Fintype A]
    (s : Finset I) (w : A → ℝ) (v : A → I → ℝ) (σ : I → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, σ i * σ j * gram w v i j) =
      ∑ a, w a * (∑ i ∈ s, σ i * v a i)^2 := by
  simp only [gram, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

namespace Interfaces.SignedLaminarFamily
variable {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
variable (G : SignedLaminarFamily I P)

lemma largeMass_nonneg (b : ℕ) : 0 ≤ G.largeMass b := by
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro c hc
  split_ifs
  · exact mul_nonneg (G.weight_nonneg p) (by positivity)
  · rfl

lemma Z_eq_gram : G.Z = gram (fun a : (p : P) × Fin (G.count p) ↦ G.weight a.1)
    (fun a ↦ G.signed a.1 a.2) := by
  funext i j
  simp [Z, primeGram, gram, Fintype.sum_sigma]

lemma Z_diag_nonneg (i : I) : 0 ≤ G.Z i i := by
  rw [G.Z_eq_gram]
  exact gram_diag_nonneg (fun a : (p : P) × Fin (G.count p) ↦ G.weight a.1)
    (fun a ↦ G.signed a.1 a.2) (fun a ↦ G.weight_nonneg a.1) i

lemma Z_abs_le (R : ℝ) (hR : 0 ≤ R) (hdiag : ∀ i, G.Z i i ≤ R) (i j : I) :
    |G.Z i j| ≤ R := by
  rw [G.Z_eq_gram] at hdiag ⊢
  exact gram_entry_abs_le (fun a : (p : P) × Fin (G.count p) ↦ G.weight a.1)
    (fun a ↦ G.signed a.1 a.2) (fun a ↦ G.weight_nonneg a.1) R hR hdiag i j

lemma Z_sum_nonneg : 0 ≤ ∑ i, ∑ j, G.Z i j := by
  rw [G.Z_eq_gram]
  simpa using gram_quadratic_nonneg (fun a : (p : P) × Fin (G.count p) ↦ G.weight a.1)
    (fun a ↦ G.signed a.1 a.2) (fun a ↦ G.weight_nonneg a.1) (fun _ ↦ 1)

lemma primeGram_cross_nonneg (p q : P) : 0 ≤ frob (G.primeGram p) (G.primeGram q) :=
  frob_gram_nonneg (fun _ ↦ G.weight p) (G.signed p)
    (fun _ ↦ G.weight q) (G.signed q) (fun _ ↦ G.weight_nonneg p) (fun _ ↦ G.weight_nonneg q)

lemma signed_sq (p : P) (c : Fin (G.count p)) (i : I) :
    G.signed p c i ^ 2 = if i ∈ G.carrier p c then 1 else 0 := by
  by_cases hi : i ∈ G.carrier p c <;> simp [signed, hi, signReal_sq]

lemma sign_mul_signed (p : P) (c : Fin (G.count p)) (i : I) :
    signReal (G.sign p i) * G.signed p c i = if i ∈ G.carrier p c then 1 else 0 := by
  by_cases hi : i ∈ G.carrier p c
  · simpa [signed, hi, pow_two] using signReal_sq (G.sign p i)
  · simp [signed, hi]

lemma primeGram_diag (p : P) (i : I) :
    G.primeGram p i i = ∑ c, if i ∈ G.carrier p c then G.weight p else 0 := by
  unfold primeGram
  simp_rw [mul_assoc, ← pow_two, G.signed_sq, mul_ite, mul_one, mul_zero]

lemma sum_diag_eq_totalMass : (∑ i, G.Z i i) = G.totalMass := by
  unfold Z totalMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp_rw [G.primeGram_diag]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  simp [mul_comm]

lemma totalMass_le (R : ℝ) (hdiag : ∀ i, G.Z i i ≤ R) :
    G.totalMass ≤ (Fintype.card I : ℝ) * R := by
  rw [← G.sum_diag_eq_totalMass]
  simpa using Finset.sum_le_sum (s := (univ : Finset I)) (fun i _ ↦ hdiag i)

/-- The nonpositive off-diagonal Gram energy bound, with an arbitrary diagonal cap. -/
theorem energy_le (R : ℝ) (hR : 0 ≤ R)
    (hoff : ∀ i j, i ≠ j → G.Z i j ≤ 0) (hdiag : ∀ i, G.Z i i ≤ R) :
    energy G.Z ≤ 2 * (Fintype.card I : ℝ) * R^2 := by
  have he := negative_offdiag_energy G.Z R hR
    (fun i ↦ ⟨G.Z_diag_nonneg i, hdiag i⟩)
    (fun i j hij ↦ ⟨(abs_le.mp (G.Z_abs_le R hR hdiag i j)).1, hoff i j hij⟩)
    G.Z_sum_nonneg
  have ht : (∑ i, G.Z i i) ≤ (Fintype.card I : ℝ) * R := by
    simpa only [G.sum_diag_eq_totalMass] using G.totalMass_le R hdiag
  calc
    energy G.Z ≤ 2 * R * ∑ i, G.Z i i := he
    _ ≤ 2 * R * ((Fintype.card I : ℝ) * R) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring

/-- A simultaneous interval ordering is chosen independently for each prime. -/
noncomputable def intervalOrder (p : P) : IntervalOrder (univ.image (G.carrier p)) :=
  Classical.choice (laminar_intervalOrder _ (G.laminar p))

noncomputable def block (b : ℕ) (p : P) : I → Fin (Fintype.card I / b + 1) :=
  orderedBlock (G.intervalOrder p).enumerate b

/-- The same-prime signs cancel, leaving the squared unsigned intersection cardinality. -/
lemma blockTest_eq {B : Type*} [Fintype B] [DecidableEq B]
    (p : P) (f : I → B) (t : B) :
    blockTest f (G.primeGram p) (fun i ↦ signReal (G.sign p i)) t =
      ∑ c, G.weight p *
        (((G.carrier p c).filter (fun i ↦ f i = t)).card : ℝ)^2 /
        ((univ.filter (fun i ↦ f i = t)).card : ℝ) := by
  classical
  unfold blockTest
  change (∑ i ∈ univ.filter (fun i ↦ f i = t), ∑ j ∈ univ.filter (fun i ↦ f i = t),
    signReal (G.sign p i) * signReal (G.sign p j) *
      gram (fun _ : Fin (G.count p) ↦ G.weight p) (G.signed p) i j) / _ = _
  rw [block_gram_quadratic, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c hc
  simp_rw [G.sign_mul_signed]
  rw [Finset.sum_boole]
  have hfilter : (univ.filter (fun i ↦ f i = t)).filter (fun i ↦ i ∈ G.carrier p c) =
      (G.carrier p c).filter (fun i ↦ f i = t) := by
    ext i; simp [and_comm]
  rw [hfilter]

/-- Large threshold occurrences, including repeated carriers, are captured with their weights. -/
theorem block_capture {b : ℕ} (hb : 0 < b) :
    G.largeMass b / 2 ≤
      ∑ p, ∑ t, blockTest (G.block b p) (G.primeGram p) (fun i ↦ signReal (G.sign p i)) t := by
  classical
  simp_rw [G.blockTest_eq]
  conv_rhs => arg 2; ext p; rw [Finset.sum_comm]
  unfold largeMass
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro c hc
  by_cases hlarge : 4 * b < (G.carrier p c).card
  · rw [if_pos hlarge]
    obtain ⟨l, u, hlu, hun, hs⟩ := (G.intervalOrder p).endpoints (G.carrier p c) (mem_image_of_mem _ (mem_univ c))
    have h := mul_le_mul_of_nonneg_left
      (interval_block_capture_half (G.intervalOrder p).enumerate hb (G.carrier p c) hlu hun hs hlarge)
      (G.weight_nonneg p)
    simp only [Finset.mul_sum] at h
    dsimp only [block]
    convert h using 1
    · ring
    · apply Finset.sum_congr rfl
      intro t ht
      ring_nf
      congr 3
  · rw [if_neg hlarge, zero_div]
    apply Finset.sum_nonneg
    intro t ht
    exact div_nonneg (mul_nonneg (G.weight_nonneg p) (sq_nonneg _)) (by positivity)

/-- Squared compression, retaining the single factor of the number of primes. -/
theorem largeMass_compression {b : ℕ} (hb : 0 < b) (hbn : b ≤ Fintype.card I)
    (R : ℝ) (hR : 0 ≤ R) (hoff : ∀ i j, i ≠ j → G.Z i j ≤ 0)
    (hdiag : ∀ i, G.Z i i ≤ R) :
    (b : ℝ) * G.largeMass b ^ 2 ≤
      16 * (Fintype.card P : ℝ) * (Fintype.card I : ℝ)^2 * R^2 := by
  classical
  have ht : G.largeMass b ^ 2 ≤
      4 * (Fintype.card P : ℝ) * (Fintype.card I / b + 1 : ℕ) * energy G.Z := by
    rw [show G.Z = (fun i j ↦ ∑ p, G.primeGram p i j) from rfl]
    simpa only [Fintype.card_fin] using
      compression_from_block_tests G.primeGram (G.block b) (fun p i ↦ signReal (G.sign p i))
        (fun p i ↦ signReal_sq (G.sign p i)) G.primeGram_cross_nonneg
        (G.largeMass b) (G.largeMass_nonneg b) (G.block_capture hb)
  exact scaled_compression b (Fintype.card P) (Fintype.card I / b + 1 : ℕ) (Fintype.card I)
    (G.largeMass b) (energy G.Z) R (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast block_count_bound hbn) (G.energy_le R hR hoff hdiag) ht

lemma side_card_add (p : P) (c : Fin (G.count p)) :
    (((G.carrier p c).filter (fun i ↦ G.sign p i = true)).card : ℝ) +
      (((G.carrier p c).filter (fun i ↦ G.sign p i = false)).card : ℝ) =
        ((G.carrier p c).card : ℝ) := by
  have h := Finset.card_filter_add_card_filter_not (s := G.carrier p c) (fun i ↦ G.sign p i = true)
  simp only [Bool.not_eq_true] at h
  exact_mod_cast h

/-- The biclique estimate, before imposing a diagonal cap. -/
theorem oppositeMass_le_totalMass (b : ℕ) :
    G.oppositeMass ≤ (b : ℝ) * G.totalMass + (Fintype.card I : ℝ) / 4 * G.largeMass b := by
  classical
  let n : ℝ := Fintype.card I
  have hpoint (p : P) (c : Fin (G.count p)) :
      G.weight p * (((G.carrier p c).filter (fun i ↦ G.sign p i = true)).card : ℝ) *
          (((G.carrier p c).filter (fun i ↦ G.sign p i = false)).card : ℝ) ≤
      (b : ℝ) * (G.weight p * (G.carrier p c).card) + n / 4 *
        (if 4 * b < (G.carrier p c).card then G.weight p * (G.carrier p c).card else 0) := by
    let l : ℝ := ((G.carrier p c).filter (fun i ↦ G.sign p i = true)).card
    let r : ℝ := ((G.carrier p c).filter (fun i ↦ G.sign p i = false)).card
    have hl : 0 ≤ l := by dsimp [l]; positivity
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hs : l + r = (G.carrier p c).card := G.side_card_add p c
    have hn : l + r ≤ n := by rw [hs]; dsimp [n]; exact_mod_cast (G.carrier p c).card_le_univ
    have hb0 : 0 ≤ (b : ℝ) * (G.weight p * (G.carrier p c).card) := by
      exact mul_nonneg (by positivity) (mul_nonneg (G.weight_nonneg p) (by positivity))
    by_cases hlarge : 4 * b < (G.carrier p c).card
    · rw [if_pos hlarge]
      have hm := mul_le_mul_of_nonneg_left (biclique_large l r n hl hr hn) (G.weight_nonneg p)
      rw [hs] at hm
      change G.weight p * l * r ≤ _
      nlinarith only [hm, hb0]
    · rw [if_neg hlarge, mul_zero, add_zero]
      have hsmall : l + r ≤ 4 * (b : ℝ) := by
        rw [hs]; exact_mod_cast (Nat.le_of_not_gt hlarge)
      have hm := mul_le_mul_of_nonneg_left (biclique_small l r b hl hr hsmall) (G.weight_nonneg p)
      rw [hs] at hm
      change G.weight p * l * r ≤ _
      nlinarith only [hm]
  calc
    G.oppositeMass ≤ ∑ p, ∑ c, ((b : ℝ) * (G.weight p * (G.carrier p c).card) + n / 4 *
        (if 4 * b < (G.carrier p c).card then G.weight p * (G.carrier p c).card else 0)) :=
      Finset.sum_le_sum (fun p _ ↦ Finset.sum_le_sum (fun c _ ↦ hpoint p c))
    _ = _ := by simp only [totalMass, largeMass, n, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Small components cost `b` times total diagonal mass; large ones cost `n/4` times large mass. -/
theorem oppositeMass_le (b : ℕ) (R : ℝ) (hdiag : ∀ i, G.Z i i ≤ R) :
    G.oppositeMass ≤ (b : ℝ) * (Fintype.card I : ℝ) * R +
      (Fintype.card I : ℝ) / 4 * G.largeMass b := by
  calc
    G.oppositeMass ≤ (b : ℝ) * G.totalMass + (Fintype.card I : ℝ) / 4 * G.largeMass b :=
      G.oppositeMass_le_totalMass b
    _ ≤ (b : ℝ) * ((Fintype.card I : ℝ) * R) + (Fintype.card I : ℝ) / 4 * G.largeMass b :=
      add_le_add (mul_le_mul_of_nonneg_left (G.totalMass_le R hdiag) (show (0 : ℝ) ≤ b by positivity)) le_rfl
    _ = _ := by ring

/-- The complete abstract annulus bound. Here `k = Fintype.card P`; no arithmetic hypotheses
other than the signed-family certificate, diagonal cap, and mass lower bound are needed. -/
theorem annulus_bound (K : ℕ) (h : ℝ) (hK : 0 < K) (hk : 0 < Fintype.card P) (hh : 0 < h)
    (hoff : ∀ i j, i ≠ j → G.Z i j ≤ 0)
    (hdiag : ∀ i, G.Z i i ≤ (Fintype.card P : ℝ) * K * h)
    (hmass : (Fintype.card I : ℝ)^2 * h / 12 ≤ G.oppositeMass) :
    (Fintype.card I : ℝ) ≤ 13824 * (K : ℝ)^3 * (Fintype.card P : ℝ)^4 := by
  have hkR : (0 : ℝ) < Fintype.card P := by exact_mod_cast hk
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  by_cases hn : Fintype.card I = 0
  · simp only [hn, Nat.cast_zero]
    positivity
  have hnR : (0 : ℝ) < Fintype.card I := by exact_mod_cast Nat.pos_of_ne_zero hn
  let b : ℕ := 576 * K^2 * (Fintype.card P)^3
  have hb : 0 < b := by dsimp [b]; positivity
  have hbR : (b : ℝ) = 576 * (K : ℝ)^2 * (Fintype.card P : ℝ)^3 := by
    simp [b]
  by_cases hbn : b ≤ Fintype.card I
  · exact annulus_numeric (Fintype.card I) (Fintype.card P) K h G.oppositeMass
      (G.largeMass b) ((Fintype.card P : ℝ) * K * h) b
      hnR hkR hKR hh (G.largeMass_nonneg b) (by positivity) hbR le_rfl hmass
      (G.oppositeMass_le b _ hdiag) (G.largeMass_compression hb hbn _ (by positivity) hoff hdiag)
  · have hnb : (Fintype.card I : ℝ) ≤ b := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hbn))
    have hk1 : (1 : ℝ) ≤ Fintype.card P := by exact_mod_cast hk
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have hprod : (1 : ℝ) ≤ (Fintype.card P : ℝ) * K := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hK1)]
    have hb0 : (0 : ℝ) ≤ b := by positivity
    calc
      (Fintype.card I : ℝ) ≤ b := hnb
      _ ≤ 24 * b * (Fintype.card P : ℝ) * K := by
        nlinarith [mul_nonneg hb0 (show 0 ≤ (Fintype.card P : ℝ) * K - 1 by linarith)]
      _ = _ := by rw [hbR]; ring

/-- Matrix-facing interface: the matrix enters only through its unordered pair mass. -/
theorem annulus_bound_of_pair_mass (F : I → I → ℝ)
    (hpair : (∑ i, ∑ j, F i j) / 2 = G.oppositeMass)
    (K : ℕ) (h : ℝ) (hK : 0 < K) (hk : 0 < Fintype.card P) (hh : 0 < h)
    (hoff : ∀ i j, i ≠ j → G.Z i j ≤ 0)
    (hdiag : ∀ i, G.Z i i ≤ (Fintype.card P : ℝ) * K * h)
    (hmass : (Fintype.card I : ℝ)^2 * h / 12 ≤ (∑ i, ∑ j, F i j) / 2) :
    (Fintype.card I : ℝ) ≤ 13824 * (K : ℝ)^3 * (Fintype.card P : ℝ)^4 :=
  G.annulus_bound K h hK hk hh hoff hdiag (by simpa only [hpair] using hmass)

end Interfaces.SignedLaminarFamily

/-- Direct application to the shared arithmetic certificate interface. -/
theorem Interfaces.ArithmeticCertificate.annulus_bound
    {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    {F : I → I → ℝ} (A : ArithmeticCertificate (P := P) F)
    (K : ℕ) (h : ℝ) (hK : 0 < K) (hk : 0 < Fintype.card P) (hh : 0 < h)
    (hdiag : ∀ i, A.family.Z i i ≤ (Fintype.card P : ℝ) * K * h)
    (hmass : (Fintype.card I : ℝ)^2 * h / 12 ≤ (∑ i, ∑ j, F i j) / 2) :
    (Fintype.card I : ℝ) ≤ 13824 * (K : ℝ)^3 * (Fintype.card P : ℝ)^4 :=
  A.family.annulus_bound_of_pair_mass F A.pair_mass K h hK hk hh A.offdiag_nonpos hdiag hmass

end E126Architecture
