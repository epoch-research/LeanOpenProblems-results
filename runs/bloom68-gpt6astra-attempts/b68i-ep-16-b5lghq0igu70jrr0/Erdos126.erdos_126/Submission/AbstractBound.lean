import Submission.Base

/-!
# The abstract cubic bound

The argument in this file uses only the logarithmic height estimates, the
factorization support of the primitive weights and the pair sums, a uniform
lower bound for valuation defects, and the valuation gain along a star.
In particular, it is independent of the constructions of the primitive
weights and of the proof of the uniform defect estimate.
-/

open scoped BigOperators

namespace Erdos126Proof

/-- Symmetry of the height, used to choose one endpoint of a diameter. -/
lemma abstract_height_comm (a b : ℕ) : height a b = height b a := by
  simp only [height, max_comm, Nat.gcd_comm]

/-- The logarithmic height vanishes on the diagonal of the positive integers. -/
lemma abstract_log_height_self {a : ℕ} (ha : 0 < a) :
    Real.log (height a a) = 0 := by
  have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  simp [height, ha0]

/-- If all pair-sum primes are in `S`, the total weighted defect of a
nontrivial positive set is strictly negative. Numerator primes may be omitted. -/
lemma abstract_defect_log_sum_neg (C S : Finset ℕ)
    (hC : ∀ b ∈ C, 0 < b) (hcard : 2 ≤ C.card)
    (hsums : ∀ b ∈ C, ∀ c ∈ C, b ≠ c → (b + c).primeFactors ⊆ S) :
    (∑ p ∈ S, defect p C * Real.log p) < 0 := by
  classical
  have hnonempty : C.offDiag.Nonempty := by
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    exact ⟨(b, c), Finset.mem_offDiag.mpr ⟨hb, hc, hbc⟩⟩
  calc
    (∑ p ∈ S, defect p C * Real.log p) =
        ∑ z ∈ C.offDiag, ∑ p ∈ S,
          (((Nat.dist z.1 z.2).factorization p : ℝ) -
            ((z.1 + z.2).factorization p : ℝ)) * Real.log p := by
      unfold defect
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ ∑ z ∈ C.offDiag,
        (Real.log (Nat.dist z.1 z.2) - Real.log (z.1 + z.2 : ℕ)) := by
      apply Finset.sum_le_sum
      intro z hz
      rcases Finset.mem_offDiag.mp hz with ⟨hb, hc, hbc⟩
      exact log_ratio_lower_bound _ _ S (hsums z.1 hb z.2 hc hbc)
    _ < 0 := by
      have hlt : ∀ z ∈ C.offDiag,
          Real.log (Nat.dist z.1 z.2) - Real.log (z.1 + z.2 : ℕ) < 0 := by
        intro z hz
        rcases Finset.mem_offDiag.mp hz with ⟨hb, hc, hbc⟩
        have hb0 := hC z.1 hb
        have hc0 := hC z.2 hc
        have hd0 : (0 : ℝ) < Nat.dist z.1 z.2 := by
          exact_mod_cast Nat.dist_pos_of_ne hbc
        have hds : Nat.dist z.1 z.2 < z.1 + z.2 := by
          unfold Nat.dist
          omega
        have hlog : Real.log (Nat.dist z.1 z.2) < Real.log (z.1 + z.2 : ℕ) :=
          Real.log_lt_log hd0 (by exact_mod_cast hds)
        exact sub_neg.mpr hlog
      simpa only [Finset.sum_const_zero] using
        Finset.sum_lt_sum_of_nonempty hnonempty hlt

/-- A common valuation gain on every distinct pair gives the ordered quadratic
lower bound for the defect. No positivity of the level is needed here. -/
lemma abstract_defect_ge_of_pairwise (C : Finset ℕ) (p t : ℕ)
    (hpair : ∀ b ∈ C, ∀ c ∈ C, b ≠ c →
      (t : ℝ) ≤ ((Nat.dist b c).factorization p : ℝ) -
        ((b + c).factorization p : ℝ)) :
    (C.card : ℝ) * ((C.card : ℝ) - 1) * (t : ℝ) ≤ defect p C := by
  have hsq : C.card ≤ C.card * C.card := by
    by_cases hzero : C.card = 0
    · simp [hzero]
    · have hpos : 1 ≤ C.card := by omega
      nlinarith
  have hcount : (C.offDiag.card : ℝ) = (C.card : ℝ) * ((C.card : ℝ) - 1) := by
    rw [Finset.offDiag_card, Nat.cast_sub hsq, Nat.cast_mul]
    ring
  calc
    (C.card : ℝ) * ((C.card : ℝ) - 1) * (t : ℝ) =
        ∑ _z ∈ C.offDiag, (t : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcount]
    _ ≤ defect p C := by
      apply Finset.sum_le_sum
      intro z hz
      rcases Finset.mem_offDiag.mp hz with ⟨hb, hc, hbc⟩
      exact hpair z.1 hb z.2 hc hbc

/-- The global star bound: a level-`t` gain at one prime is paid for by the
uniform losses at the other `S.card - 1` primes. This also covers sets of
cardinality zero or one. -/
lemma abstract_star_bound (A S : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a)
    (hSprime : ∀ p ∈ S, p.Prime)
    (hsums : ∀ b ∈ A, ∀ c ∈ A, b ≠ c → (b + c).primeFactors ⊆ S)
    (L : ℝ) (hL : 0 ≤ L)
    (hdef : ∀ B ⊆ A, ∀ p ∈ S,
      -(B.card : ℝ) * L ≤ defect p B * Real.log p)
    (C : Finset ℕ) (hCA : C ⊆ A) (p t : ℕ) (hp : p ∈ S)
    (hpair : ∀ b ∈ C, ∀ c ∈ C, b ≠ c →
      (t : ℝ) ≤ ((Nat.dist b c).factorization p : ℝ) -
        ((b + c).factorization p : ℝ)) :
    ((C.card : ℝ) - 1) * (t : ℝ) * Real.log p ≤ ((S.card : ℝ) - 1) * L := by
  classical
  have hs : 1 ≤ S.card := Finset.one_le_card.mpr ⟨p, hp⟩
  have hsR : (1 : ℝ) ≤ S.card := by exact_mod_cast hs
  have hpLog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by
    exact_mod_cast (hSprime p hp).one_lt.le)
  by_cases hcard : 2 ≤ C.card
  · have hm : (0 : ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
    have hneg := abstract_defect_log_sum_neg C S
      (fun b hb => hA b (hCA hb)) hcard
      (fun b hb c hc hbc => hsums b (hCA hb) c (hCA hc) hbc)
    have hmain := mul_le_mul_of_nonneg_right
      (abstract_defect_ge_of_pairwise C p t hpair) hpLog
    have herase : ((S.erase p).card : ℝ) = (S.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hp, Nat.cast_sub hs, Nat.cast_one]
    have hrest : ((S.card : ℝ) - 1) * (-(C.card : ℝ) * L) ≤
        ∑ q ∈ S.erase p, defect q C * Real.log q := by
      have hh := Finset.sum_le_sum (s := S.erase p)
        (fun q hq => hdef C hCA q (Finset.mem_of_mem_erase hq))
      simpa only [Finset.sum_const, nsmul_eq_mul, herase] using hh
    rw [← Finset.sum_erase_add _ _ hp] at hneg
    have hmul : (C.card : ℝ) * (((C.card : ℝ) - 1) * (t : ℝ) * Real.log p) <
        (C.card : ℝ) * (((S.card : ℝ) - 1) * L) := by
      nlinarith only [hmain, hrest, hneg]
    exact ((mul_lt_mul_iff_right₀ hm).mp hmul).le
  · have hm : (C.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : C.card ≤ 1)
    have hleft : ((C.card : ℝ) - 1) * (t : ℝ) * Real.log p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (Nat.cast_nonneg t)) hpLog
    exact hleft.trans (mul_nonneg (sub_nonneg.mpr hsR) hL)

/-- One endpoint of a logarithmic diameter is far from at least half the set.
The chosen far set never contains its anchor. -/
lemma abstract_large_far_set (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a)
    (D : ℝ) (hD : 0 < D) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hxy : D ≤ Real.log (height x y)) :
    ∃ a ∈ A, ∃ B : Finset ℕ, B ⊆ A ∧ A.card ≤ 2 * B.card ∧
      ∀ b ∈ B, a ≠ b ∧ D / 2 ≤ Real.log (height a b) := by
  classical
  let Bx := A.filter (fun b => D / 2 ≤ Real.log (height x b))
  let By := A.filter (fun b => D / 2 ≤ Real.log (height y b))
  have hcover : A ⊆ Bx ∪ By := by
    intro b hb
    have htri := log_height_triangle (a := x) (b := b) (c := y) (hA x hx) (hA b hb)
    rw [abstract_height_comm b y] at htri
    by_cases hxb : D / 2 ≤ Real.log (height x b)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hb, hxb⟩))
    · have hyb : D / 2 ≤ Real.log (height y b) := by linarith
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hb, hyb⟩))
  have hcount : A.card ≤ Bx.card + By.card :=
    (Finset.card_le_card hcover).trans (Finset.card_union_le Bx By)
  have hfar (a : ℕ) : ∀ b ∈ A.filter (fun b => D / 2 ≤ Real.log (height a b)),
      a ≠ b ∧ D / 2 ≤ Real.log (height a b) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbA, hbD⟩
    refine ⟨?_, hbD⟩
    intro heq
    subst b
    rw [abstract_log_height_self (hA a hbA)] at hbD
    linarith
  rcases le_total By.card Bx.card with hle | hle
  · exact ⟨x, hx, Bx, Finset.filter_subset _ _, by omega, hfar x⟩
  · exact ⟨y, hy, By, Finset.filter_subset _ _, by omega, hfar y⟩

/-- An exact factorization sum supplies a prime carrying at least the average
logarithmic weight. Positivity of `D` also forces `S` to be nonempty. -/
lemma abstract_heavy_prime (v : ℕ) (S : Finset ℕ) (D : ℝ) (hD : 0 < D)
    (hsupp : v.primeFactors ⊆ S) (hsize : D ≤ 4 * Real.log v) :
    ∃ p ∈ S, D ≤ 4 * (S.card : ℝ) * (v.factorization p : ℝ) * Real.log p := by
  classical
  have hsum := log_eq_sum_on_support v S hsupp
  have hS : S.Nonempty := by
    by_contra h
    have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty, Finset.sum_empty] at hsum
    linarith
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image
    (fun p => (v.factorization p : ℝ) * Real.log p) hS
  have hle : Real.log v ≤ (S.card : ℝ) * ((v.factorization p : ℝ) * Real.log p) := by
    calc
      Real.log v = ∑ q ∈ S, (v.factorization q : ℝ) * Real.log q := hsum
      _ ≤ ∑ _q ∈ S, (v.factorization p : ℝ) * Real.log p := Finset.sum_le_sum hmax
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨p, hp, by nlinarith only [hsize, hle]⟩

/-- A finite cover has a member containing at least an average share of the
covered set. Using a maximum avoids integer division or rounding. -/
lemma abstract_large_fiber_of_cover (B S : Finset ℕ) (hS : S.Nonempty)
    (P : ℕ → ℕ → Prop) [DecidableRel P] (hcover : ∀ b ∈ B, ∃ p ∈ S, P p b) :
    ∃ p ∈ S, B.card ≤ S.card * (B.filter (P p)).card := by
  classical
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun q => (B.filter (P q)).card) hS
  refine ⟨p, hp, ?_⟩
  have hsub : B ⊆ S.biUnion (fun q => B.filter (P q)) := by
    intro b hb
    obtain ⟨q, hq, hqb⟩ := hcover b hb
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hb, hqb⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul S (fun q => B.filter (P q)) _ hmax)

/-- The abstract cubic bound from primitive weights, sum-prime support, a
uniform defect lower bound, and the valuation gain along a star.

All number-theoretic input is explicit in the hypotheses. The minimum level
used in the proof is an attained valuation, so no logarithmic floors or
ceilings are required. -/
theorem abstract_cubic_bound (A S : Finset ℕ)
    (hA : ∀ a ∈ A, 0 < a) (hcard : 2 ≤ A.card)
    (hSprime : ∀ p ∈ S, p.Prime)
    (w : ℕ → ℕ → ℕ)
    (hwSupp : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (w a b).primeFactors ⊆ S)
    (hwSize : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      Real.log (height a b) / 2 ≤ Real.log (w a b))
    (R : ℝ) (hR : 2 ≤ R)
    (hbound : ∀ a ∈ A, ∀ b ∈ A, height a b ≤ R)
    (hatt : ∃ x ∈ A, ∃ y ∈ A, height x y = R)
    (hdef : ∀ B ⊆ A, ∀ p ∈ S,
      -(B.card : ℝ) * Real.log (2 * R) ≤ defect p B * Real.log p)
    (hstar : ∀ a ∈ A, ∀ p ∈ S, ∀ t : ℕ, 0 < t →
      ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
      t ≤ (w a b).factorization p → t ≤ (w a c).factorization p →
      (t : ℝ) ≤ ((Nat.dist b c).factorization p : ℝ) -
        ((b + c).factorization p : ℝ))
    (hsums : ∀ b ∈ A, ∀ c ∈ A, b ≠ c → (b + c).primeFactors ⊆ S) :
    (A.card : ℝ) ≤ 16 * (S.card : ℝ) ^ 3 := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hatt
  have hRpos : 0 < R := (height_pos (hA x hx)).trans_le (hbound x hx y hy)
  have hD : 0 < Real.log R := Real.log_pos (by linarith)
  have hL : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have hLD : Real.log (2 * R) ≤ 2 * Real.log R := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hRpos.ne']
    have hlog2 : Real.log (2 : ℝ) ≤ Real.log R :=
      Real.log_le_log (by norm_num) hR
    linarith
  obtain ⟨a, ha, B, hBA, hnB, hfar⟩ :=
    abstract_large_far_set A hA (Real.log R) hD x y hx hy (by rw [hxy])
  have hBpos : 0 < B.card := by omega
  have hB : B.Nonempty := Finset.card_pos.mp hBpos
  have hcover : ∀ b ∈ B, ∃ p ∈ S,
      Real.log R ≤ 4 * (S.card : ℝ) * ((w a b).factorization p : ℝ) * Real.log p := by
    intro b hb
    rcases hfar b hb with ⟨hab, hbfar⟩
    have hwsize := hwSize a ha b (hBA hb) hab
    apply abstract_heavy_prime (w a b) S (Real.log R) hD (hwSupp a ha b (hBA hb) hab)
    linarith
  have hS : S.Nonempty := by
    obtain ⟨b, hb⟩ := hB
    obtain ⟨p, hp, _⟩ := hcover b hb
    exact ⟨p, hp⟩
  have hs : (1 : ℝ) ≤ S.card := by
    exact_mod_cast (Finset.one_le_card.mpr hS : 1 ≤ S.card)
  obtain ⟨p, hp, hBC⟩ := abstract_large_fiber_of_cover B S hS
    (fun p b => Real.log R ≤
      4 * (S.card : ℝ) * ((w a b).factorization p : ℝ) * Real.log p) hcover
  let C := B.filter (fun b => Real.log R ≤
    4 * (S.card : ℝ) * ((w a b).factorization p : ℝ) * Real.log p)
  change B.card ≤ S.card * C.card at hBC
  have hCB : C ⊆ B := Finset.filter_subset _ _
  have hCA : C ⊆ A := fun b hb => hBA (hCB hb)
  have hCpos : 0 < C.card := by
    by_contra h
    have hz : C.card = 0 := by omega
    rw [hz, mul_zero] at hBC
    omega
  have hC : C.Nonempty := Finset.card_pos.mp hCpos
  have hm : (1 : ℝ) ≤ C.card := by
    exact_mod_cast (Nat.succ_le_iff.mpr hCpos : 1 ≤ C.card)
  have hn : (A.card : ℝ) ≤ 2 * (S.card : ℝ) * (C.card : ℝ) := by
    have hnNat : A.card ≤ 2 * S.card * C.card := by nlinarith only [hnB, hBC]
    exact_mod_cast hnNat
  obtain ⟨b₀, hb₀, hmin⟩ := C.exists_min_image (fun b => (w a b).factorization p) hC
  let t := (w a b₀).factorization p
  have htHeavy : Real.log R ≤ 4 * (S.card : ℝ) * (t : ℝ) * Real.log p :=
    (Finset.mem_filter.mp hb₀).2
  have ht : 0 < t := by
    by_contra h
    have ht0 : t = 0 := by omega
    rw [ht0, Nat.cast_zero, mul_zero, zero_mul] at htHeavy
    exact (not_le_of_gt hD) htHeavy
  have hpair : ∀ b ∈ C, ∀ c ∈ C, b ≠ c →
      (t : ℝ) ≤ ((Nat.dist b c).factorization p : ℝ) -
        ((b + c).factorization p : ℝ) := by
    intro b hb c hc hbc
    exact hstar a ha p hp t ht b (hCA hb) c (hCA hc)
      (hfar b (hCB hb)).1 (hfar c (hCB hc)).1 hbc (hmin b hb) (hmin c hc)
  have hstarC := abstract_star_bound A S hA hSprime hsums
    (Real.log (2 * R)) hL hdef C hCA p t hp hpair
  have hscaledHeavy := mul_le_mul_of_nonneg_left htHeavy (sub_nonneg.mpr hm)
  have hscaledStar := mul_le_mul_of_nonneg_left hstarC
    (by positivity : 0 ≤ 4 * (S.card : ℝ))
  have hscaledL := mul_le_mul_of_nonneg_left hLD
    (mul_nonneg (by positivity : 0 ≤ 4 * (S.card : ℝ)) (sub_nonneg.mpr hs))
  have hfinal : Real.log R * (C.card : ℝ) ≤
      Real.log R * (1 + 8 * (S.card : ℝ) * ((S.card : ℝ) - 1)) := by
    nlinarith only [hscaledHeavy, hscaledStar, hscaledL]
  have hmBound : (C.card : ℝ) ≤ 1 + 8 * (S.card : ℝ) * ((S.card : ℝ) - 1) :=
    (mul_le_mul_iff_right₀ hD).mp hfinal
  exact cubic_constant hs hn hmBound

end Erdos126Proof
